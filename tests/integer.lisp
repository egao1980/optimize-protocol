(in-package #:optimize-protocol/tests)

;;; 0.5.0, the problem: :kind :boolean, the bound rows of a Boolean, the
;;; :integer requirement, and the readers of integer variables.

(defvar *sink* nil
  "Where a test puts the value of a call that must signal, so that the
compiler cannot drop the call.")

(deftest-parametrize boolean-variable-readers
    ((variable lower upper)
     :rows '(((b :kind :boolean) 0 1)
             ((b :kind :boolean :lower nil :upper nil) 0 1)
             ;; its own bounds are met with [0, 1]
             ((b :kind :boolean :lower -5 :upper 3) 0 1)
             ((b :lower 1 :kind :boolean) 1 1)
             ((b :kind :boolean :upper 0) 0 0)
             ((b :kind :boolean :lower 1/2) 1/2 1)
             ((b :kind :boolean :upper 0.5d0) 0 1/2)
             ;; lower > upper is not a syntax error
             ((b :kind :boolean :lower 2) 2 1)
             ((b :kind :boolean :upper -1) 0 -1)))
  (ok (eq (variable-name variable) 'b))
  (ok (eq (variable-kind variable) :boolean))
  (ok (eql (variable-lower variable) lower))
  (ok (eql (variable-upper variable) upper)))

(deftest-parametrize a-kind-is-real-integer-or-boolean
    ((variables)
     :rows '((((x :kind :bool)))
             (((x :kind boolean)))
             (((x :kind t)))
             (((x :kind :binary)))
             (((x :kind (:boolean))))
             (((x :kind :boolean :kind :boolean)))
             (((x :kind :boolean) (x :kind :boolean)))
             (((x :kind :boolean :lower "0")))))
  (ok (signals (setf *sink* (make-problem :variables variables)) 'optimize-syntax-error)))

(defun switch-variables ()
  (copy-tree '((a :kind :boolean) x (n :kind :integer :lower 0 :upper 3)
               (b :kind :boolean :lower 1) (y :lower 0))))

(defun switch-problem ()
  "Booleans a and b (b at least 1), an integer n in [0, 3], x free and
y >= 0; pick: a + b + n <= 3; maximise a + n + x - y."
  (make-problem :variables (switch-variables)
                :constraints '((:constraint pick (<= (+ a b n) 3))
                               (:constraint cap (<= x 5/2)))
                :objective '(:maximize (- (+ a n x) y))))

(deftest a-boolean-is-kept-as-given
  (let ((problem (switch-problem)))
    (ok (equal (problem-variables problem) (switch-variables)))
    (ok (equal (getf (rest (problem-form problem)) :variables) (switch-variables)))
    (ok (equal (problem-form (read-problem (problem-form problem))) (problem-form problem)))
    (ok (equal (mapcar #'variable-kind (problem-variables problem))
               '(:boolean :real :integer :boolean :real)))))

(deftest a-boolean-has-its-bound-rows
  ;; every consumer of rows sees a bounded variable
  (ok (equal (problem-rows (make-problem :variables '((a :kind :boolean)
                                                      (b :kind :boolean :lower 1)
                                                      x
                                                      (c :kind :boolean :lower -2 :upper 1/2))))
             '(((:lower a) >= ((a . 1)) 0)
               ((:upper a) <= ((a . 1)) 1)
               ((:lower b) >= ((b . 1)) 1)
               ((:upper b) <= ((b . 1)) 1)
               ((:lower c) >= ((c . 1)) 0)
               ((:upper c) <= ((c . 1)) 1/2))))
  (ok (equal (problem-rows (switch-problem))
             '((pick <= ((a . 1) (b . 1) (n . 1)) 3)
               (cap <= ((x . 1)) 5/2)
               ((:lower a) >= ((a . 1)) 0)
               ((:upper a) <= ((a . 1)) 1)
               ((:lower n) >= ((n . 1)) 0)
               ((:upper n) <= ((n . 1)) 3)
               ((:lower b) >= ((b . 1)) 1)
               ((:upper b) <= ((b . 1)) 1)
               ((:lower y) >= ((y . 1)) 0)))))

(deftest-parametrize a-boolean-requires-integer
    ((keys requirements)
     :rows '(((:variables ((b :kind :boolean))) (:linear :integer))
             ((:variables (x (b :kind :boolean) (n :kind :integer))) (:linear :integer))
             ((:variables ((b :kind :boolean))
               :constraints ((:constraint on (= b 1) :strength :weak)))
              (:linear :integer :strengths))
             ((:variables ((b :kind :boolean) x)
               :objective (:lex (:maximize b) (:minimize (square x))))
              (:linear :integer :lex :quadratic))
             ((:variables (x)) (:linear))))
  ;; there is no :boolean requirement: a Boolean is a bounded integer
  (ok (equal (problem-requirements (apply #'make-problem keys)) requirements)))

(deftest the-integer-variables-of-a-problem
  (ok (equal (problem-integer-variables (switch-problem)) '(a n b)))
  (ok (null (problem-integer-variables (make-problem :variables '(x (y :lower 0))))))
  (ok (null (problem-integer-variables (make-problem))))
  (ok (signals (setf *sink* (problem-integer-variables '(:problem))) 'type-error)))

(deftest-parametrize integral-points
    ((a x n b y expected)
     :rows '((1 0 2 1 0 (t))
             ;; a real variable may take any value
             (1 1/2 2 1 7/3 (t))
             ;; the first integer variable, in declaration order, that has none
             (1/2 0 2 1 0 (nil a))
             (1 0 5/2 1/2 0 (nil n))
             (1 0 2 1/3 0 (nil b))
             ;; a float is read as its exact value
             (1.0 0 2.0d0 1 0 (t))
             (1 0 2.5 1 0 (nil n))
             ;; integrality is not feasibility: no row or bound is looked at
             (7 0 -40 0 0 (t))))
  (ok (equal (values-of (lambda ()
                          (problem-integral-p (switch-problem)
                                              `((a . ,a) (x . ,x) (n . ,n) (b . ,b) (y . ,y)))))
             expected)))

(deftest integral-points-of-any-problem
  ;; the order of the values does not matter
  (ok (equal (values-of (lambda ()
                          (problem-integral-p (switch-problem)
                                              '((y . 0) (b . 1) (n . 1/2) (x . 0) (a . 1/2)))))
             '(nil a)))
  ;; no integer variable: every point is integral
  (ok (equal (values-of (lambda ()
                          (problem-integral-p (make-problem :variables '(x)) '((x . 1/2)))))
             '(t)))
  ;; every variable has a value, as for PROBLEM-SATISFIED-P
  (ok (signals (setf *sink* (problem-integral-p (switch-problem) '((a . 1) (n . 2) (b . 1))))
               'optimize-error))
  ;; PROBLEM-SATISFIED-P is unchanged: the rows and the bounds, no integrality
  (ok (equal (values-of (lambda ()
                          (problem-satisfied-p (switch-problem)
                                               '((a . 1/2) (x . 0) (n . 3/2) (b . 1) (y . 0)))))
             '(t)))
  (ok (equal (values-of (lambda ()
                          (problem-satisfied-p (switch-problem)
                                               '((a . 2) (x . 0) (n . 0) (b . 1) (y . 0)))))
             '(nil (:upper a)))))

(deftest restriction-keeps-a-boolean-in-its-range
  (let ((problem (make-problem :variables '((a :kind :boolean)
                                            (b :kind :boolean :lower 1)
                                            (n :kind :integer :lower 0 :upper 3))
                               :constraints '((:constraint c (>= (+ a b n) 9))))))
    ;; The kinds stay. A Boolean without its bound rows is still a Boolean,
    ;; in [0, 1]; an integer without them is unbounded.
    (let ((restricted (restrict-problem problem '(c))))
      (ok (equal (mapcar #'variable-kind (problem-variables restricted))
                 '(:boolean :boolean :integer)))
      (ok (equal (problem-integer-variables restricted) '(a b n)))
      (ok (equal (problem-rows restricted)
                 '((c >= ((a . 1) (b . 1) (n . 1)) 9)
                   ((:lower a) >= ((a . 1)) 0)
                   ((:upper a) <= ((a . 1)) 1)
                   ((:lower b) >= ((b . 1)) 0)
                   ((:upper b) <= ((b . 1)) 1)))))
    ;; a bound of its own that is kept
    (ok (equal (problem-rows (restrict-problem problem '((:lower b) (:upper n))))
               '(((:lower a) >= ((a . 1)) 0)
                 ((:upper a) <= ((a . 1)) 1)
                 ((:lower b) >= ((b . 1)) 1)
                 ((:upper b) <= ((b . 1)) 1)
                 ((:upper n) <= ((n . 1)) 3))))))

(deftest read-problem-reads-booleans
  (let ((problem (read-problem '(:problem :variables ((b :kind :boolean) (c :kind :boolean :upper 0))
                                 :constraints ((<= (+ b c) 1))
                                 :objective (:maximize (+ b c))))))
    (ok (equal (problem-integer-variables problem) '(b c)))
    (ok (equal (problem-requirements problem) '(:linear :integer)))
    (ok (eql (variable-upper (second (problem-variables problem))) 0))))
