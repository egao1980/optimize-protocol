(in-package #:optimize-protocol/tests)

;;; IMPLIED-BOUNDS (0.6.0): the least and the greatest value of a linear
;;; expression on the region of a problem. Expected values are worked by hand
;;; (see the problems in region.lisp) or come from the oracle: two public
;;; solves on the reference backend.

(defun bounds-of (problem expression &rest keys)
  (multiple-value-list
   (apply #'implied-bounds problem expression :backend (reference) keys)))

(deftest-parametrize bounds-on-the-kite
    ((expression lower upper)
     :rows '((x 0 3)
             (y 0 4)
             ((+ x y) 0 4)
             ((- x y) -4 2)
             ;; 2x + y is 0 at (0 0), 4 at (2 0) and (0 4), 7 at (3 1)
             ((+ (* 2 x) y) 0 7)
             ;; the constant of the expression is part of the bounds
             ((+ (* 3 x) 2) 2 11)
             ((- 10 x y) 6 10)
             ((/ (+ x y) 3) 0 4/3)
             ;; a float is read as a rational
             ((* 0.5d0 x) 0 3/2)
             ;; constants, written or by cancellation
             (5 5 5)
             ((- x x) 0 0)
             ((+) 0 0)))
  (ok (equal (bounds-of (kite-problem) expression) (list lower upper :bounds))))

(deftest-parametrize bounds-with-exact-thirds
    ((expression lower upper)
     :rows '((x 0 2/3)
             (y 0 1/3)
             ((+ x y) 0 1)
             ;; on the line x = 2y this is y
             ((- (* 3 y) x) 0 1/3)
             ;; and this is 0 everywhere
             ((- x (* 2 y)) 0 0)))
  (ok (equal (bounds-of (thirds-problem) expression) (list lower upper :bounds))))

(deftest-parametrize bounds-of-an-unbounded-region
    ((expression lower upper)
     :rows '((x 0 nil)
             (y 0 nil)
             ((- x y) nil 1)
             ((- y x) -1 nil)
             ((+ x y) 0 nil)
             (7 7 7)))
  ;; NIL is "no bound on that side"; the status is still :BOUNDS
  (ok (equal (bounds-of (wedge-problem) expression) (list lower upper :bounds))))

(deftest bounds-of-a-variable-in-no-row
  (let ((problem (make-problem :variables '(x w) :constraints '((<= x 1)))))
    (ok (equal (bounds-of problem 'w) '(nil nil :bounds)))
    (ok (equal (bounds-of problem 'x) '(nil 1 :bounds)))
    (ok (equal (bounds-of problem '(+ x w)) '(nil nil :bounds)))))

(deftest bounds-come-from-bounds-too
  (let ((problem (make-problem :variables '((x :lower 1 :upper 4) (y :lower -2 :upper 2)))))
    (ok (equal (bounds-of problem 'x) '(1 4 :bounds)))
    ;; x - y is least at (1 2) and greatest at (4 -2)
    (ok (equal (bounds-of problem '(- x y)) '(-1 6 :bounds)))))

(deftest-parametrize bounds-of-an-empty-region
    ((problem-form)
     :rows '(((:problem :variables (x y)
               :constraints ((:constraint lo (>= x 5)) (:constraint hi (<= x 3)))))
             ;; lower above upper
             ((:problem :variables ((x :lower 2 :upper 1) y)))
             ;; a constant row that is false
             ((:problem :variables (x y) :constraints ((<= 1 0))))
             ;; a Boolean with an empty range
             ((:problem :variables ((x :kind :boolean :lower 2) y)))))
  (let ((problem (read-problem problem-form)))
    (ok (equal (bounds-of problem 'x) '(nil nil :infeasible)))
    (ok (equal (bounds-of problem 'y) '(nil nil :infeasible)))
    ;; of a constant too: there is no point at which it has a value
    (ok (equal (bounds-of problem 5) '(nil nil :infeasible)))))

(deftest-parametrize bounds-are-those-of-the-relaxation
    ((expression lower upper)
     :rows '((n 0 3/2)
             (b 1/3 1)
             ((+ n b) 1/3 5/2)
             ((- n b) -1 7/6)))
  ;; Over the integers n is at most 1 and b is 1. The answer is about the
  ;; region: valid outer bounds of the integer problem, not its bounds.
  (ok (equal (bounds-of (halves-problem) expression) (list lower upper :bounds))))

(deftest bounds-ignore-soft-rows-and-the-objective
  (ok (equal (bounds-of (kite-problem :soft t) 'x) '(0 3 :bounds)))
  (ok (equal (bounds-of (kite-problem :soft t) '(+ x y)) '(0 4 :bounds))))

;;; What is refused

(deftest-parametrize bounds-of-an-unknown-variable
    ((expression form)
     :rows '((q q)
             ((+ x q) q)
             ((* 2 (- y q)) q)
             ;; a name that cancels must be a variable of the problem too
             ((- q q) q)))
  (let ((condition (syntax-error-from
                    (lambda () (implied-bounds (kite-problem) expression
                                               :backend (reference))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (and condition (equal (optimize-syntax-error-form condition) form)))))

(deftest-parametrize bounds-of-what-is-not-a-linear-expression
    ((expression)
     :rows '(((* x y))
             ((square x))
             ((/ x y))
             ((/ x 0))
             ((foo x))
             ("x")
             (:x)
             (nil)
             ((<= x 1))))
  (ok (signals (setf *region-sink*
                     (implied-bounds (kite-problem) expression :backend (reference)))
          'optimize-syntax-error)))

(deftest bounds-read-the-expression-before-they-look-for-a-backend
  (ok (signals (let ((*optimize-backend* nil))
                 (setf *region-sink* (implied-bounds (kite-problem) 'q)))
          'optimize-syntax-error))
  (ok (signals (setf *region-sink*
                     (implied-bounds (kite-problem) 'q
                                     :backend (make-instance 'inexact-backend)))
          'optimize-syntax-error)))

;;; The backend side

(deftest a-backend-s-own-bounds-method-is-used
  (let ((backend (make-instance 'own-bounds-backend))
        (problem (halves-problem)))
    (ok (equal (multiple-value-list
                (implied-bounds problem '(+ n 1) :backend backend :budget 7))
               '(1 5/2 :bounds)))
    (let ((calls (own-bounds-backend-bounds-calls backend)))
      (ok (= (length calls) 1))
      (destructuring-bind (region expression budget) (first calls)
        ;; it is given the region, the expression as written and the budget
        (ok (equal (problem-rows region) (problem-rows problem)))
        (ok (null (problem-integer-variables region)))
        (ok (null (problem-objective region)))
        (ok (equal expression '(+ n 1)))
        (ok (eql budget 7))))
    ;; its solve method was not asked
    (ok (null (recording-backend-calls backend)))))

(deftest the-default-bounds-method-asks-backend-solve
  ;; on a backend with no duals and no certificates
  (let ((backend (make-instance 'plain-backend)))
    (ok (equal (multiple-value-list (implied-bounds (thirds-problem) 'x :backend backend))
               '(0 2/3 :bounds)))
    (ok (plusp (plain-backend-solves backend))))
  ;; each solve is given the budget, and a region: no integer variable
  (let ((backend (make-instance 'recording-backend :capabilities (list :linear :exact))))
    (ok (equal (multiple-value-list
                (implied-bounds (halves-problem) 'n :backend backend :budget 5))
               '(nil nil :budget)))
    (let ((calls (recording-backend-calls backend)))
      (ok (plusp (length calls)))
      (ok (every (lambda (call) (eql (second call) 5)) calls))
      (ok (every (lambda (call) (null (problem-integer-variables (first call)))) calls))
      (ok (every (lambda (call)
                   (equal (problem-rows (first call)) (problem-rows (halves-problem))))
                 calls)))))

;;; The oracle: generated problems

(defun expect-oracle-bounds (problem)
  (let ((names (mapcar #'variable-name (problem-variables problem))))
    (dolist (expression (append names
                                (list (cons '+ names)
                                      (list '- (first names) (list '* 2 (second names)) 3))))
      (multiple-value-bind (terms constant) (linear-form expression)
        (ok (equal (bounds-of problem expression)
                   (oracle-bounds problem terms constant)))))))

(deftest-parametrize bounds-of-generated-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (expect-oracle-bounds (random-problem seed)))

(deftest-parametrize bounds-of-generated-integer-problems-are-the-relaxation-s
    ((seed) :rows (loop for seed from 0 below 10 collect (list seed)))
  (expect-oracle-bounds (random-integer-problem seed)))

(deftest-parametrize bounds-of-generated-problems-with-strengths-ignore-them
    ((seed) :rows (loop for seed from 0 below 10 collect (list seed)))
  (expect-oracle-bounds (random-soft-problem seed)))
