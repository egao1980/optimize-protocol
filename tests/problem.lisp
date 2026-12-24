(in-package #:optimize-protocol/tests)

;;; The normal forms: rows, objective terms, requirements, restriction, and
;;; the problem as data.

(defun layout-problem ()
  (make-problem
   :variables '(x (y :lower 0 :upper 10) (z :upper 5))
   :constraints '((<= (+ x y) 4)
                  (:constraint cap (>= (- (* 2 x) z) (+ y 1)))
                  (= x 3))
   :objective '(:maximize (+ (* 3 x) (* 2 y) 5))))

(deftest rows-of-constraints-then-bounds
  ;; lhs - rhs as a linear form, the constant moved right. cap:
  ;; 2x - z - (y + 1) >= 0 is 2x - z - y >= 1, terms in order of first
  ;; occurrence. Then per variable in order, lower before upper.
  (ok (equal (problem-rows (layout-problem))
             '((0 <= ((x . 1) (y . 1)) 4)
               (cap >= ((x . 2) (z . -1) (y . -1)) 1)
               (2 = ((x . 1)) 3)
               ((:lower y) >= ((y . 1)) 0)
               ((:upper y) <= ((y . 1)) 10)
               ((:upper z) <= ((z . 1)) 5)))))

(deftest-parametrize row-of-a-relation
    ((relation row)
     :rows '(;; the right-hand side is an expression too: 10 - x >= 0
             ((>= 10 x) (0 >= ((x . -1)) -10))
             ;; x cancels
             ((<= (+ x y) (+ x 3)) (0 <= ((y . 1)) 3))
             ;; constants on both sides
             ((= (+ x 1) (- y 2)) (0 = ((x . 1) (y . -1)) -3))
             ;; constant rows keep no terms: 1 <= 0 is 0 <= -1
             ((<= 1 0) (0 <= () -1))
             ((= (- x x) 0) (0 = () 0))
             ;; floats
             ((<= (* 0.5d0 x) 0.25) (0 <= ((x . 1/2)) 1/4))
             ;; folding
             ((>= (* 2 (+ x y)) (/ y 2)) (0 >= ((x . 2) (y . 3/2)) 0))))
  (ok (equal (problem-rows (make-problem :variables '(x y) :constraints (list relation)))
             (list row))))

(deftest rows-have-the-given-ids
  (ok (equal (mapcar #'first
                     (problem-rows
                      (make-problem :variables '((a :lower 0) (b :upper 1))
                                    :constraints '((<= a 1)
                                                   (:constraint second (<= b 1))
                                                   (>= a 0)
                                                   (:constraint 9 (>= b 0))
                                                   (:constraint :key (= a b))))))
             '(0 second 2 9 :key (:lower a) (:upper b)))))

(deftest objective-terms
  (ok (equal (values-of (lambda () (problem-objective-terms (layout-problem))))
             '(:maximize ((x . 3) (y . 2)) 5)))
  (ok (equal (values-of (lambda ()
                          (problem-objective-terms
                           (make-problem :variables '(x y)
                                         :objective '(:minimize (- (* 2 y) x (/ y 2)))))))
             '(:minimize ((y . 3/2) (x . -1)) 0)))
  ;; no objective
  (ok (equal (values-of (lambda () (problem-objective-terms (make-problem :variables '(x)))))
             '(nil nil 0)))
  ;; a constant objective is an objective
  (ok (equal (values-of (lambda ()
                          (problem-objective-terms
                           (make-problem :variables '(x) :objective '(:minimize 4)))))
             '(:minimize nil 4))))

(deftest requirements
  (ok (equal (problem-requirements (layout-problem)) '(:linear)))
  (ok (equal (problem-requirements (make-problem)) '(:linear)))
  (ok (equal (problem-requirements
              (make-problem :variables '(x (n :kind :integer :lower 0))))
             '(:linear :integer))))

;;; restrict-problem

(deftest restriction-keeps-the-named-rows
  (let* ((problem (layout-problem))
         (rows (problem-rows problem))
         (restricted (restrict-problem problem (list (list :upper 'y) 'cap 'unknown 0
                                                     (list :lower 'z)))))
    ;; same ids, same order, whatever the order of IDS; unknown ids are
    ;; ignored; ids are compared with EQUAL
    (ok (equal (problem-rows restricted)
               (list (first rows) (second rows) (fifth rows))))
    ;; same variables, kinds and objective
    (ok (equal (mapcar #'variable-name (problem-variables restricted)) '(x y z)))
    (ok (equal (mapcar #'variable-kind (problem-variables restricted))
               '(:real :real :real)))
    (ok (equal (values-of (lambda () (problem-objective-terms restricted)))
               '(:maximize ((x . 3) (y . 2)) 5)))
    ;; the bounds that were dropped are gone from the variables
    (ok (equal (mapcar #'variable-lower (problem-variables restricted)) '(nil nil nil)))
    (ok (equal (mapcar #'variable-upper (problem-variables restricted)) '(nil 10 nil)))
    ;; the original is unchanged
    (ok (equal (problem-rows problem) rows))))

(deftest restriction-to-everything-and-nothing
  (let* ((problem (layout-problem))
         (rows (problem-rows problem)))
    (ok (equal (problem-rows (restrict-problem problem (mapcar #'first rows))) rows))
    (ok (null (problem-rows (restrict-problem problem '()))))
    (ok (equal (mapcar #'variable-name (problem-variables (restrict-problem problem '())))
               '(x y z)))))

(deftest restriction-keeps-kinds
  (let ((restricted (restrict-problem
                     (make-problem :variables '((n :kind :integer :lower 0 :upper 9) x)
                                   :constraints '((<= (+ n x) 5) (>= x 1)))
                     (list 1 (list :upper 'n)))))
    (ok (equal (problem-rows restricted)
               '((1 >= ((x . 1)) 1) ((:upper n) <= ((n . 1)) 9))))
    (ok (equal (mapcar #'variable-kind (problem-variables restricted)) '(:integer :real)))
    (ok (equal (problem-requirements restricted) '(:linear :integer)))))

(deftest a-restriction-is-a-problem
  ;; it round-trips as data and can be restricted again
  (let* ((restricted (restrict-problem (layout-problem) (list 'cap 2 (list :upper 'z))))
         (rows (problem-rows restricted)))
    (ok (equal (mapcar #'first rows) '(cap 2 (:upper z))))
    (ok (equal (problem-rows (read-problem (problem-form restricted))) rows))
    (ok (equal (problem-rows (restrict-problem restricted (list 2 0 (list :upper 'z))))
               (rest rows)))))

;;; problem-form and read-problem

(deftest read-problem-reads-the-form
  (let ((problem (read-problem '(:problem :variables (x (y :lower 0))
                                 :constraints ((:constraint c (<= (+ x y) 4)))
                                 :objective (:maximize x)))))
    (ok (equal (problem-variables problem) '(x (y :lower 0))))
    (ok (equal (problem-constraints problem) '((:constraint c (<= (+ x y) 4)))))
    (ok (equal (problem-objective problem) '(:maximize x)))
    (ok (equal (problem-rows problem)
               '((c <= ((x . 1) (y . 1)) 4) ((:lower y) >= ((y . 1)) 0))))))

(deftest read-problem-keys
  ;; any order
  (let ((problem (read-problem '(:problem :objective (:minimize x)
                                 :constraints ((>= x 1))
                                 :variables (x)))))
    (ok (equal (problem-form problem)
               '(:problem :variables (x) :constraints ((>= x 1)) :objective (:minimize x)))))
  ;; a missing key is NIL
  (ok (equal (problem-form (read-problem '(:problem :variables (x))))
             '(:problem :variables (x) :constraints nil :objective nil)))
  (ok (equal (problem-form (read-problem '(:problem)))
             '(:problem :variables nil :constraints nil :objective nil))))

(deftest-parametrize read-problem-refuses
    ((form)
     :rows (list
            '(nil)
            '(42)
            '(:problem)
            '((:problema :variables (x)))
            '((problem :variables (x)))
            '((:variables (x)))
            ;; keys of later slices, and unknown ones
            '((:problem :variables (x) :levels (:strong :weak)))
            '((:problem :variables (x) :violation :squared))
            '((:problem :variables (x) :name "p"))
            '((:problem :variables))
            ;; what make-problem refuses
            '((:problem :variables (x x)))
            '((:problem :variables (x) :constraints ((<= (* x x) 1))))
            '((:problem :variables (x) :objective (:lex (:minimize x))))))
  (ok (signals (read-problem form) 'optimize-syntax-error)))

(defun round-trips-p (problem)
  (let ((again (read-problem (problem-form problem))))
    (and (equal (problem-form again) (problem-form problem))
         (equal (problem-rows again) (problem-rows problem))
         (equal (values-of (lambda () (problem-objective-terms again)))
                (values-of (lambda () (problem-objective-terms problem)))))))

(deftest round-trip
  (ok (round-trips-p (layout-problem)))
  (ok (round-trips-p (make-problem)))
  (ok (round-trips-p (make-problem :variables '((n :kind :integer) (x :lower 0.5))
                                   :constraints '((<= (+ n (* 0.25 x)) 3))
                                   :objective '(:minimize n))))
  ;; a form that is read and written back is EQUAL to itself
  (let ((form '(:problem :variables (left (width :lower 0) gap)
                :constraints ((:constraint min-width (>= width 200))
                              (:constraint fits (<= (+ left width) 800))
                              (= (+ left (/ width 2)) 400))
                :objective nil)))
    (ok (equal (problem-form (read-problem form)) form))))

(deftest-parametrize round-trip-of-generated-problems
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (ok (round-trips-p (random-problem seed))))
