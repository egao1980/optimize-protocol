(in-package #:optimize-protocol/tests)

;;; The 0.2.0 problem: strengths, levels, (:edit name) ids and (:lex ...)
;;; objectives; the soft rows, the stages, violations; what MAKE-SOLUTION
;;; and CHECK-CERTIFICATE do for a problem with strengths or :lex.

(defun soft-problem ()
  "x in [0, 10], y >= 0. Required: cap x + y <= 10, the bare relation at
position 4 x >= 1, firm y <= 9. Soft: wide x = 8 (:strong), tall y >= 5
(:strong, weight 2), low x <= 3 (:weak). Minimise x + y.

The optimum, by hand. :strong: x = 8 - a, y = 5 - b costs a + 2b, and cap
asks a + b >= 3: the least is 3 at a = 3, b = 0 only (y above 5 costs
nothing but pushes x down one for one). So x = 5, y = 5 is the only point
with the :strong total 3; there low is violated by 2 and x + y is 10."
  (make-problem
   :variables '((x :lower 0 :upper 10) (y :lower 0))
   :constraints '((:constraint cap (<= (+ x y) 10))
                  (:constraint wide (= x 8) :strength :strong)
                  (:constraint tall (>= y 5) :strength (:strong 2))
                  (:constraint low (<= x 3) :strength :weak)
                  (>= x 1)
                  (:constraint firm (<= y 9) :strength :required))
   :objective '(:minimize (+ x y))))

(defun soft-conflict-problem ()
  "lo: x >= 5 and hi: x <= 3 cannot both hold, whatever the soft row want
asks. Farkas over the required rows: -1 on lo, 1 on hi reads 0 <= -2."
  (make-problem :variables '(x y)
                :constraints '((:constraint lo (>= x 5))
                               (:constraint want (= x 4) :strength :strong)
                               (:constraint hi (<= x 3)))))

(defun lex-problem (&rest objectives)
  "x + y <= 4, x >= 0, y >= 0 under (:lex OBJECTIVES...)."
  (make-problem :variables '(x y)
                :constraints '((:constraint sum (<= (+ x y) 4))
                               (:constraint x0 (>= x 0))
                               (:constraint y0 (>= y 0)))
                :objective (cons :lex objectives)))

;;; strengths

(deftest a-strength-makes-a-soft-row
  (let ((problem (soft-problem)))
    ;; the forms stay as given
    (ok (equal (third (problem-constraints problem))
               '(:constraint tall (>= y 5) :strength (:strong 2))))
    (ok (equal (sixth (problem-constraints problem))
               '(:constraint firm (<= y 9) :strength :required)))
    ;; soft rows, in constraint order, with level and weight
    (ok (equal (problem-soft-rows problem)
               '((wide = ((x . 1)) 8 :strong 1)
                 (tall >= ((y . 1)) 5 :strong 2)
                 (low <= ((x . 1)) 3 :weak 1))))
    ;; the required rows, then the bounds: no soft rows. A bare relation
    ;; keeps its position in :constraints as id; :strength :required is
    ;; required
    (ok (equal (problem-rows problem)
               '((cap <= ((x . 1) (y . 1)) 10)
                 (4 >= ((x . 1)) 1)
                 (firm <= ((y . 1)) 9)
                 ((:lower x) >= ((x . 1)) 0)
                 ((:upper x) <= ((x . 1)) 10)
                 ((:lower y) >= ((y . 1)) 0))))))

(deftest-parametrize strengths-and-weights
    ((strength level weight)
     :rows '((:strong :strong 1)
             (:medium :medium 1)
             (:weak :weak 1)
             ((:weak 3) :weak 3)
             ((:strong 1/3) :strong 1/3)
             ;; a float weight is its exact value
             ((:medium 0.5) :medium 1/2)
             ((:medium 2.0d0) :medium 2)
             ((:weak 1000000000000000000000000000000) :weak 1000000000000000000000000000000)))
  (let ((problem (make-problem :variables '(x)
                               :constraints `((:constraint c (<= (* 2 x) 6)
                                                           :strength ,strength)))))
    (ok (equal (problem-soft-rows problem) `((c <= ((x . 2)) 6 ,level ,weight))))
    (ok (eql (sixth (first (problem-soft-rows problem))) weight))
    (ok (null (problem-rows problem)))))

(deftest required-is-the-default-strength
  (let ((plain (make-problem :variables '(x) :constraints '((:constraint c (<= x 6)))))
        (said (make-problem :variables '(x)
                            :constraints '((:constraint c (<= x 6) :strength :required)))))
    (ok (equal (problem-rows said) (problem-rows plain)))
    (ok (equal (problem-rows said) '((c <= ((x . 1)) 6))))
    (ok (null (problem-soft-rows said)))
    (ok (null (problem-soft-rows plain)))
    (ok (equal (problem-requirements said) '(:linear)))))

(deftest-parametrize make-problem-refuses-strengths
    ((constraints)
     :rows (list
            ;; a level the problem does not have
            '(((:constraint a (<= x 1) :strength :huge)))
            '(((:constraint a (<= x 1) :strength nil)))
            '(((:constraint a (<= x 1) :strength 2)))
            '(((:constraint a (<= x 1) :strength (:huge 1))))
            '(((:constraint a (<= x 1) :strength (:required 2))))
            ;; a weight is a positive real
            '(((:constraint a (<= x 1) :strength (:weak 0))))
            '(((:constraint a (<= x 1) :strength (:weak -1))))
            '(((:constraint a (<= x 1) :strength (:weak "2"))))
            '(((:constraint a (<= x 1) :strength (:weak #c(1 1)))))
            '(((:constraint a (<= x 1) :strength (:weak x))))
            ;; (level weight) and nothing more
            '(((:constraint a (<= x 1) :strength (:weak 1 2))))
            '(((:constraint a (<= x 1) :strength (:weak . 1))))
            ;; the only key after the relation is :strength, with its value
            '(((:constraint a (<= x 1) :strength)))
            '(((:constraint a (<= x 1) :weight 2)))
            '(((:constraint a (<= x 1) :level :weak)))
            '(((:constraint a (<= x 1) :strength :weak :weight 2)))
            '(((:constraint a (<= x 1) :strength :weak :strength :weak)))
            '(((:constraint a (<= x 1) :weak)))
            ;; a bare relation has no strength
            '(((<= x 1 :strength :weak)))
            ;; ids stay distinct across required and soft
            '(((:constraint a (<= x 1)) (:constraint a (>= x 0) :strength :weak)))
            '(((:constraint a (<= x 1) :strength :weak)
               (:constraint a (>= x 0) :strength :strong)))
            '(((<= x 1) (:constraint 0 (>= x 0) :strength :weak)))
            ;; what a soft constraint says is checked like any other
            '(((:constraint a (<= z 1) :strength :weak)))
            '(((:constraint a (<= (* x y) 1) :strength :weak)))
            '(((:constraint a (< x 1) :strength :weak)))))
  ;; the nearest constraint that is one
  (ok (problem-soft-rows
       (make-problem :variables '(x y)
                     :constraints '((:constraint a (<= x 1) :strength (:weak 2))))))
  (ok (signals (make-problem :variables '(x y) :constraints constraints)
               'optimize-syntax-error)))

#+sbcl
(deftest make-problem-refuses-an-infinite-weight
  (ok (problem-soft-rows
       (make-problem :variables '(x)
                     :constraints '((:constraint a (<= x 1) :strength (:weak 2.5))))))
  (ok (signals (make-problem
                :variables '(x)
                :constraints `((:constraint a (<= x 1)
                                            :strength (:weak ,sb-ext:double-float-positive-infinity))))
               'optimize-syntax-error)))

(deftest a-syntax-error-of-a-strength-has-its-readers
  (let ((condition (syntax-error-from
                    (lambda ()
                      (make-problem :variables '(x)
                                    :constraints '((:constraint a (<= x 1) :strength :strong)
                                                   (:constraint b (<= x 2) :strength :huge)))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (stringp (optimize-syntax-error-reason condition)))
    (ok (stringp (princ-to-string condition))))
  ;; and the same problem without the unknown level is one
  (ok (= 2 (length (problem-soft-rows
                    (make-problem :variables '(x)
                                  :constraints '((:constraint a (<= x 1) :strength :strong)
                                                 (:constraint b (<= x 2) :strength :weak))))))))

;;; levels

(deftest default-levels
  (ok (equal (problem-levels (make-problem)) '(:strong :medium :weak)))
  (ok (equal (problem-levels (make-problem :levels nil)) '(:strong :medium :weak)))
  (ok (equal (problem-levels (soft-problem)) '(:strong :medium :weak)))
  (ok (equal (problem-levels (make-problem :levels '(:strong :medium :weak)))
             '(:strong :medium :weak))))

(deftest a-problem-declares-its-levels
  (let ((problem (make-problem
                  :variables '(x)
                  :constraints '((:constraint a (= x 1) :strength wish)
                                 (:constraint b (= x 2) :strength (must 5))
                                 (:constraint c (= x 3) :strength :strong))
                  :levels '(must :strong wish))))
    ;; strongest first, as given
    (ok (equal (problem-levels problem) '(must :strong wish)))
    (ok (equal (problem-soft-rows problem)
               '((a = ((x . 1)) 1 wish 1)
                 (b = ((x . 1)) 2 must 5)
                 (c = ((x . 1)) 3 :strong 1)))))
  ;; one level is enough
  (ok (equal (problem-levels (make-problem :levels '(only))) '(only)))
  ;; the default levels are not levels of a problem that declares others
  (ok (signals (make-problem :variables '(x)
                             :constraints '((:constraint a (= x 1) :strength :medium))
                             :levels '(must wish))
               'optimize-syntax-error))
  (ok (signals (make-problem :variables '(x)
                             :constraints '((:constraint a (= x 1) :strength (:weak 2)))
                             :levels '(must wish))
               'optimize-syntax-error)))

(deftest-parametrize make-problem-refuses-levels
    ((levels)
     :rows (list
            ;; distinct
            '((a a))
            '((a b a))
            ;; none of them :required
            '((:required))
            '((a :required b))
            ;; non-NIL symbols
            '((nil))
            '((a nil))
            '(("a"))
            '((1 2))
            '(((a)))
            ;; a list
            '(:strong)
            '(3)
            '((a . b))))
  (ok (equal (problem-levels (make-problem :levels '(a b))) '(a b)))
  (ok (signals (make-problem :levels levels) 'optimize-syntax-error)))

;;; (:edit name) ids

(deftest edit-ids-are-ids
  (let ((problem (make-problem
                  :variables '(x y)
                  :constraints '((:constraint (:edit x) (= x 5) :strength :strong)
                                 (:constraint (:edit y) (= y 2))
                                 (<= x 9)))))
    (ok (equal (problem-soft-rows problem) '(((:edit x) = ((x . 1)) 5 :strong 1))))
    (ok (equal (problem-rows problem)
               '(((:edit y) = ((y . 1)) 2)
                 (2 <= ((x . 1)) 9))))
    ;; restricted by it, as by any id (EQUAL)
    (let ((restricted (restrict-problem problem (list (list :edit 'x) (list :edit 'y)))))
      (ok (equal (problem-soft-rows restricted) '(((:edit x) = ((x . 1)) 5 :strong 1))))
      (ok (equal (problem-rows restricted) '(((:edit y) = ((y . 1)) 2)))))))

(deftest-parametrize make-problem-refuses-edit-ids
    ((constraints)
     :rows (list
            ;; the name is a declared variable
            '(((:constraint (:edit z) (= x 1))))
            '(((:constraint (:edit :x) (= x 1))))
            '(((:constraint (:edit nil) (= x 1))))
            '(((:constraint (:edit 1) (= x 1))))
            ;; (:edit name) and nothing else
            '(((:constraint (:edit) (= x 1))))
            '(((:constraint (:edit x y) (= x 1))))
            '(((:constraint (:edit . x) (= x 1))))
            '(((:constraint (edit x) (= x 1))))
            '(((:constraint (:lower x) (= x 1))))
            ;; distinct, as lists (EQUAL)
            '(((:constraint (:edit x) (= x 1)) (:constraint (:edit x) (= x 2) :strength :weak)))))
  (ok (equal (problem-rows (make-problem :variables '(x y)
                                         :constraints '((:constraint (:edit x) (= x 1)))))
             '(((:edit x) = ((x . 1)) 1))))
  (ok (signals (make-problem :variables '(x y) :constraints constraints)
               'optimize-syntax-error)))

;;; (:lex ...)

(deftest objective-stages
  ;; none
  (ok (null (problem-objective-stages (make-problem :variables '(x)))))
  ;; one: as PROBLEM-OBJECTIVE-TERMS, in a list
  (ok (equal (problem-objective-stages
              (make-problem :variables '(x y) :objective '(:maximize (+ (* 3 x) (* 2 y) 5))))
             '((:maximize ((x . 3) (y . 2)) 5))))
  ;; :lex: one per objective, in order
  (let ((problem (lex-problem '(:maximize x) '(:minimize (+ y (* 2 x) 7)) '(:maximize 3))))
    (ok (equal (problem-objective problem)
               '(:lex (:maximize x) (:minimize (+ y (* 2 x) 7)) (:maximize 3))))
    (ok (equal (problem-objective-stages problem)
               '((:maximize ((x . 1)) 0)
                 (:minimize ((y . 1) (x . 2)) 7)
                 (:maximize () 3))))
    ;; PROBLEM-OBJECTIVE-TERMS of a :lex objective: its first
    (ok (equal (values-of (lambda () (problem-objective-terms problem)))
               '(:maximize ((x . 1)) 0))))
  (ok (equal (values-of (lambda ()
                          (problem-objective-terms
                           (lex-problem '(:minimize (+ (* 4 y) 1)) '(:maximize x)))))
             '(:minimize ((y . 4)) 1)))
  ;; a :lex of one objective is still a :lex
  (ok (equal (problem-objective-stages (lex-problem '(:minimize x)))
             '((:minimize ((x . 1)) 0)))))

(deftest-parametrize make-problem-refuses-lex-objectives
    ((objective)
     :rows (list
            ;; at least one
            '((:lex))
            ;; no nesting
            '((:lex (:lex (:minimize x))))
            '((:lex (:minimize x) (:lex (:maximize y))))
            '((:minimize (:lex x)))
            ;; each one is a single objective
            '((:lex x))
            '((:lex nil))
            '((:lex (:minimize x) nil))
            '((:lex (:minimize x) (:minimise y)))
            '((:lex (:minimize x y)))
            '((:lex (:minimize x) . y))
            ;; and is checked like one (a quadratic one is an objective from
            ;; 0.3.0: quadratic.lisp)
            '((:lex (:minimize z)))))
  (ok (equal (problem-objective-stages
              (make-problem :variables '(x y) :objective '(:lex (:minimize x) (:maximize y))))
             '((:minimize ((x . 1)) 0) (:maximize ((y . 1)) 0))))
  (ok (signals (make-problem :variables '(x y) :objective objective)
               'optimize-syntax-error)))

;;; requirements

(deftest-parametrize requirements-of-0.2.0
    ((keys requirements)
     :rows '(((:variables (x)) (:linear))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :required)))
              (:linear))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak)))
              (:linear :strengths))
             ((:variables (x) :objective (:lex (:minimize x) (:maximize x)))
              (:linear :lex))
             ;; a :lex of one is a :lex objective
             ((:variables (x) :objective (:lex (:minimize x)))
              (:linear :lex))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength (:weak 2)))
               :objective (:lex (:minimize x)))
              (:linear :strengths :lex))
             ((:variables ((n :kind :integer)) :constraints ((:constraint c (<= n 1) :strength :weak)))
              (:linear :integer :strengths))
             ((:variables ((n :kind :integer)) :objective (:lex (:minimize n)))
              (:linear :integer :lex))
             ((:variables ((n :kind :integer)) :constraints ((:constraint c (<= n 1) :strength :weak))
               :objective (:lex (:minimize n)))
              (:linear :integer :strengths :lex))
             ;; an objective that is not :lex, and levels nobody uses, ask nothing
             ((:variables (x) :objective (:minimize x) :levels (a b))
              (:linear))))
  (ok (equal (problem-requirements (apply #'make-problem keys)) requirements))
  ;; so that a row of plain 0.1.0 requirements fails without the surface
  (ok (listp (problem-soft-rows (apply #'make-problem keys)))))

;;; problem-form and read-problem

(deftest problem-form-ends-with-the-levels-given
  ;; none given: as 0.1.0
  (ok (equal (problem-form (soft-problem))
             '(:problem
               :variables ((x :lower 0 :upper 10) (y :lower 0))
               :constraints ((:constraint cap (<= (+ x y) 10))
                             (:constraint wide (= x 8) :strength :strong)
                             (:constraint tall (>= y 5) :strength (:strong 2))
                             (:constraint low (<= x 3) :strength :weak)
                             (>= x 1)
                             (:constraint firm (<= y 9) :strength :required))
               :objective (:minimize (+ x y)))))
  (ok (equal (problem-form (make-problem :variables '(x) :levels nil))
             '(:problem :variables (x) :constraints nil :objective nil)))
  ;; given: the last key
  (ok (equal (problem-form (make-problem :variables '(x)
                                         :constraints '((:constraint c (= x 1) :strength b))
                                         :objective '(:lex (:minimize x))
                                         :levels '(a b)))
             '(:problem :variables (x)
               :constraints ((:constraint c (= x 1) :strength b))
               :objective (:lex (:minimize x))
               :levels (a b))))
  ;; the default levels, when given, are given
  (ok (equal (problem-form (make-problem :variables '(x) :levels '(:strong :medium :weak)))
             '(:problem :variables (x) :constraints nil :objective nil
               :levels (:strong :medium :weak)))))

(deftest read-problem-takes-levels
  (let ((problem (read-problem '(:problem
                                 :levels (must wish)
                                 :objective (:lex (:maximize x) (:minimize y))
                                 :constraints ((:constraint c (= x 1) :strength (wish 2))
                                               (<= (+ x y) 3))
                                 :variables (x y)))))
    (ok (equal (problem-levels problem) '(must wish)))
    (ok (equal (problem-soft-rows problem) '((c = ((x . 1)) 1 wish 2))))
    (ok (equal (problem-rows problem) '((1 <= ((x . 1) (y . 1)) 3))))
    (ok (equal (problem-objective-stages problem)
               '((:maximize ((x . 1)) 0) (:minimize ((y . 1)) 0))))
    ;; the form is written in the fixed order of keys
    (ok (equal (problem-form problem)
               '(:problem :variables (x y)
                 :constraints ((:constraint c (= x 1) :strength (wish 2))
                               (<= (+ x y) 3))
                 :objective (:lex (:maximize x) (:minimize y))
                 :levels (must wish)))))
  ;; :levels NIL is no levels given
  (ok (equal (problem-form (read-problem '(:problem :variables (x) :levels nil)))
             '(:problem :variables (x) :constraints nil :objective nil)))
  ;; what make-problem refuses
  (ok (signals (read-problem '(:problem :variables (x) :levels (a a))) 'optimize-syntax-error))
  (ok (signals (read-problem '(:problem :variables (x) :levels (a) :levels (b)))
               'optimize-syntax-error))
  (ok (signals (read-problem '(:problem :variables (x)
                               :constraints ((:constraint c (= x 1) :strength :strong))
                               :levels (a b)))
               'optimize-syntax-error))
  ;; :violation is a key from 0.3.0: violation.lisp
  (ok (equal (problem-form (read-problem '(:problem :variables (x) :levels (a)
                                           :violation :absolute)))
             '(:problem :variables (x) :constraints nil :objective nil :levels (a)
               :violation :absolute))))

(defun round-trips-0.2.0-p (problem)
  (let ((again (read-problem (problem-form problem))))
    (and (equal (problem-form again) (problem-form problem))
         (equal (problem-rows again) (problem-rows problem))
         (equal (problem-soft-rows again) (problem-soft-rows problem))
         (equal (problem-objective-stages again) (problem-objective-stages problem))
         (equal (problem-levels again) (problem-levels problem))
         (equal (problem-requirements again) (problem-requirements problem)))))

(deftest round-trip-with-and-without-levels
  (ok (round-trips-0.2.0-p (soft-problem)))
  (ok (round-trips-0.2.0-p (soft-conflict-problem)))
  (ok (round-trips-0.2.0-p (lex-problem '(:maximize x) '(:minimize (+ y 7)))))
  (ok (round-trips-0.2.0-p (make-problem :variables '(x (y :lower 0))
                                         :constraints '((:constraint (:edit x) (= x 1) :strength (b 1/3))
                                                        (>= (+ x y) 2)
                                                        (:constraint c (<= y 4) :strength a))
                                         :objective '(:lex (:minimize y) (:maximize x))
                                         :levels '(a b))))
  (ok (round-trips-0.2.0-p (make-problem :variables '(x) :levels '(:strong :medium :weak))))
  ;; a 0.1.0 problem round trips as before
  (ok (round-trips-0.2.0-p (layout-problem)))
  (ok (round-trips-0.2.0-p (make-problem))))

(deftest-parametrize round-trip-of-generated-problems-with-strengths
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (ok (round-trips-0.2.0-p (random-soft-problem seed))))

;;; the 0.1.0 normal forms of a 0.1.0 problem

(deftest a-0.1.0-problem-has-no-soft-rows
  (let ((problem (layout-problem)))
    (ok (null (problem-soft-rows problem)))
    (ok (equal (problem-objective-stages problem)
               '((:maximize ((x . 3) (y . 2)) 5))))
    (ok (equal (problem-levels problem) '(:strong :medium :weak)))
    (ok (equal (problem-requirements problem) '(:linear)))
    ;; the readers return fresh lists
    (ok (not (eq (problem-soft-rows (soft-problem)) (problem-soft-rows (soft-problem)))))
    (ok (not (eq (problem-levels problem) (problem-levels problem))))))

;;; restrict-problem

(deftest restriction-keeps-soft-constraints-with-their-strength
  (let* ((problem (soft-problem))
         (restricted (restrict-problem problem (list 'low 4 (list :upper 'x) 'tall 'cap 'nope))))
    (ok (equal (problem-rows restricted)
               '((cap <= ((x . 1) (y . 1)) 10)
                 (4 >= ((x . 1)) 1)
                 ((:upper x) <= ((x . 1)) 10))))
    (ok (equal (problem-soft-rows restricted)
               '((tall >= ((y . 1)) 5 :strong 2)
                 (low <= ((x . 1)) 3 :weak 1))))
    (ok (equal (problem-objective restricted) '(:minimize (+ x y))))
    (ok (equal (problem-levels restricted) '(:strong :medium :weak)))
    (ok (equal (problem-requirements restricted) '(:linear :strengths)))
    (ok (equal (mapcar #'variable-name (problem-variables restricted)) '(x y))))
  ;; to the soft rows only, and to nothing
  (let ((problem (soft-problem)))
    (let ((soft (restrict-problem problem '(wide tall low))))
      (ok (null (problem-rows soft)))
      (ok (equal (problem-soft-rows soft) (problem-soft-rows problem))))
    (let ((none (restrict-problem problem '())))
      (ok (null (problem-rows none)))
      (ok (null (problem-soft-rows none)))
      (ok (equal (problem-requirements none) '(:linear))))
    ;; to everything: the same rows
    (let ((all (restrict-problem problem (append (mapcar #'first (problem-rows problem))
                                                 (mapcar #'first (problem-soft-rows problem))))))
      (ok (equal (problem-rows all) (problem-rows problem)))
      (ok (equal (problem-soft-rows all) (problem-soft-rows problem))))))

(deftest restriction-keeps-the-levels-and-the-lex-objective
  (let* ((problem (make-problem :variables '(x y)
                                :constraints '((:constraint a (= x 1) :strength wish)
                                               (:constraint b (<= y 2))
                                               (:constraint c (= y 3) :strength (must 2)))
                                :objective '(:lex (:minimize x) (:maximize y))
                                :levels '(must wish)))
         (restricted (restrict-problem problem '(c b))))
    (ok (equal (problem-levels restricted) '(must wish)))
    (ok (equal (problem-soft-rows restricted) '((c = ((y . 1)) 3 must 2))))
    (ok (equal (problem-rows restricted) '((b <= ((y . 1)) 2))))
    (ok (equal (problem-objective-stages restricted) (problem-objective-stages problem)))
    (ok (equal (problem-requirements restricted) '(:linear :strengths :lex)))))

;;; satisfied, violations, totals

(deftest-parametrize satisfied-names-the-first-row-that-does-not-hold
    ((values expected)
     :rows '((((x . 6) (y . 4)) (t))
             (((x . 1) (y . 9)) (t))
             ;; soft rows are not asked: wide, tall and low are all violated here
             (((y . 0) (x . 10)) (t))
             ;; rows in the order of PROBLEM-ROWS: cap, 4, firm, the bounds
             (((x . 0) (y . 12)) (nil cap))
             (((x . 0) (y . 19/2)) (nil 4))
             (((x . 11) (y . -2)) (nil (:upper x)))
             (((x . 5) (y . -1)) (nil (:lower y)))))
  (ok (equal (values-of (lambda () (problem-satisfied-p (soft-problem) values)))
             expected)))

(deftest satisfied-on-a-0.1.0-problem
  (ok (eq t (problem-satisfied-p (production-problem) '((x . 3) (y . 1)))))
  (ok (equal (values-of (lambda () (problem-satisfied-p (production-problem) '((x . 3) (y . 2)))))
             '(nil c1)))
  (ok (equal (values-of (lambda () (problem-satisfied-p (production-problem) '((x . -1) (y . 0)))))
             '(nil (:lower x))))
  (ok (eq t (problem-satisfied-p (make-problem) '()))))

(deftest-parametrize violations-and-totals
    ((values violations totals)
     ;; wide: |x - 8|, tall: max(0, 5 - y) with weight 2, both :strong;
     ;; low: max(0, x - 3), :weak. Violations are unweighted, totals weighted.
     :rows '((((x . 6) (y . 4)) ((wide . 2) (tall . 1) (low . 3)) (4 0 3))
             (((y . 5) (x . 8)) ((low . 5)) (0 0 5))
             (((x . 3) (y . 7)) ((wide . 5)) (5 0 0))
             (((x . 21/2) (y . 0)) ((wide . 5/2) (tall . 5) (low . 15/2)) (25/2 0 15/2))
             (((x . 5) (y . 5)) ((wide . 3) (low . 2)) (3 0 2))))
  (ok (equal (problem-violations (soft-problem) values) violations))
  (ok (equal (problem-violation-totals (soft-problem) values) totals)))

(deftest totals-have-one-entry-per-level
  ;; strongest first, zero for a level with nothing violated or no rows
  (ok (equal (problem-violation-totals (production-problem) '((x . 0) (y . 0))) '(0 0 0)))
  (ok (null (problem-violations (production-problem) '((x . 0) (y . 0)))))
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint a (= x 1) :strength wish)
                                              (:constraint b (>= x 4) :strength (wish 3))
                                              (:constraint c (<= (* 2 x) 2) :strength (must 1/2))
                                              ;; a soft row with no variable
                                              (:constraint d (= 1 3) :strength must))
                               :levels '(must nice wish))))
    ;; at x = 2: a 1, b 2, c 4 - 2 = 2, d 2
    (ok (equal (problem-violations problem '((x . 2))) '((a . 1) (b . 2) (c . 2) (d . 2))))
    (ok (equal (problem-violation-totals problem '((x . 2))) '(3 0 7)))
    ;; at x = 1: b 3, d 2
    (ok (equal (problem-violations problem '((x . 1))) '((b . 3) (d . 2))))
    (ok (equal (problem-violation-totals problem '((x . 1))) '(2 0 9)))))

(deftest values-name-every-variable
  (let ((problem (soft-problem)))
    (ok (signals (problem-satisfied-p problem '((x . 1))) 'optimize-error))
    (ok (signals (problem-violations problem '((y . 1))) 'optimize-error))
    (ok (signals (problem-violation-totals problem '()) 'optimize-error))
    ;; and with every variable they answer
    (ok (equal (problem-violation-totals problem '((x . 8) (y . 5))) '(0 0 5)))))

;;; make-solution for a problem with strengths or :lex

(deftest solution-of-a-problem-with-strengths
  (let* ((problem (soft-problem))
         (solution (make-solution problem :optimal
                                          :values '((y . 4) (x . 6))
                                          :duals '((cap . 1)))))
    (ok (equal (solution-values solution) '((x . 6) (y . 4))))
    ;; computed from the values, as the objective is
    (ok (equal (solution-violations solution) '((wide . 2) (tall . 1) (low . 3))))
    (ok (eql (solution-objective solution) 10))
    ;; no duals and no certificate for an :optimal answer in 0.2.0
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution))))
  ;; nothing violated: no violations
  (let ((solution (make-solution (make-problem :variables '(x)
                                               :constraints '((:constraint c (<= x 3) :strength :weak)))
                                 :optimal :values '((x . 3)))))
    (ok (null (solution-violations solution)))
    (ok (null (solution-objective solution)))))

(deftest violations-only-when-optimal
  (let ((problem (soft-problem)))
    (ok (null (solution-violations (make-solution problem :budget))))
    (ok (null (solution-violations (make-solution problem :infeasible))))
    (ok (null (solution-violations (make-solution problem :unbounded
                                                          :values '((x . 6) (y . 4))
                                                          :ray '((y . 1))))))
    (ok (equal (solution-violations (make-solution problem :optimal :values '((x . 8) (y . 5))))
               '((low . 5)))))
  ;; a 0.1.0 problem has none, and keeps its duals and its certificate
  (let ((solution (make-solution (production-problem) :optimal
                                                      :values '((x . 3) (y . 1))
                                                      :duals '((c1 . 2) (c3 . 1)))))
    (ok (null (solution-violations solution)))
    (ok (equal (solution-duals solution) '((c1 . 2) (c3 . 1))))
    (ok (equal (solution-certificate solution)
               '(:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1)))))))

(deftest lex-objective-of-a-solution
  (let ((solution (make-solution (lex-problem '(:maximize x) '(:minimize (+ y 7)))
                                 :optimal :values '((x . 4) (y . 0)) :duals '())))
    ;; a list, one number per objective, each with its constant
    (ok (equal (solution-objective solution) '(4 7)))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    (ok (null (solution-violations solution))))
  (ok (equal (solution-objective
              (make-solution (lex-problem '(:minimize (- x y)) '(:maximize 3) '(:maximize (* 1/3 x)))
                             :optimal :values '((x . 1) (y . 3))))
             '(-2 3 1/3)))
  ;; a :lex of one objective: a list of one
  (ok (equal (solution-objective
              (make-solution (lex-problem '(:maximize x)) :optimal :values '((x . 4) (y . 0))))
             '(4)))
  ;; NIL unless :optimal
  (ok (null (solution-objective (make-solution (lex-problem '(:maximize x)) :infeasible))))
  ;; with strengths and a single objective: a number
  (ok (eql (solution-objective (make-solution (soft-problem) :optimal :values '((x . 1) (y . 2))))
           3)))

(deftest unbounded-answer-has-no-certificate-with-strengths-or-lex
  (let ((soft (make-solution (soft-problem) :unbounded
                                            :values '((x . 6) (y . 4)) :ray '((y . 1))))
        (lex (make-solution (lex-problem '(:maximize x)) :unbounded
                                                         :values '((x . 0) (y . 0)) :ray '((x . 1)))))
    (ok (eq (solution-status soft) :unbounded))
    (ok (null (solution-certificate soft)))
    (ok (null (solution-values soft)))
    (ok (eq (solution-status lex) :unbounded))
    (ok (null (solution-certificate lex))))
  ;; the control: a 0.1.0 problem keeps it
  (ok (equal (solution-certificate
              (make-solution (open-problem) :unbounded
                                            :values '((x . 0) (y . 0)) :ray '((x . 1) (y . 1))))
             '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 1)))))
  (ok (null (problem-soft-rows (open-problem)))))

(deftest infeasible-answer-keeps-its-farkas-certificate
  ;; over the required rows and bounds, in row order, zeros dropped
  (let ((solution (make-solution (soft-conflict-problem) :infeasible
                                                         :multipliers '((hi . 1) (lo . -1)))))
    (ok (equal (solution-certificate solution)
               '(:infeasible :multipliers ((lo . -1) (hi . 1)))))
    (ok (eq t (check-certificate (soft-conflict-problem) (solution-certificate solution)))))
  (let* ((problem (make-problem :variables '((x :lower 4 :upper 1))
                                :constraints '((:constraint a (= x 2) :strength :weak))
                                :objective '(:lex (:minimize x))))
         (solution (make-solution problem :infeasible
                                          :multipliers '(((:upper x) . 1) ((:lower x) . -1)))))
    (ok (equal (solution-certificate solution)
               '(:infeasible :multipliers (((:lower x) . -1) ((:upper x) . 1)))))
    (ok (eq t (check-certificate problem (solution-certificate solution))))))

;;; check-certificate for a problem with strengths or :lex

(deftest-parametrize certificates-of-a-problem-with-strengths
    ((certificate expected)
     :rows '(;; an :infeasible claim is checked against the required rows
             ((:infeasible :multipliers ((lo . -1) (hi . 1))) (t))
             ((:infeasible :multipliers ((hi . 1/2) (lo . -1/2))) (t))
             ((:infeasible :multipliers ((lo . 1) (hi . 1))) (nil :dual-sign))
             ((:infeasible :multipliers ((hi . 1))) (nil :not-a-contradiction))
             ((:infeasible :multipliers ()) (nil :not-a-contradiction))
             ;; a soft row is not a row of the certificate
             ((:infeasible :multipliers ((lo . -1) (hi . 1) (want . 1))) (nil :malformed))
             ;; the other claims are refused
             ((:optimal :values ((x . 4) (y . 0)) :duals ()) (nil :unsupported))
             ((:unbounded :values ((x . 4) (y . 0)) :ray ((y . 1))) (nil :unsupported))))
  (ok (equal (verdict (soft-conflict-problem) certificate) expected))
  ;; the same problem without its soft row is a 0.1.0 problem
  (ok (problem-soft-rows (soft-conflict-problem))))

(deftest certificates-of-a-problem-with-a-lex-objective
  (let ((problem (lex-problem '(:maximize x) '(:maximize y))))
    ;; the optimum (4 0) with the duals of the first objective: right for
    ;; (:maximize x) alone, and refused
    (ok (equal (verdict problem '(:optimal :values ((x . 4) (y . 0)) :duals ((sum . 1) (y0 . -1))))
               '(nil :unsupported)))
    (ok (equal (verdict problem '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1))))
               '(nil :unsupported)))
    ;; feasible: no Farkas certificate holds
    (ok (equal (verdict problem '(:infeasible :multipliers ((sum . 1) (x0 . -1) (y0 . -1))))
               '(nil :not-a-contradiction))))
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint lo (>= x 5)) (:constraint hi (<= x 3)))
                               :objective '(:lex (:minimize x)))))
    (ok (equal (verdict problem '(:infeasible :multipliers ((lo . -1) (hi . 1)))) '(t)))
    (ok (equal (verdict problem '(:optimal :values ((x . 5)) :duals ((lo . 1))))
               '(nil :unsupported))))
  ;; the control: with the single objective the optimality certificate holds
  (ok (equal (verdict (make-problem :variables '(x y)
                                    :constraints '((:constraint sum (<= (+ x y) 4))
                                                   (:constraint x0 (>= x 0))
                                                   (:constraint y0 (>= y 0)))
                                    :objective '(:maximize x))
                      '(:optimal :values ((x . 4) (y . 0)) :duals ((sum . 1) (y0 . -1))))
             '(t))))
