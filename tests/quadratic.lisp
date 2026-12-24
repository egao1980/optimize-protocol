(in-package #:optimize-protocol/tests)

;;; The 0.3.0 grammar: quadratic expressions in objectives. The degree rule,
;;; (square q) and products, the normal form QUADRATIC-FORM gives, what stays
;;; refused, and what the problem says of a quadratic objective: its stages,
;;; its terms, its requirements and whether it is convex.

;;; quadratic-form

(deftest-parametrize quadratic-form-accepts
    ((expression quadratic terms constant)
     :rows (list
            ;; squares: x.x has the coefficient of x squared, no 1/2
            '((square x) (((x . x) . 1)) () 0)
            '((* x x) (((x . x) . 1)) () 0)
            '((* 1/2 (square x)) (((x . x) . 1/2)) () 0)
            '((- (square x)) (((x . x) . -1)) () 0)
            '((square (* 2 x)) (((x . x) . 4)) () 0)
            '((square (/ x 2)) (((x . x) . 1/4)) () 0)
            '((/ (square x) 4) (((x . x) . 1/4)) () 0)
            ;; (x - 3)^2 = x^2 - 6x + 9
            '((square (- x 3)) (((x . x) . 1)) ((x . -6)) 9)
            ;; products: the whole coefficient of x.y
            '((* x y) (((x . y) . 1)) () 0)
            '((* 3 x y) (((x . y) . 3)) () 0)
            '((* x 3 y) (((x . y) . 3)) () 0)
            ;; (x + 1)(y - 2) = xy - 2x + y - 2
            '((* (+ x 1) (- y 2)) (((x . y) . 1)) ((x . -2) (y . 1)) -2)
            ;; constants fold around the two factors: 6 (xy - 2x + y - 2)
            '((* 2 (+ x 1) 3 (- y 2)) (((x . y) . 6)) ((x . -12) (y . 6)) -12)
            ;; (x + y)^2 = x^2 + 2xy + y^2: 2 on x.y
            '((square (+ x y)) (((x . x) . 1) ((x . y) . 2) ((y . y) . 1)) () 0)
            '((square (- x y)) (((x . x) . 1) ((x . y) . -2) ((y . y) . 1)) () 0)
            ;; (* x y) and (* y x) are one term; the earlier name comes first
            '((+ (* x y) (* y x)) (((x . y) . 2)) () 0)
            '((* y x) (((y . x) . 1)) () 0)
            ;; names are ranked by first occurrence, read left to right: here
            ;; z, y, x. Pairs by the rank of their first name, then of their
            ;; second
            '((+ (square z) (* y z) (square x) (* x z) (* x y))
              (((z . z) . 1) ((z . y) . 1) ((z . x) . 1) ((y . x) . 1) ((x . x) . 1))
              ()
              0)
            ;; b, then a: the pair (b . a) comes before (a . a), and the
            ;; linear part is in rank order too
            '((+ (* 2 b) (square a) (* a b) a)
              (((b . a) . 1) ((a . a) . 1))
              ((b . 2) (a . 1))
              0)
            ;; x occurs first, inside the product
            '((+ (* x y) y x) (((x . y) . 1)) ((x . 1) (y . 1)) 0)
            ;; and an occurrence that cancels is still the first occurrence
            '((+ (- x x) (* y x)) (((x . y) . 1)) () 0)
            ;; terms that cancel are dropped
            '((- (square x) (* x x)) () () 0)
            '((+ (* x y) (- (* y x)) x) () ((x . 1)) 0)
            '((- (square (+ x y)) (square x) (square y) (* 2 x y)) () () 0)
            '((* x (- y y)) () () 0)
            '((* 0 (square x)) () () 0)
            ;; (x + y)^2 - (x - y)^2 = 4xy
            '((- (square (+ x y)) (square (- x y))) (((x . y) . 4)) () 0)
            ;; constants
            '((square 3) () () 9)
            '((square (+ 1 1)) () () 4)
            '((square (- 1/2)) () () 1/4)
            ;; no quadratic term: NIL and the values of linear-form
            '(x () ((x . 1)) 0)
            '(7 () () 7)
            '((+ (* 2 x) 1 y) () ((x . 2) (y . 1)) 1)
            ;; floats are read as rationals: (x + 1/2)^2 = x^2 + x + 1/4
            '((* 0.5d0 (square x)) (((x . x) . 1/2)) () 0)
            '((square (+ x 0.5)) (((x . x) . 1)) ((x . 1)) 1/4)))
  (ok (equal (values-of (lambda () (quadratic-form expression)))
             (list quadratic terms constant))))

(deftest-parametrize quadratic-form-refuses
    ((expression)
     :rows (list
            ;; a degree above 2
            '((* x y z))
            '((* x x x))
            '((square (square x)))
            '((square (* x y)))
            '((* x (square y)))
            '((* (square x) y))
            '((* 2 (square x) (+ y 1)))
            '((+ x (* x (* y z))))
            ;; the degree is that of the form: of a product the sum of the
            ;; degrees of its factors, whatever cancels inside them
            '((* x y (- z z)))
            ;; square takes exactly one argument
            '((square))
            '((square x y))
            '((square 1 2))
            ;; divisors are constant and not zero, as before
            '((/ 1 (square x)))
            '((/ x (square y)))
            '((/ (square x) y))
            '((/ (square x) 0))
            '((/ (* x y) (- 2 2)))
            ;; not in 0.3.0
            '((expt x 2))
            '((sqrt x))
            ;; what is squared or multiplied is checked like any expression
            '((square "x"))
            '((square :x))
            '((square nil))
            '((* x #c(0 1) y))
            '((square (foo x)))))
  (ok (signals (quadratic-form expression) 'optimize-syntax-error)))

(deftest quadratic-form-of-a-linear-expression-is-linear-form
  (dolist (expression '((+ y (* 3 x) y 1) (- (* 2 (+ x 3)) (/ y 4)) 5 x (+)))
    (ok (equal (values-of (lambda () (quadratic-form expression)))
               (cons nil (values-of (lambda () (linear-form expression))))))))

(deftest syntax-error-of-a-degree-has-its-readers
  (let ((condition (syntax-error-from (lambda () (quadratic-form '(square x y))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (equal (optimize-syntax-error-form condition) '(square x y)))
    (ok (stringp (optimize-syntax-error-reason condition)))
    (ok (stringp (princ-to-string condition))))
  (ok (typep (syntax-error-from (lambda () (quadratic-form '(* x y z))))
             'optimize-syntax-error)))

;;; linear-form: unchanged. A quadratic term left in the normal form is
;;; refused (grammar.lisp has (* x y), (square x) and others); one that
;;; cancels is not there.

(deftest linear-form-takes-what-cancels
  (ok (equal (values-of (lambda () (linear-form '(- (square x) (* x x)))))
             '(nil 0)))
  (ok (equal (values-of (lambda () (linear-form '(+ (* x y) (- (* y x)) x 2))))
             '(((x . 1)) 2)))
  (ok (equal (values-of (lambda () (linear-form '(square 3))))
             '(nil 9)))
  (ok (equal (values-of (lambda () (linear-form '(* 2 (square (+ 1 1))))))
             '(nil 8))))

(deftest-parametrize linear-form-refuses-a-quadratic-term-that-is-left
    ((expression)
     :rows (list
            '((- (square (+ x y)) (square x)))
            '((+ x (* 1/2 (square x))))
            '((* (+ x 1) (- y 2)))
            '((- (square (+ x y)) (square (- x y))))
            ;; and a degree above 2, cancelled or not
            '((* x y z))
            '((square x y))))
  (ok (signals (linear-form expression) 'optimize-syntax-error)))

;;; make-problem: quadratic terms are for objectives

(deftest-parametrize make-problem-accepts-quadratic-objectives
    ((objective)
     :rows (list
            '((:minimize (square x)))
            '((:minimize (+ (* 1/2 (square x)) y)))
            '((:minimize (* x y)))
            '((:maximize (- (square x))))
            '((:minimize (+ (square (- x 3)) (square (- y 2)))))
            '((:minimize (* (+ x 1) (- y 2))))
            '((:lex (:minimize (square x))))
            '((:lex (:minimize x) (:maximize (* x y))))
            '((:lex (:minimize (square x)) (:minimize (square y)) (:maximize x)))))
  (let ((problem (make-problem :variables '(x y) :objective objective)))
    ;; the form as given
    (ok (equal (problem-objective problem) objective))
    (ok (member :quadratic (problem-requirements problem)))))

(deftest-parametrize make-problem-refuses-quadratic-objectives
    ((objective)
     :rows (list
            ;; a degree above 2
            '((:minimize (* x y x)))
            '((:minimize (square (square x))))
            '((:minimize (square (* x y))))
            '((:lex (:minimize x) (:minimize (* x (square y)))))
            ;; square takes exactly one argument
            '((:minimize (square)))
            '((:minimize (square x y)))
            ;; not in 0.3.0
            '((:minimize (expt x 2)))
            ;; a name that is not declared, cancelled or not
            '((:minimize (square w)))
            '((:minimize (* x w)))
            '((:minimize (- (square w) (* w w))))
            '((:lex (:minimize (square x)) (:minimize (* y w))))))
  (ok (signals (make-problem :variables '(x y) :objective objective)
               'optimize-syntax-error)))

(deftest-parametrize make-problem-refuses-quadratic-constraints
    ((constraints)
     :rows (list
            ;; required
            '(((<= (square x) 1)))
            '(((>= 1 (* x y))))
            '(((= (+ x (square y)) 0)))
            '(((:constraint c (<= (* (+ x 1) (- y 2)) 1))))
            '(((:constraint c (<= (* x x) 4) :strength :required)))
            ;; soft
            '(((:constraint c (= (square x) 1) :strength :weak)))
            '(((:constraint c (<= (* x y) 1) :strength (:strong 2))))
            ;; each side is an expression without a quadratic term of its
            ;; own: the two sides are not subtracted first
            '(((= (square x) (+ (square x) y))))
            '(((<= (* x y) (* y x))))
            ;; a degree above 2
            '(((<= (* x y x) 1)))))
  (ok (signals (make-problem :variables '(x y) :constraints constraints)
               'optimize-syntax-error))
  ;; with or without a quadratic objective beside them
  (ok (signals (make-problem :variables '(x y) :constraints constraints
                             :objective '(:minimize (square x)))
               'optimize-syntax-error)))

(deftest a-relation-takes-what-cancels
  ;; x^2 - x.x - y <= 1 is -y <= 1; (x + 1)^2 - x^2 = 2x + 1 >= 3 is 2x >= 2
  (let ((problem (make-problem
                  :variables '(x y)
                  :constraints '((<= (- (square x) (* x x) y) 1)
                                 (:constraint c (>= (- (square (+ x 1)) (square x)) 3))
                                 (:constraint s (= (* 2 (square 3)) (+ y (* 0 x y)))
                                  :strength :weak)))))
    (ok (equal (problem-rows problem)
               '((0 <= ((y . -1)) 1)
                 (c >= ((x . 2)) 2))))
    (ok (equal (problem-soft-rows problem)
               '((s = ((y . -1)) -18 :weak 1))))
    (ok (equal (problem-requirements problem) '(:linear :strengths)))))

;;; the objective: stages and terms

(deftest stages-of-quadratic-objectives
  ;; (x - 3)^2 + xy + 5 = x^2 + xy - 6x + 14
  (let ((problem (make-problem :variables '(x y)
                               :objective '(:minimize (+ (square (- x 3)) (* x y) 5)))))
    (ok (equal (problem-objective-stages problem)
               '((:minimize ((x . -6)) 14 (((x . x) . 1) ((x . y) . 1))))))
    ;; a fourth value
    (ok (equal (values-of (lambda () (problem-objective-terms problem)))
               '(:minimize ((x . -6)) 14 (((x . x) . 1) ((x . y) . 1))))))
  ;; terms, constant and quadratic are the values of quadratic-form
  (dolist (expression '((* (+ x 1) (- y 2))
                        (+ (* 2 y) (square x) (* x y) x)
                        (- (* 4 x) (square (- x y)))))
    (let ((problem (make-problem :variables '(x y) :objective (list :maximize expression))))
      (multiple-value-bind (quadratic terms constant) (quadratic-form expression)
        (ok (equal (problem-objective-stages problem)
                   (list (list :maximize terms constant quadratic))))
        (ok (equal (values-of (lambda () (problem-objective-terms problem)))
                   (list :maximize terms constant quadratic))))))
  ;; a :lex objective: a stage with quadratic terms has four elements, a
  ;; linear one three, as in 0.2.0
  (let ((problem (make-problem :variables '(x y)
                               :objective '(:lex (:maximize (- y (square x)))
                                            (:minimize (+ y 1))
                                            (:minimize (* 2 x y))))))
    (ok (equal (problem-objective-stages problem)
               '((:maximize ((y . 1)) 0 (((x . x) . -1)))
                 (:minimize ((y . 1)) 1)
                 (:minimize nil 0 (((x . y) . 2))))))
    ;; of the first objective
    (ok (equal (values-of (lambda () (problem-objective-terms problem)))
               '(:maximize ((y . 1)) 0 (((x . x) . -1))))))
  ;; the first objective is linear, a later one is not: three values, as in
  ;; 0.2.0
  (let ((problem (make-problem :variables '(x y)
                               :objective '(:lex (:minimize (+ y 1)) (:minimize (square x))))))
    (ok (equal (values-of (lambda () (problem-objective-terms problem)))
               '(:minimize ((y . 1)) 1)))
    (ok (equal (problem-objective-stages problem)
               '((:minimize ((y . 1)) 1)
                 (:minimize nil 0 (((x . x) . 1))))))))

(deftest an-objective-whose-quadratic-terms-cancel-is-linear
  (let ((problem (make-problem :variables '(x y)
                               :objective '(:minimize (+ (- (square x) (* x x)) y 2)))))
    (ok (equal (problem-objective-stages problem) '((:minimize ((y . 1)) 2))))
    (ok (equal (values-of (lambda () (problem-objective-terms problem)))
               '(:minimize ((y . 1)) 2)))
    (ok (equal (problem-requirements problem) '(:linear)))
    (ok (eq t (problem-convex-p problem)))))

;;; requirements

(deftest-parametrize requirements-of-0.3.0
    ((keys requirements)
     :rows '(;; an objective with a quadratic term
             ((:variables (x) :objective (:minimize (square x)))
              (:linear :quadratic))
             ((:variables (x) :objective (:maximize (- (square x))))
              (:linear :quadratic))
             ((:variables (x y) :objective (:minimize (+ (square x) (* x y) (square y))))
              (:linear :quadratic))
             ;; an objective that is not convex
             ((:variables (x y) :objective (:minimize (* x y)))
              (:linear :quadratic :nonconvex))
             ((:variables (x) :objective (:maximize (square x)))
              (:linear :quadratic :nonconvex))
             ((:variables (x) :objective (:minimize (- (square x))))
              (:linear :quadratic :nonconvex))
             ;; with the requirements of 0.2.0, in their order
             ((:variables ((n :kind :integer)) :objective (:minimize (square n)))
              (:linear :integer :quadratic))
             ((:variables (x) :objective (:lex (:minimize x) (:minimize (square x))))
              (:linear :lex :quadratic))
             ((:variables (x) :objective (:lex (:minimize (square x))))
              (:linear :lex :quadratic))
             ((:variables (x) :objective (:lex (:minimize (square x)) (:minimize (- (square x)))))
              (:linear :lex :quadratic :nonconvex))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak))
               :objective (:minimize (square x)))
              (:linear :strengths :quadratic))
             ;; a level that has a soft row is squared
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak))
               :violation :squared)
              (:linear :strengths :quadratic))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength (:weak 2)))
               :violation ((:weak :squared)))
              (:linear :strengths :quadratic))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength wish))
               :levels (must wish) :violation ((wish :squared)))
              (:linear :strengths :quadratic))
             ;; the squared level has no soft row: nothing is asked
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak))
               :violation ((:strong :squared)))
              (:linear :strengths))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak))
               :violation ((:strong :squared) (:medium :squared) (:weak :absolute)))
              (:linear :strengths))
             ((:variables (x) :violation :squared)
              (:linear))
             ((:variables (x) :constraints ((:constraint c (<= x 1))) :violation :squared)
              (:linear))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :required))
               :objective (:minimize x) :violation :squared)
              (:linear))
             ;; :absolute and NIL are 0.2.0
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak))
               :violation :absolute)
              (:linear :strengths))
             ((:variables (x) :constraints ((:constraint c (<= x 1) :strength :weak))
               :violation nil)
              (:linear :strengths))
             ;; everything
             ((:variables ((n :kind :integer) x)
               :constraints ((:constraint c (<= x 1) :strength :weak))
               :objective (:lex (:minimize n) (:minimize (* n x)))
               :violation :squared)
              (:linear :integer :strengths :lex :quadratic :nonconvex))))
  (ok (equal (problem-requirements (apply #'make-problem keys)) requirements)))

;;; problem-convex-p

(defun curvature-along (problem index direction)
  "The quadratic part of the objective INDEX of PROBLEM along DIRECTION,
((name . d) ...): the sum of q_xy d_x d_y, a name without an entry being 0."
  (flet ((d (name) (or (cdr (assoc name direction)) 0)))
    (loop for ((first . second) . coefficient)
            in (fourth (nth index (problem-objective-stages problem)))
          sum (* coefficient (d first) (d second)))))

(defun direction-in-declaration-order-p (problem direction)
  "DIRECTION names variables of PROBLEM, each once, in declaration order,
with rational entries, none of them zero."
  (let ((positions (loop for (name) in direction
                         collect (position name (problem-variables problem)
                                           :key #'variable-name))))
    (and (consp direction)
         (every #'integerp positions)
         (apply #'< positions)
         (every (lambda (entry) (and (rationalp (cdr entry)) (/= 0 (cdr entry))))
                direction))))

(deftest-parametrize convex-objectives
    ((variables objective)
     :rows '(;; no objective, a linear one
             ((x y) nil)
             ((x y) (:minimize (+ x y)))
             ((x y) (:maximize (- x y)))
             ;; positive definite
             ((x y) (:minimize (square x)))
             ((x y) (:minimize (+ (square x) (square y))))
             ((x y) (:minimize (+ (square x) (* x y) (square y) (* -4 x) (* -5 y))))
             ;; positive semidefinite and singular: (x + y)^2, (x - y)^2
             ((x y) (:minimize (square (+ x y))))
             ((x y) (:minimize (+ (square x) (* -2 x y) (square y) x)))
             ((x y z) (:minimize (+ (square (+ x (* 2 y) (* 3 z))) (square (- x y)))))
             ;; just semidefinite: x^2 + 2xy + y^2 + z^2
             ((x y z) (:minimize (+ (square x) (* 2 x y) (square y) (square z))))
             ;; a variable the objective does not mention
             ((x y z) (:minimize (square (- x 1))))
             ;; a constant square
             ((x) (:minimize (+ (square 3) x)))
             ;; :maximize: negative semidefinite
             ((x y) (:maximize (- (square x))))
             ((x y) (:maximize (- (+ (* 2 x) (* 4 y)) (square x) (square y))))
             ((x y) (:maximize (- (square (- x y)))))
             ((x y) (:maximize (* -1 (+ (square x) (* x y) (square y)))))
             ;; :lex: every objective in its own sense
             ((x y) (:lex (:minimize (square x)) (:maximize (- (square y))) (:minimize x)))))
  (let ((problem (make-problem :variables variables :objective objective)))
    (ok (eq t (problem-convex-p problem)))
    (ok (not (member :nonconvex (problem-requirements problem))))))

(deftest-parametrize non-convex-objectives
    ((variables objective index)
     :rows '(((x y) (:minimize (* x y)) 0)
             ((x y) (:minimize (- (square x))) 0)
             ((x y) (:minimize (- (square x) (square y))) 0)
             ((x y) (:minimize (- (square y) (square x))) 0)
             ((x y) (:maximize (square x)) 0)
             ((x y) (:maximize (* x y)) 0)
             ((x y) (:maximize (+ (square x) (square y))) 0)
             ;; every diagonal coefficient is positive: x^2 + 3xy + y^2 is
             ;; -1 along (1 -1)
             ((x y) (:minimize (+ (square x) (* 3 x y) (square y))) 0)
             ;; next to semidefinite: x^2 + 201/100 xy + y^2 is -1/100 along
             ;; (1 -1)
             ((x y) (:minimize (+ (square x) (* 201/100 x y) (square y))) 0)
             ((x y) (:maximize (- (* 201/100 x y) (square x) (square y))) 0)
             ;; (x + y + z)^2 - z^2/2: negative where x + y + z = 0, z /= 0
             ((x y z) (:minimize (- (square (+ x y z)) (* 1/2 (square z)))) 0)
             ;; no square of y or z at all
             ((x y z) (:minimize (+ (square x) (* y z))) 0)
             ;; convex in each variable, not together
             ((x y z) (:minimize (+ (square x) (square y) (square z)
                                   (* 2 x y) (* 2 y z) (* -2 x z)))
              0)
             ;; a linear part changes nothing
             ((x y) (:minimize (+ (* x y) (* 100 x) (* 100 y) 7)) 0)
             ;; :lex: the first objective that is not convex
             ((x y) (:lex (:minimize (square x)) (:maximize (square y)) (:minimize (* x y))) 1)
             ((x y) (:lex (:minimize x) (:maximize y) (:minimize (- (square x)))) 2)
             ((x y) (:lex (:minimize (* x y)) (:maximize (square y))) 0)))
  (let ((problem (make-problem :variables variables :objective objective)))
    (destructuring-bind (convex-p &optional found direction)
        (values-of (lambda () (problem-convex-p problem)))
      (ok (null convex-p))
      (ok (eql found index))
      (ok (direction-in-declaration-order-p problem direction))
      ;; the witness is checked by its sum: the wrong sign for the sense
      (let ((sense (first (nth index (problem-objective-stages problem))))
            (curvature (curvature-along problem index direction)))
        (ok (if (eq sense :minimize)
                (minusp curvature)
                (plusp curvature)))))
    (ok (member :nonconvex (problem-requirements problem)))))

(deftest a-problem-that-is-not-convex-is-still-a-problem
  ;; built, printed and read
  (let* ((form '(:problem :variables ((x :lower 0 :upper 1) (y :lower 0 :upper 1))
                 :constraints ((:constraint c (<= (+ x y) 1)))
                 :objective (:minimize (* -1 x y))))
         (problem (read-problem form)))
    (ok (equal (problem-form problem) form))
    (ok (stringp (princ-to-string problem)))
    (ok (equal (problem-requirements problem) '(:linear :quadratic :nonconvex)))
    (ok (equal (problem-objective-stages problem)
               '((:minimize nil 0 (((x . y) . -1))))))
    (ok (equal (problem-form (read-problem (problem-form problem))) form))))

(deftest convexity-is-on-the-whole-space
  ;; x.y is convex on no open set, but on the segment x + y = 1 it is
  ;; concave, and -x.y convex: the rows play no part
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((= (+ x y) 1))
                               :objective '(:minimize (* -1 x y)))))
    (ok (null (problem-convex-p problem))))
  ;; x^2 on x >= 0 only is still convex
  (ok (eq t (problem-convex-p (make-problem :variables '((x :lower 0))
                                            :objective '(:minimize (square x)))))))

;;; problem-form and read-problem

(deftest round-trip-of-quadratic-objectives
  (dolist (keys '((:variables (x y) :objective (:minimize (+ (square (- x 3)) (* x y))))
                  (:variables ((x :lower 0) y)
                   :constraints ((<= (+ x y) 4) (:constraint s (= x 1) :strength :weak))
                   :objective (:lex (:maximize (- y (square x))) (:minimize y)))
                  (:variables (x y) :objective (:maximize (* x y)))))
    (let* ((problem (apply #'make-problem keys))
           (again (read-problem (problem-form problem))))
      (ok (equal (problem-form again) (problem-form problem)))
      (ok (equal (problem-objective-stages again) (problem-objective-stages problem)))
      (ok (equal (problem-requirements again) (problem-requirements problem)))
      (ok (equal (values-of (lambda () (problem-convex-p again)))
                 (values-of (lambda () (problem-convex-p problem))))))))

(deftest restriction-keeps-a-quadratic-objective
  (let* ((problem (make-problem :variables '((x :lower 0) y)
                                :constraints '((:constraint a (<= (+ x y) 4))
                                               (:constraint b (>= y 1)))
                                :objective '(:minimize (+ (square x) (* x y) (square y)))))
         (restricted (restrict-problem problem '(b))))
    (ok (equal (mapcar #'first (problem-rows restricted)) '(b)))
    (ok (equal (problem-objective restricted) (problem-objective problem)))
    (ok (equal (problem-objective-stages restricted) (problem-objective-stages problem)))
    (ok (equal (problem-requirements restricted) '(:linear :quadratic)))))
