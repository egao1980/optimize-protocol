(in-package #:optimize-protocol/conformance)

;;; Conformance, 0.3.0: quadratic objectives and squared levels. A backend
;;; that declares :quadratic runs these on itself, through the protocol's
;;; stages when it has no :strengths or :lex of its own; for one that does
;;; not they are skipped, and one test checks that it is refused instead.
;;; The last tests are for every backend: a problem that is not convex is
;;; refused with OPTIMIZE-NON-CONVEX. Each fixed problem has its answer
;;; worked out by hand in its docstring or beside it.

(defun squared-violations (problem violations)
  "The entries of VIOLATIONS, ((id . amount) ...), for the rows of the
squared levels of PROBLEM: what the problem alone determines."
  (let ((kinds (problem-violation problem)))
    (remove-if-not (lambda (id)
                     (let ((row (assoc id (problem-soft-rows problem) :test #'equal)))
                       (eq (cdr (assoc (fifth row) kinds)) :squared)))
                   violations
                   :key #'car)))

;;; Fixed convex problems

(defun projection-problem ()
  "Minimise (x - 3)^2 + (y - 1)^2 on line: x + y = 2, both free: the point
of the line nearest to (3 1). The direction of the line is (1 -1), so
x - 3 = y - 1 there: (2 0), at the squared distance 1 + 1 = 2. The
gradient (2 (x - 3), 2 (y - 1)) is (-2 -2) = -2 (1 1): the dual of line
is -2."
  (make-problem :variables '(x y)
                :constraints '((:constraint line (= (+ x y) 2)))
                :objective '(:minimize (+ (square (- x 3)) (square (- y 1))))))

(defun corner-problem ()
  "Minimise (x - 3)^2 + (y - 2)^2 on x <= 1 (a bound) and top: y <= 1: the
point nearest to (3 2) is the corner (1 1), at 4 + 1 = 5. The gradient is
(-4 -2): the duals are top -2 and (:upper x) -4."
  (make-problem :variables '((x :upper 1) y)
                :constraints '((:constraint top (<= y 1)))
                :objective '(:minimize (+ (square (- x 3)) (square (- y 2))))))

(defun inside-problem ()
  "Minimise x^2 + xy + y^2 - 4x - 5y on the box [0, 5]^2. The gradient
(2x + y - 4, x + 2y - 5) is zero at (1 2), inside the box: 1 + 2 + 4 - 4 - 10
= -7, and every dual is zero."
  (make-problem :variables '((x :lower 0 :upper 5) (y :lower 0 :upper 5))
                :objective '(:minimize (+ (square x) (* x y) (square y)
                                        (* -4 x) (* -5 y)))))

(defun singular-problem (&key (tilt t))
  "Minimise (x + y - 2)^2 + x on x, y >= 0: the quadratic part has rank 1.
The square is 0 on the segment x + y = 2, and x is least on it at (0 2):
0. The gradient there is (1 0): the bound x >= 0 has the dual 1. Without
TILT the objective is the square alone, 0 on the whole segment."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :objective (if tilt
                               '(:minimize (+ (square (- (+ x y) 2)) x))
                               '(:minimize (square (- (+ x y) 2))))))

(defun concave-problem ()
  "Maximise 2x + 4y - x^2 - y^2 on cap: x + y <= 2, both free. The free
maximum (1 2) breaks cap, so the optimum is on the line: the gradient
(2 - 2x, 4 - 2y) is a multiple of (1 1) where y = x + 1, at (1/2 3/2):
1 + 6 - 1/4 - 9/4 = 9/2, the gradient is (1 1) and the dual of cap is 1."
  (make-problem :variables '(x y)
                :constraints '((:constraint cap (<= (+ x y) 2)))
                :objective '(:maximize (- (+ (* 2 x) (* 4 y)) (square x) (square y)))))

(defun drift-problem (&key (objective '(:minimize (- (square (- x y)) x y))))
  "Minimise (x - y)^2 - x - y on r: x - y <= 1, x, y >= 0: along (1 1) the
square does not change and the rest falls by 2, for ever. Every ray with
no curvature is a multiple of (1 1)."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint r (<= (- x y) 1)))
                :objective objective))

(defun thirds-problem ()
  "Minimise x^2 + 2y^2 on s: x + y = 1, both free: (2x, 4y) is a multiple of
(1 1) where x = 2y, at (2/3 1/3): 4/9 + 2/9 = 2/3, and the dual of s is
4/3."
  (make-problem :variables '(x y)
                :constraints '((:constraint s (= (+ x y) 1)))
                :objective '(:minimize (+ (square x) (* 2 (square y))))))

(defun nearest-problem (&key (objective '(:minimize (+ (square (- x 3)) (square (- y 2))))))
  "Minimise (x - 3)^2 + (y - 2)^2 on right: x <= 1, top: y <= 1 and
far: x + y <= 10: 5 at (1 1), with the duals right -4 and top -2; far is
slack."
  (make-problem :variables '(x y)
                :constraints '((:constraint right (<= x 1))
                               (:constraint top (<= y 1))
                               (:constraint far (<= (+ x y) 10)))
                :objective objective))

(deftest projection-onto-a-line
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-optimum (projection-problem) 2 '((x . 2) (y . 0))))))

(deftest projection-onto-a-corner
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-optimum (corner-problem) 5 '((x . 1) (y . 1)))
         (expect-optimum (nearest-problem) 5 '((x . 1) (y . 1))))))

(deftest optimum-inside-the-region
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-optimum (inside-problem) -7 '((x . 1) (y . 2)))
         ;; no constraints and no bounds at all: (x - 1)^2 + 7 is 7 at 1
         (expect-optimum (make-problem :variables '(x)
                                       :objective '(:minimize (+ (square (- x 1)) 7)))
                         7 '((x . 1))))))

(deftest singular-quadratic-part
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-optimum (singular-problem) 0 '((x . 0) (y . 2)))
         ;; a whole segment of optimal points: the objective is determined,
         ;; the point is not
         (let ((solution (expect-status (singular-problem :tilt nil) :optimal)))
           (ok (eql (solution-objective solution) 0))
           (ok (eql (+ (solution-value solution 'x) (solution-value solution 'y)) 2)))
         ;; a variable the objective does not mention: y is held by its row
         (expect-optimum (make-problem :variables '(x y)
                                       :constraints '((:constraint e (= y 3)))
                                       :objective '(:minimize (square (- x 1))))
                         0 '((x . 1) (y . 3))))))

(deftest maximised-concave-objective
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-optimum (concave-problem) 9/2 '((x . 1/2) (y . 3/2)))
         ;; NEAREST-PROBLEM negated: the same point, the objective -5
         (expect-optimum (nearest-problem
                          :objective '(:maximize (- (+ (square (- x 3)) (square (- y 2))))))
                         -5 '((x . 1) (y . 1))))))

(deftest unbounded-direction-without-curvature
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-status (drift-problem) :unbounded)
         (expect-status (drift-problem :objective '(:maximize (- (+ x y) (square (- x y)))))
                        :unbounded)
         ;; free variables: (x - y)^2 + x + y falls along (-1 -1)
         (expect-status (make-problem :variables '(x y)
                                      :objective '(:minimize (+ (square (- x y)) x y)))
                        :unbounded)
         ;; curvature bounds what the linear part alone would not: x^2 - x on
         ;; x >= 0 is -1/4 at 1/2
         (expect-optimum (make-problem :variables '((x :lower 0))
                                       :objective '(:minimize (- (square x) x)))
                         -1/4 '((x . 1/2)))
         ;; and the same region with curvature in every direction:
         ;; x^2 + y^2 - x - y is -1/2 at (1/2 1/2)
         (expect-optimum (drift-problem :objective '(:minimize (- (+ (square x) (square y)) x y)))
                         -1/2 '((x . 1/2) (y . 1/2))))))

(deftest infeasible-under-a-quadratic-objective
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let ((solution (expect-status
                          (conflict-problem :objective '(:minimize (+ (square x) (square y))))
                          :infeasible)))
           (when (capable-p :certificate)
             (ok (null (set-exclusive-or
                        (mapcar #'car (getf (rest (solution-certificate solution))
                                            :multipliers))
                        '(lo hi)))))))))

(deftest exact-third-of-a-quadratic-problem
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        ((not (capable-p :exact))
         (skip "the backend does not declare :exact"))
        (t
         (let ((solution (expect-optimum (thirds-problem) 2/3 '((x . 2/3) (y . 1/3)))))
           (ok (eql (solution-value solution 'y) 1/3))
           (ok (solution-exact-p solution)))
         ;; 3x^2 - 2x: 6x - 2 = 0 at 1/3, 1/3 - 2/3
         (expect-optimum (make-problem :variables '(x)
                                       :objective '(:minimize (- (* 3 (square x)) (* 2 x))))
                         -1/3 '((x . 1/3))))))

(deftest floats-in-a-quadratic-objective-are-read-as-rationals
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        ((not (capable-p :exact))
         (skip "the backend does not declare :exact"))
        (t
         ;; 0.5 x^2 - x: x - 1 = 0 at 1, -1/2
         (expect-optimum (make-problem :variables '(x)
                                       :objective '(:minimize (- (* 0.5 (square x)) x)))
                         -1/2 '((x . 1))))))

;;; Duals and certificates

(deftest duals-of-quadratic-problems
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        ((not (capable-p :duals))
         (skip "the backend does not declare :duals"))
        (t
         (expect-duals (projection-problem) '((line . -2)))
         (expect-duals (corner-problem) (list (cons 'top -2) (cons (list :upper 'x) -4)))
         (expect-duals (nearest-problem) '((right . -4) (top . -2)))
         (expect-duals (inside-problem) '())
         (expect-duals (singular-problem) (list (cons (list :lower 'x) 1)))
         (expect-duals (concave-problem) '((cap . 1)))
         (expect-duals (thirds-problem) '((s . 4/3))))))

(deftest tampered-kkt-certificate-is-refused
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        ((not (capable-p :certificate))
         (skip "the backend does not declare :certificate"))
        (t
         (let* ((problem (nearest-problem))
                (certificate (solution-certificate (answer problem))))
           (ok (eq t (check-certificate problem certificate)))
           ;; another point: (2 2) is infeasible, and at (0 0) the gradient
           ;; is no longer the sum of the duals
           (ng (check-certificate problem (changed-certificate certificate :values #'1+)))
           (ng (check-certificate problem (changed-certificate certificate :values #'1-)))
           ;; other duals
           (ng (check-certificate problem
                                  (changed-certificate certificate :duals (lambda (y) (* 2 y)))))
           (ng (check-certificate problem (changed-certificate certificate :duals #'-)))
           (ng (check-certificate problem (list :optimal
                                                :values (getf (rest certificate) :values)
                                                :duals '())))
           ;; the same rows under the linear part of the objective alone,
           ;; -6x - 4y: the duals are those of the gradient, not of c
           (ng (check-certificate (nearest-problem
                                   :objective '(:minimize (- (+ (* 6 x) (* 4 y)))))
                                  certificate))))))

(deftest tampered-unboundedness-of-a-quadratic-objective-is-refused
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        ((not (capable-p :certificate))
         (skip "the backend does not declare :certificate"))
        (t
         (let* ((problem (drift-problem))
                (certificate (solution-certificate (answer problem))))
           (ok (eq t (check-certificate problem certificate)))
           (ng (check-certificate problem (changed-certificate certificate :ray #'-)))
           (ng (check-certificate problem (list :unbounded
                                                :values (getf (rest certificate) :values)
                                                :ray '())))
           ;; the ray is a multiple of (1 1): under (x + y)^2 - x - y it has
           ;; curvature, and proves nothing
           (ng (check-certificate
                (drift-problem :objective '(:minimize (- (square (+ x y)) x y)))
                certificate))))))

;;; The oracle: generated convex problems

(deftest-parametrize generated-quadratic-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 40 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-answer (random-quadratic-problem seed)))))

(deftest-parametrize generated-one-variable-quadratic-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-answer (random-quadratic-problem seed :variables 1 :constraints 1
                                                              :squares 1)))))

(deftest-parametrize generated-wider-quadratic-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 16 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-answer (random-quadratic-problem seed :variables 3 :constraints 3)))))

;;; Squared levels

(defun share-problem (&key (left-weight 1))
  "Two panels share a width of 100: total left + right = 100. Each wants to
be 80 wide, :weak, and every level is squared: (l - 80)^2 + (r - 80)^2 on
l + r = 100 is least at (50 50), each short by 30. With LEFT-WEIGHT 3,
3 (l - 80)^2 + (r - 80)^2 with r = 100 - l: 6 (l - 80) + 2 (l - 20) = 0 at
l = 65: short by 15 and 45, in proportion 1/3 : 1."
  (make-problem :variables '((left :lower 0) (right :lower 0))
                :constraints `((:constraint total (= (+ left right) 100))
                               (:constraint wide-left (= left 80) :strength (:weak ,left-weight))
                               (:constraint wide-right (= right 80) :strength :weak))
                :violation :squared))

(deftest a-squared-level-shares-the-space-evenly
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let* ((problem (share-problem))
                (solution (expect-soft-optimum problem
                                               '((left . 50) (right . 50))
                                               '((wide-left . 30) (wide-right . 30))
                                               nil)))
           (ok (equal (problem-violation-totals problem (solution-values solution))
                      '(0 0 1800))))
         ;; a: x = 0 and b: x = 6: the middle. An absolute level would take
         ;; any point between them
         (expect-soft-optimum (make-problem :variables '(x)
                                            :constraints '((:constraint a (= x 0) :strength :weak)
                                                           (:constraint b (= x 6) :strength :weak))
                                            :violation '((:weak :squared)))
                              '((x . 3)) '((a . 3) (b . 3)) nil))))

(deftest weights-of-a-squared-level
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let* ((problem (share-problem :left-weight 3))
                (solution (expect-soft-optimum problem
                                               '((left . 65) (right . 35))
                                               '((wide-left . 15) (wide-right . 45))
                                               nil)))
           ;; 3 * 15^2 + 45^2
           (ok (equal (problem-violation-totals problem (solution-values solution))
                      '(0 0 2700))))
         ;; a: x = 0, :weak; b: x = 6, (:weak 2): 2x + 4 (x - 6) = 0 at 4
         (expect-soft-optimum (make-problem :variables '(x)
                                            :constraints '((:constraint a (= x 0) :strength :weak)
                                                           (:constraint b (= x 6)
                                                            :strength (:weak 2)))
                                            :violation :squared)
                              '((x . 4)) '((a . 4) (b . 2)) nil))))

(deftest squared-soft-inequalities
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         ;; lo: x >= 4 and hi: x <= 2: between them the rows are violated by
         ;; 4 - x and x - 2, and (4 - x)^2 + (x - 2)^2 is least at 3
         (expect-soft-optimum (make-problem :variables '(x)
                                            :constraints '((:constraint lo (>= x 4) :strength :weak)
                                                           (:constraint hi (<= x 2) :strength :weak))
                                            :violation :squared)
                              '((x . 3)) '((lo . 1) (hi . 1)) nil)
         ;; an inequality that holds costs nothing
         (expect-soft-optimum (make-problem :variables '(x)
                                            :constraints '((:constraint hi (<= x 2) :strength :weak)
                                                           (:constraint a (= x 0) :strength :weak))
                                            :violation :squared)
                              '((x . 0)) '() nil))))

(deftest a-squared-level-under-an-absolute-one
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         ;; floor: x >= 3 is required. hi: x <= 2, :strong and absolute, is
         ;; violated by 1 at best, at x = 3; a: x = 0 and b: x = 6, :weak and
         ;; squared, have no say left
         (let* ((problem (make-problem :variables '(x)
                                       :constraints '((:constraint floor (>= x 3))
                                                      (:constraint hi (<= x 2) :strength :strong)
                                                      (:constraint a (= x 0) :strength :weak)
                                                      (:constraint b (= x 6) :strength :weak))
                                       :violation '((:weak :squared))))
                (solution (expect-soft-optimum problem '((x . 3))
                                               '((hi . 1) (a . 3) (b . 3)) nil)))
           (ok (equal (problem-violation-totals problem (solution-values solution))
                      '(1 0 18))))
         ;; without the floor hi holds, and the weak level decides inside
         ;; x <= 2: x^2 + (x - 6)^2 is least there at 2
         (expect-soft-optimum (make-problem :variables '(x)
                                            :constraints '((:constraint hi (<= x 2) :strength :strong)
                                                           (:constraint a (= x 0) :strength :weak)
                                                           (:constraint b (= x 6) :strength :weak))
                                            :violation '((:weak :squared)))
                              '((x . 2)) '((a . 2) (b . 4)) nil))))

(deftest an-absolute-level-under-a-squared-one
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         ;; a: x = 0 and b: x = 6, :strong and squared: x = 3. Then, :weak and
         ;; absolute, c: x + y = 10 with weight 2 and d: y = 5:
         ;; 2 |y - 7| + |y - 5| is least at y = 7, where d is violated by 2
         (let* ((problem (make-problem :variables '(x y)
                                       :constraints '((:constraint a (= x 0) :strength :strong)
                                                      (:constraint b (= x 6) :strength :strong)
                                                      (:constraint c (= (+ x y) 10)
                                                       :strength (:weak 2))
                                                      (:constraint d (= y 5) :strength :weak))
                                       :violation '((:strong :squared))))
                (solution (expect-soft-optimum problem '((x . 3) (y . 7))
                                               '((a . 3) (b . 3) (d . 2)) nil)))
           (ok (equal (problem-violation-totals problem (solution-values solution))
                      '(18 0 2)))))))

(deftest the-violations-of-a-squared-level-are-determined
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         ;; a: x + y = 0 and b: x + y = 6: x + y = 3 at every optimal point
         (let* ((problem (make-problem :variables '(x y)
                                       :constraints '((:constraint a (= (+ x y) 0) :strength :weak)
                                                      (:constraint b (= (+ x y) 6) :strength :weak))
                                       :violation :squared))
                (solution (expect-soft-status problem :optimal)))
           (ok (equal (solution-violations solution) '((a . 3) (b . 3))))
           (ok (eql (+ (solution-value solution 'x) (solution-value solution 'y)) 3)))
         ;; an objective after the level: x at its bound, on x + y = 3
         (expect-soft-optimum (make-problem :variables '((x :upper 10) y)
                                            :constraints '((:constraint a (= (+ x y) 0)
                                                            :strength :weak)
                                                           (:constraint b (= (+ x y) 6)
                                                            :strength :weak))
                                            :objective '(:maximize x)
                                            :violation :squared)
                              '((x . 10) (y . -7)) '((a . 3) (b . 3)) 10))))

(defun expect-oracle-agreement-with-squared-levels (problem)
  "As EXPECT-ORACLE-AGREEMENT-WITH-STRENGTHS, and the violations of the rows
of squared levels equal the reference's, row by row."
  (let ((expected (oracle problem))
        (actual (answer problem)))
    (ok (eq (solution-status actual) (solution-status expected)))
    (when (and (eq (solution-status actual) :optimal)
               (eq (solution-status expected) :optimal))
      (ok (equal (problem-violation-totals problem (solution-values actual))
                 (problem-violation-totals problem (solution-values expected))))
      (ok (equal (squared-violations problem (solution-violations actual))
                 (squared-violations problem (solution-violations expected))))
      (ok (equal (solution-objective actual) (solution-objective expected))))
    (if (or (problem-soft-rows problem)
            (member :lex (problem-requirements problem)))
        (expect-sound-with-strengths problem actual)
        (expect-sound problem actual))))

(deftest-parametrize generated-problems-with-squared-levels-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-agreement-with-squared-levels (random-squared-problem seed)))))

(deftest-parametrize generated-one-variable-problems-with-squared-levels-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-agreement-with-squared-levels
          (random-squared-problem seed :variables 1 :constraints 1 :soft 3)))))

;;; A quadratic objective in :lex

(deftest a-quadratic-objective-in-lex
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         ;; (x - 1)^2 is 0 on the segment x = 1 of the triangle, and y is
         ;; greatest on it at 3
         (expect-soft-optimum (triangle-problem '(:minimize (square (- x 1))) '(:maximize y))
                              '((x . 1) (y . 3)) nil '(0 3))
         ;; x + y is 4 on a whole edge, and x^2 + y^2 is least on it at (2 2)
         (expect-soft-optimum (triangle-problem '(:maximize (+ x y))
                                                '(:minimize (+ (square x) (square y))))
                              '((x . 2) (y . 2)) nil '(4 8))
         ;; a singular first objective: (x + y - 2)^2 is 0 on the segment
         ;; x + y = 2, and x - y is greatest on it at (2 0)
         (expect-soft-optimum (triangle-problem '(:minimize (square (- (+ x y) 2)))
                                                '(:maximize (- x y)))
                              '((x . 2) (y . 0)) nil '(0 2))
         ;; two quadratic objectives: (x + y - 6)^2 is least on the edge
         ;; x + y = 4, 4; (x - 3)^2 is 0 on it at (3 1)
         (expect-soft-optimum (triangle-problem '(:minimize (square (- (+ x y) 6)))
                                                '(:minimize (square (- x 3))))
                              '((x . 3) (y . 1)) nil '(4 0))
         ;; the second objective is unbounded where the first is at its
         ;; optimum
         (expect-soft-status (make-problem :variables '(x y)
                                           :objective '(:lex (:minimize (square (- x 1)))
                                                        (:maximize y)))
                             :unbounded)
         ;; after a squared level: a: x = 0 and b: x = 2 leave x = 1, then
         ;; (y - x)^2 is 0 at y = 1
         (expect-soft-optimum (make-problem :variables '(x y)
                                            :constraints '((:constraint a (= x 0) :strength :weak)
                                                           (:constraint b (= x 2) :strength :weak))
                                            :objective '(:lex (:minimize (square (- y x))))
                                            :violation :squared)
                              '((x . 1) (y . 1)) '((a . 1) (b . 1)) '(0)))))

;;; A session with a squared level

(deftest a-session-with-a-squared-level
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let ((session (open-session (share-problem))))
           (ok (equal (problem-violation (session-problem session))
                      '((:strong . :squared) (:medium . :squared) (:weak . :squared))))
           (ok (equal (updated session) '(((left nil 50) (right nil 50)) :optimal)))
           (expect-session-sound session)
           (ok (equal (updated session) '(nil :optimal)))
           ;; a required row: left = 40 is the nearest it gets to 80
           (ok (eq (add-constraint session '(:constraint cap (<= left 40))) 'cap))
           (ok (equal (updated session) '(((left 50 40) (right 50 60)) :optimal)))
           (ok (eq t (remove-constraint session 'cap)))
           ;; a second wish for the left panel, twice as heavy: the weights
           ;; of SHARE-PROBLEM with LEFT-WEIGHT 3, (65 35)
           (ok (eq (add-constraint session '(:constraint more (= left 80) :strength (:weak 2)))
                   'more))
           (ok (equal (updated session) '(((left 40 65) (right 60 35)) :optimal)))
           (expect-session-sound session)
           (ok (equal (problem-violations (session-problem session) (session-values session))
                      '((wide-left . 15) (wide-right . 45) (more . 15))))
           (ok (eq t (remove-constraint session 'more)))
           ;; a divider dragged at :weak: the wish shares the error with the
           ;; rows of its level. (l - 80)^2 + (r - 80)^2 + (l - 20)^2 with
           ;; r = 100 - l: 2 (l - 80) + 2 (l - 20) + 2 (l - 20) = 0 at l = 40
           (ok (eq (add-edit-variable session 'left :weak) 'left))
           (ok (eql (suggest-value session 'left 20) 20))
           (ok (equal (updated session) '(((left 65 40) (right 35 60)) :optimal)))
           (expect-session-sound session)
           ;; at :strong, absolute and stronger, the wish is met
           (ok (eq t (remove-edit-variable session 'left)))
           (ok (eq (add-edit-variable session 'left) 'left))
           (ok (eql (suggest-value session 'left 20) 20))
           (ok (equal (updated session) '(((left 40 20) (right 60 80)) :optimal)))
           ;; the problem as it stands still has its violation
           (ok (equal (getf (rest (problem-form (session-problem session))) :violation)
                      :squared))))))

;;; Budget

(deftest budget-with-a-quadratic-objective
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let ((problem (nearest-problem)))
           ;; every solve takes a step
           (let ((solution (answer problem :budget 0)))
             (ok (eq (solution-status solution) :budget))
             (ok (eq (solution-problem solution) problem))
             (ok (null (solution-values solution)))
             (ok (null (solution-certificate solution))))
           ;; STORE-VALUE goes on to the answer
           (multiple-value-bind (solution reported) (budget-run problem 0 1000000)
             (ok (eq (solution-status solution) :optimal))
             (ok (equal (solution-values solution) '((x . 1) (y . 1))))
             (ok (equal reported '(0))))
           ;; no handler: :budget
           (multiple-value-bind (solution reported) (budget-run problem 0 nil)
             (ok (eq (solution-status solution) :budget))
             (ok (equal reported '(0))))
           ;; allowing one step at a time counts the steps: that many is
           ;; enough, one less is not
           (multiple-value-bind (solution reported) (budget-run problem 0 1)
             (let ((steps (length reported)))
               (ok (eq (solution-status solution) :optimal))
               (ok (>= steps 1))
               (multiple-value-bind (solution reported) (budget-run problem steps nil)
                 (ok (eq (solution-status solution) :optimal))
                 (ok (null reported)))
               (multiple-value-bind (solution reported) (budget-run problem (1- steps) nil)
                 (ok (eq (solution-status solution) :budget))
                 (ok (= (length reported) 1)))))))))

(deftest budget-with-a-squared-level
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let ((problem (share-problem)))
           (let ((solution (answer problem :budget 0)))
             (ok (eq (solution-status solution) :budget))
             (ok (null (solution-values solution)))
             (ok (null (solution-violations solution))))
           (multiple-value-bind (solution reported) (budget-run problem 0 1000000)
             (ok (eq (solution-status solution) :optimal))
             (ok (equal (solution-values solution) '((left . 50) (right . 50))))
             (ok (consp reported))
             (ok (every #'zerop reported)))))))

;;; For every backend: what it does not declare is refused

(defun refusal (thunk)
  "The OPTIMIZE-UNSUPPORTED that calling THUNK signals, or NIL when it
returns. Second and third values: whether the restarts USE-BACKEND and
USE-VALUE were there, seen from a handler."
  (let ((use-backend-p nil)
        (use-value-p nil))
    (handler-case
        (handler-bind ((optimize-unsupported
                         (lambda (condition)
                           (setf use-backend-p (and (find-restart 'use-backend condition) t)
                                 use-value-p (and (find-restart 'use-value condition) t)))))
          (funcall thunk)
          nil)
      (optimize-unsupported (condition)
        (values condition use-backend-p use-value-p)))))

(defun wrong-sign-p (problem index direction)
  "True when the quadratic part of the objective INDEX of PROBLEM has the
wrong sign along DIRECTION, ((name . d) ...): negative under :minimize,
positive under :maximize."
  (destructuring-bind (sense terms constant &optional quadratic)
      (nth index (problem-objective-stages problem))
    (declare (ignore terms constant))
    (let ((curvature (quadratic-at quadratic
                                   (loop for variable in (problem-variables problem)
                                         for name = (variable-name variable)
                                         collect (cons name
                                                       (or (cdr (assoc name direction)) 0))))))
      (if (eq sense :minimize)
          (minusp curvature)
          (plusp curvature)))))

(deftest-parametrize a-problem-that-is-not-convex-is-refused
    ((problem-keys index)
     :rows '(;; x.y is negative along (1 -1)
             ((:variables ((x :lower 0 :upper 1) (y :lower 0 :upper 1))
               :objective (:minimize (* x y)))
              0)
             ;; a maximised square
             ((:variables ((x :lower 0 :upper 1)) :objective (:maximize (square x)))
              0)
             ;; convex in each variable, not together: x^2 + 3xy + y^2 is -1
             ;; along (1 -1)
             ((:variables (x y)
               :constraints ((:constraint c (<= (+ x y) 4)))
               :objective (:minimize (+ (square x) (* 3 x y) (square y))))
              0)
             ;; the second objective of a :lex
             ((:variables ((x :lower 0 :upper 1) (y :lower 0 :upper 1))
               :objective (:lex (:minimize (square x)) (:minimize (- (square y)))))
              1)))
  (cond ((capable-p :nonconvex)
         (skip "the backend declares :nonconvex"))
        (t
         (let ((problem (apply #'make-problem problem-keys)))
           (multiple-value-bind (condition use-backend-p use-value-p)
               (refusal (lambda () (answer problem)))
             (ok (typep condition 'optimize-non-convex))
             (ok (eq (optimize-unsupported-backend condition) *backend*))
             (ok (member :nonconvex (optimize-unsupported-missing condition)))
             ;; :quadratic is missing too, or declared
             (ok (eq (not (member :quadratic (optimize-unsupported-missing condition)))
                     (and (capable-p :quadratic) t)))
             (ok (eql (optimize-non-convex-objective condition) index))
             ;; the direction it reports has the wrong sign
             (ok (wrong-sign-p problem index (optimize-non-convex-direction condition)))
             (ok use-backend-p)
             (ok use-value-p))
           ;; a session is refused too, with USE-BACKEND only
           (multiple-value-bind (condition use-backend-p use-value-p)
               (refusal (lambda () (make-session problem :backend *backend*)))
             (ok (typep condition 'optimize-non-convex))
             (ok (wrong-sign-p problem index (optimize-non-convex-direction condition)))
             (ok use-backend-p)
             (ok (not use-value-p)))))))

(deftest a-backend-without-quadratic-is-refused
  (cond ((capable-p :quadratic)
         (skip "the backend declares :quadratic"))
        (t
         (dolist (problem (list (projection-problem) (inside-problem) (share-problem)
                                (triangle-problem '(:minimize (square (- x 1))) '(:maximize y))))
           (multiple-value-bind (condition use-backend-p) (refusal (lambda () (answer problem)))
             (ok (typep condition 'optimize-unsupported))
             (ok (not (typep condition 'optimize-non-convex)))
             (ok (eq (optimize-unsupported-backend condition) *backend*))
             (ok (member :quadratic (optimize-unsupported-missing condition)))
             (ok use-backend-p))
           (ok (typep (refusal (lambda () (make-session problem :backend *backend*)))
                      'optimize-unsupported)))
         ;; a squared level without a soft row asks nothing
         (let ((solution (answer (make-problem :variables '((x :lower 0 :upper 3))
                                               :objective '(:maximize x)
                                               :violation :squared))))
           (ok (eq (solution-status solution) :optimal))
           (ok (equal (solution-values solution) '((x . 3)))))
         ;; USE-VALUE of the refusal of a problem that is not convex goes on
         ;; with a problem the backend can take
         (unless (capable-p :nonconvex)
           (let* ((replacement (make-problem :variables '((x :lower 0 :upper 3))
                                             :objective '(:maximize x)))
                  (solution (handler-bind ((optimize-non-convex
                                             (lambda (condition)
                                               (use-value replacement condition))))
                              (answer (make-problem :variables '(x y)
                                                    :objective '(:minimize (* x y)))))))
             (ok (eq (solution-status solution) :optimal))
             (ok (eq (solution-problem solution) replacement))
             (ok (equal (solution-values solution) '((x . 3)))))))))

(deftest use-value-goes-on-with-a-convex-problem
  (cond ((capable-p :nonconvex)
         (skip "the backend declares :nonconvex"))
        ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let* ((replacement (nearest-problem))
                (solution (handler-bind ((optimize-non-convex
                                           (lambda (condition)
                                             (use-value replacement condition))))
                            (answer (nearest-problem :objective '(:minimize (* x y)))))))
           (ok (eq (solution-status solution) :optimal))
           (ok (eq (solution-problem solution) replacement))
           (ok (equal (solution-values solution) '((x . 1) (y . 1))))
           (expect-sound replacement solution)))))
