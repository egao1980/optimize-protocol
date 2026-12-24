(in-package #:optimize-protocol/tests)

;;; Solutions and certificates of problems with a quadratic objective:
;;; MAKE-SOLUTION computes the objective with its quadratic part, and
;;; CHECK-CERTIFICATE checks the KKT conditions with the gradient
;;; g = c + H x (H_xx = 2 q_xx, H_xy = q_xy) where 0.1.0 had c. The duals
;;; keep the signs of 0.1.0. Every number is worked out in its comment.

(defun kkt-problem (&key (sense :minimize))
  "Minimise (x - 3)^2 + (y - 2)^2 on right: x <= 1, top: y <= 1 and
far: x + y <= 10. The optimum is 5 at (1 1), where the gradient is
(2 (x - 3), 2 (y - 2)) = (-4 -2) = -4 (1 0) - 2 (0 1): the duals are
right -4 and top -2, and far, which is slack, has none. With SENSE
:maximize the objective is the negation, and so are the duals."
  (make-problem :variables '(x y)
                :constraints '((:constraint right (<= x 1))
                               (:constraint top (<= y 1))
                               (:constraint far (<= (+ x y) 10)))
                :objective (if (eq sense :minimize)
                               '(:minimize (+ (square (- x 3)) (square (- y 2))))
                               '(:maximize (- (+ (square (- x 3)) (square (- y 2))))))))

(defun drift-problem (&key (sense :minimize))
  "Minimise (x - y)^2 - x - y on r: x - y <= 1, x >= 0, y >= 0: along (1 1)
the square does not change and the rest falls by 2, for ever. With SENSE
:maximize, the negation."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint r (<= (- x y) 1)))
                :objective (if (eq sense :minimize)
                               '(:minimize (- (square (- x y)) x y))
                               '(:maximize (- (+ x y) (square (- x y)))))))

;;; make-solution

(deftest the-objective-has-its-quadratic-part
  ;; 4 + 1 = 5; with the constant 13 of the normal form x^2 + y^2 - 6x - 4y + 13
  (let ((solution (make-solution (kkt-problem) :optimal :values '((y . 1) (x . 1)))))
    (ok (equal (solution-values solution) '((x . 1) (y . 1))))
    (ok (eql (solution-objective solution) 5)))
  ;; make-solution does not check the answer: at (0 0) it is 9 + 4
  (ok (eql (solution-objective (make-solution (kkt-problem) :optimal
                                              :values '((x . 0) (y . 0))))
           13))
  ;; a product: x^2 + xy + y^2 - 4x - 5y at (1 2) is 1 + 2 + 4 - 4 - 10 = -7
  (ok (eql (solution-objective
            (make-solution (make-problem :variables '(x y)
                                         :objective '(:minimize (+ (square x) (* x y) (square y)
                                                                 (* -4 x) (* -5 y))))
                           :optimal :values '((x . 1) (y . 2))))
           -7))
  ;; exact: 3x^2 - 2x at 1/3 is 1/3 - 2/3
  (ok (eql (solution-objective
            (make-solution (make-problem :variables '(x)
                                         :objective '(:minimize (- (* 3 (square x)) (* 2 x))))
                           :optimal :values '((x . 1/3))))
           -1/3))
  ;; :maximize: 2x + 4y - x^2 - y^2 at (1/2 3/2) is 1 + 6 - 1/4 - 9/4 = 9/2
  (ok (eql (solution-objective
            (make-solution (make-problem :variables '(x y)
                                         :objective '(:maximize (- (+ (* 2 x) (* 4 y))
                                                                 (square x) (square y))))
                           :optimal :values '((x . 1/2) (y . 3/2))))
           9/2))
  ;; an objective that is not convex has a value all the same: 1/2 * 1/2
  (ok (eql (solution-objective (make-solution (saddle-problem) :optimal
                                              :values '((x . 1/2) (y . 1/2))))
           1/4))
  ;; a :lex objective: one value per objective. (2 - 1)^2 and 3
  (ok (equal (solution-objective
              (make-solution (triangle-problem '(:minimize (square (- x 1))) '(:maximize y))
                             :optimal :values '((x . 2) (y . 3))))
             '(1 3)))
  ;; only when optimal
  (ok (null (solution-objective (make-solution (kkt-problem) :budget)))))

(deftest a-quadratic-answer-has-duals-and-a-certificate
  (let* ((problem (kkt-problem))
         (solution (make-solution problem :optimal
                                          :values '((x . 1) (y . 1))
                                          :duals '((top . -2) (far . 0) (right . -4)))))
    ;; in the order of the rows, zeros dropped, as in 0.1.0
    (ok (equal (solution-duals solution) '((right . -4) (top . -2))))
    (ok (equal (solution-certificate solution)
               '(:optimal :values ((x . 1) (y . 1)) :duals ((right . -4) (top . -2)))))
    (ok (eq t (check-certificate problem (solution-certificate solution)))))
  ;; no duals supplied: no certificate
  (let ((solution (make-solution (kkt-problem) :optimal :values '((x . 1) (y . 1)))))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution))))
  ;; a point and a ray
  (let* ((problem (drift-problem))
         (solution (make-solution problem :unbounded
                                          :values '((x . 0) (y . 0))
                                          :ray '((y . 1) (x . 1)))))
    (ok (equal (solution-certificate solution)
               '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 1)))))
    (ok (eq t (check-certificate problem (solution-certificate solution))))))

(deftest no-certificate-with-strengths-or-lex
  ;; as 0.2.0, whatever the kind of the levels and of the objectives
  (let ((solution (make-solution (squared-level-problem) :optimal
                                 :values '((x . 3)) :duals '())))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3))))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution))))
  (let ((solution (make-solution (triangle-problem '(:minimize (square (- x 1))))
                                 :optimal :values '((x . 1) (y . 0)) :duals '())))
    (ok (equal (solution-objective solution) '(0)))
    (ok (null (solution-certificate solution)))))

;;; :optimal

(deftest kkt-certificate-accepted
  (ok (equal (verdict (kkt-problem)
                      '(:optimal :values ((x . 1) (y . 1)) :duals ((right . -4) (top . -2))))
             '(t)))
  ;; a zero dual may be written
  (ok (accepted-p (kkt-problem)
                  '(:optimal :values ((y . 1) (x . 1))
                    :duals ((far . 0) (top . -2) (right . -4)))))
  ;; :maximize of the negation: the gradient is (4 2), the duals are not
  ;; negative on <= rows
  (ok (accepted-p (kkt-problem :sense :maximize)
                  '(:optimal :values ((x . 1) (y . 1)) :duals ((right . 4) (top . 2))))))

(deftest kkt-certificates-of-problems-worked-by-hand
  ;; a projection onto a line: (x - 3)^2 + (y - 1)^2 on line: x + y = 2. The
  ;; nearest point is (2 0); the gradient there is (-2 -2) = -2 (1 1), and
  ;; g.x = -4 = -2 * 2
  (ok (accepted-p (make-problem :variables '(x y)
                                :constraints '((:constraint line (= (+ x y) 2)))
                                :objective '(:minimize (+ (square (- x 3)) (square (- y 1)))))
                  '(:optimal :values ((x . 2) (y . 0)) :duals ((line . -2)))))
  ;; onto a corner made of a row and a bound: (x - 3)^2 + (y - 2)^2 on
  ;; x <= 1 (a bound) and top: y <= 1. Gradient (-4 -2); g.x = -6 = -2 - 4
  (ok (accepted-p (make-problem :variables '((x :upper 1) y)
                                :constraints '((:constraint top (<= y 1)))
                                :objective '(:minimize (+ (square (- x 3)) (square (- y 2)))))
                  (list :optimal :values '((x . 1) (y . 1))
                                 :duals (list (cons 'top -2) (cons (list :upper 'x) -4)))))
  ;; an optimum inside the region: x^2 + xy + y^2 - 4x - 5y on [0, 5]^2. The
  ;; gradient (2x + y - 4, x + 2y - 5) is zero at (1 2): no duals at all
  (ok (accepted-p (make-problem :variables '((x :lower 0 :upper 5) (y :lower 0 :upper 5))
                                :objective '(:minimize (+ (square x) (* x y) (square y)
                                                        (* -4 x) (* -5 y))))
                  '(:optimal :values ((x . 1) (y . 2)) :duals ())))
  ;; a singular quadratic part: (x + y - 2)^2 + x on x, y >= 0. At (0 2) the
  ;; gradient is (2 * 0 + 1, 2 * 0) = (1 0): the bound x >= 0 has the dual 1,
  ;; and g.x = 0 = 1 * 0
  (ok (accepted-p (make-problem :variables '((x :lower 0) (y :lower 0))
                                :objective '(:minimize (+ (square (- (+ x y) 2)) x)))
                  (list :optimal :values '((x . 0) (y . 2))
                                 :duals (list (cons (list :lower 'x) 1)))))
  ;; a maximised concave objective: 2x + 4y - x^2 - y^2 on cap: x + y <= 2.
  ;; The gradient (2 - 2x, 4 - 2y) is (1 1) at (1/2 3/2); g.x = 2 = 1 * 2
  (ok (accepted-p (make-problem :variables '(x y)
                                :constraints '((:constraint cap (<= (+ x y) 2)))
                                :objective '(:maximize (- (+ (* 2 x) (* 4 y))
                                                        (square x) (square y))))
                  '(:optimal :values ((x . 1/2) (y . 3/2)) :duals ((cap . 1)))))
  ;; exact thirds: x^2 + 2y^2 on s: x + y = 1. (2x, 4y) = 4/3 (1 1) at
  ;; (2/3 1/3); g.x = 8/9 + 4/9 = 4/3
  (ok (accepted-p (make-problem :variables '(x y)
                                :constraints '((:constraint s (= (+ x y) 1)))
                                :objective '(:minimize (+ (square x) (* 2 (square y)))))
                  '(:optimal :values ((x . 2/3) (y . 1/3)) :duals ((s . 4/3)))))
  ;; a variable the objective does not mention: its gradient is 0.
  ;; (x - 1)^2 on c: x + z >= 3, z <= 1: x = 2, z = 1, gradient (2 0);
  ;; 2 (1 1) - 2 (0 1) = (2 0), and g.x = 4 = 2 * 3 - 2 * 1
  (ok (accepted-p (make-problem :variables '(x (z :upper 1))
                                :constraints '((:constraint c (>= (+ x z) 3)))
                                :objective '(:minimize (square (- x 1))))
                  (list :optimal :values '((x . 2) (z . 1))
                                 :duals (list (cons 'c 2) (cons (list :upper 'z) -2))))))

(deftest-parametrize kkt-certificate-refused
    ((certificate reason)
     :rows '(;; (2 1) breaks right
             ((:optimal :values ((x . 2) (y . 1)) :duals ((right . -2) (top . -2)))
              :infeasible-point)
             ;; under :minimize a dual on a <= row is not positive
             ((:optimal :values ((x . 1) (y . 1)) :duals ((right . 4) (top . -2)))
              :dual-sign)
             ;; -4 (1 0) - 3 (0 1) is not the gradient (-4 -2)
             ((:optimal :values ((x . 1) (y . 1)) :duals ((right . -4) (top . -3)))
              :stationarity)
             ;; the duals of the linear part alone, c = (-6 -4): the gradient
             ;; has H x in it
             ((:optimal :values ((x . 1) (y . 1)) :duals ((right . -6) (top . -4)))
              :stationarity)
             ;; a point inside with no duals: the gradient (-6 -4) is not zero
             ((:optimal :values ((x . 0) (y . 0)) :duals ())
              :stationarity)
             ;; (0 1) is feasible and its gradient (-6 -2) is the sum of the
             ;; duals, but right is slack there: g.x = -2 is not -6 - 2
             ((:optimal :values ((x . 0) (y . 1)) :duals ((right . -6) (top . -2)))
              :duality-gap)
             ;; at the optimum, with a dual on far, which is slack:
             ;; -3 (1 0) - 1 (0 1) - 1 (1 1) = (-4 -2), but
             ;; g.x = -6 is not -3 - 1 - 10
             ((:optimal :values ((x . 1) (y . 1)) :duals ((right . -3) (top . -1) (far . -1)))
              :duality-gap)
             ;; the reasons come in the table's order: the point first
             ((:optimal :values ((x . 2) (y . 1)) :duals ((right . 4)))
              :infeasible-point)
             ;; wrong sign before wrong sum
             ((:optimal :values ((x . 1) (y . 1)) :duals ((right . 4)))
              :dual-sign)
             ;; wrong sum before the gap
             ((:optimal :values ((x . 0) (y . 1)) :duals ((right . -6)))
              :stationarity)))
  (ok (equal (verdict (kkt-problem) certificate) (list nil reason))))

(deftest the-linear-checks-are-the-kkt-checks
  ;; a quadratic part that is zero: PRODUCTION-PROBLEM as 0.1.0 checks it
  (ok (accepted-p (production-problem)
                  '(:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1)))))
  ;; and written with quadratic terms that cancel
  (ok (accepted-p (production-problem
                   :objective '(:maximize (+ (* 3 x) (* 2 y) (- (square x) (* x x)))))
                  '(:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1))))))

;;; :unbounded

(deftest unboundedness-of-a-quadratic-objective
  ;; DRIFT-PROBLEM along (1 1): r does not grow, the bounds hold, the
  ;; square (1 - 1)^2 is 0 and the linear part falls
  (ok (equal (verdict (drift-problem)
                      '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 1))))
             '(t)))
  (ok (accepted-p (drift-problem)
                  '(:unbounded :values ((x . 1) (y . 3)) :ray ((x . 1/2) (y . 1/2)))))
  (ok (accepted-p (drift-problem :sense :maximize)
                  '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 1)))))
  ;; free variables: (x - y)^2 + x + y falls along (-1 -1)
  (let ((problem (make-problem :variables '(x y)
                               :objective '(:minimize (+ (square (- x y)) x y)))))
    (ok (accepted-p problem '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . -1) (y . -1)))))
    ;; no curvature along (1 1), but the objective grows
    (ok (eq (refused-for problem '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 1))))
            :not-improving))))

(deftest-parametrize unboundedness-of-a-quadratic-objective-refused
    ((certificate reason)
     :rows '(;; (2 0) breaks r
             ((:unbounded :values ((x . 2) (y . 0)) :ray ((x . 1) (y . 1))) :infeasible-point)
             ;; along (1 0) r grows
             ((:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1))) :not-a-ray)
             ;; (0 1) and (1 2) are rays of the region, and the linear part
             ;; falls along them, but the square grows: (0 - 1)^2 = (1 - 2)^2 = 1
             ((:unbounded :values ((x . 0) (y . 0)) :ray ((y . 1))) :not-improving)
             ((:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 2))) :not-improving)
             ((:unbounded :values ((x . 0) (y . 0)) :ray ()) :not-improving)
             ;; the table's order: the point, then the ray, then the gain
             ((:unbounded :values ((x . 2) (y . 0)) :ray ((y . 1))) :infeasible-point)
             ((:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . -1))) :not-a-ray)))
  (ok (equal (verdict (drift-problem) certificate) (list nil reason))))

(deftest curvature-bounds-an-objective
  ;; x^2 - x on x >= 0: the linear part falls along (1), the square wins.
  ;; The optimum is -1/4 at 1/2, where the gradient 2x - 1 is 0
  (let ((problem (make-problem :variables '((x :lower 0))
                               :objective '(:minimize (- (square x) x)))))
    (ok (eq (refused-for problem '(:unbounded :values ((x . 0)) :ray ((x . 1))))
            :not-improving))
    (ok (accepted-p problem '(:optimal :values ((x . 1/2)) :duals ())))
    (ok (eql (solution-objective (make-solution problem :optimal :values '((x . 1/2))))
             -1/4))))

;;; :infeasible: unchanged, and the objective has no part in it

(deftest infeasibility-under-a-quadratic-objective
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((:constraint lo (>= x 5))
                                              (:constraint hi (<= x 3)))
                               :objective '(:minimize (+ (square x) (square y))))))
    (ok (accepted-p problem '(:infeasible :multipliers ((lo . -1) (hi . 1)))))
    (ok (eq (refused-for problem '(:infeasible :multipliers ((lo . 1) (hi . 1))))
            :dual-sign))
    (ok (eq (refused-for problem '(:infeasible :multipliers ((hi . 1))))
            :not-a-contradiction)))
  (ok (eq (refused-for (kkt-problem) '(:infeasible :multipliers ((right . 1) (top . 1))))
          :not-a-contradiction)))

;;; a problem that is not convex

(deftest certificates-of-a-problem-that-is-not-convex
  ;; x.y on the unit box: (0 0) is a minimum, and no dual proves it
  (let ((problem (saddle-problem)))
    (ok (equal (verdict problem '(:optimal :values ((x . 0) (y . 0)) :duals ()))
               '(nil :unsupported)))
    ;; whatever the point
    (ok (equal (verdict problem '(:optimal :values ((x . 7) (y . 7)) :duals ()))
               '(nil :unsupported)))
    (ok (equal (verdict problem '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1))))
               '(nil :unsupported)))
    ;; an :infeasible claim is about the rows: checked as ever
    (ok (equal (verdict problem '(:infeasible :multipliers ()))
               '(nil :not-a-contradiction))))
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((:constraint lo (>= x 5))
                                              (:constraint hi (<= x 3)))
                               :objective '(:maximize (square x)))))
    (ok (equal (verdict problem '(:infeasible :multipliers ((lo . -1) (hi . 1))))
               '(t)))
    (ok (equal (verdict problem '(:optimal :values ((x . 3) (y . 0)) :duals ()))
               '(nil :unsupported)))))

;;; what 0.2.0 refuses is still refused

(deftest certificates-of-quadratic-problems-the-checker-does-not-know
  ;; integers
  (let ((problem (make-problem :variables '((n :kind :integer :lower 0))
                               :constraints '((:constraint c (<= n 3)))
                               :objective '(:minimize (square (- n 5))))))
    ;; Until 0.5.0 both were :UNSUPPORTED. Right for the relaxation,
    ;; 2 (3 - 5) = -4, at an integer point: a proof.
    (ok (equal (verdict problem '(:optimal :values ((n . 3)) :duals ((c . -4))))
               '(t)))
    (ok (equal (verdict problem '(:infeasible :multipliers ()))
               '(nil :not-a-contradiction))))
  ;; a squared level: as a problem with strengths in 0.2.0
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint lo (>= x 5))
                                              (:constraint hi (<= x 3))
                                              (:constraint a (= x 0) :strength :weak))
                               :violation :squared)))
    (ok (equal (verdict problem '(:infeasible :multipliers ((lo . -1) (hi . 1)))) '(t)))
    (ok (equal (verdict problem '(:optimal :values ((x . 4)) :duals ()))
               '(nil :unsupported)))
    (ok (equal (verdict problem '(:unbounded :values ((x . 4)) :ray ((x . 1))))
               '(nil :unsupported))))
  ;; a quadratic objective in a :lex
  (let ((problem (triangle-problem '(:minimize (square (- x 1))))))
    (ok (equal (verdict problem '(:optimal :values ((x . 1) (y . 0)) :duals ()))
               '(nil :unsupported)))))

;;; the reference backend's answers are certificates

(deftest the-reference-backend-certifies-quadratic-answers
  (let* ((problem (kkt-problem))
         (solution (solve problem :backend (make-instance 'reference-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 1) (y . 1))))
    (ok (eql (solution-objective solution) 5))
    (ok (equal (solution-duals solution) '((right . -4) (top . -2))))
    (ok (eq t (check-certificate problem (solution-certificate solution)))))
  (let* ((problem (drift-problem))
         (solution (solve problem :backend (make-instance 'reference-backend))))
    (ok (eq (solution-status solution) :unbounded))
    (ok (eq (first (solution-certificate solution)) :unbounded))
    (ok (eq t (check-certificate problem (solution-certificate solution))))))
