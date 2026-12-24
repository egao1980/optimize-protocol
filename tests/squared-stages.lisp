(in-package #:optimize-protocol/tests)

;;; SOLVE by stages with squared levels, mixed levels and quadratic
;;; objectives inside a :lex, through a backend with :linear and :quadratic
;;; and without :strengths and :lex. STAGING-BACKEND (stages.lisp) records
;;; the problems it is given and answers with the reference backend. What
;;; the stages are is the protocol's business; what is observed here is what
;;; each of them requires. Every fixed problem has its answer worked out in
;;; its comment.

(defun quadratic-staging-backend ()
  (make-instance 'staging-backend :capabilities (list :linear :quadratic)))

(defun stage-without-strengths-or-lex-p (problem)
  "PROBLEM requires :linear, perhaps :quadratic, and nothing else."
  (let ((requirements (problem-requirements problem)))
    (and (member :linear requirements)
         (null (set-difference requirements '(:linear :quadratic))))))

(defun quadratic-stage-p (problem)
  (equal (problem-requirements problem) '(:linear :quadratic)))

(defun expect-stages (backend problem)
  "The backend saw stages only: problems that require neither :strengths nor
:lex, and never PROBLEM itself."
  (let ((staged (staged-problems backend)))
    (ok (consp staged))
    (ok (every #'stage-without-strengths-or-lex-p staged))
    (ok (notany (lambda (stage) (eq stage problem)) staged))))

;;; squared levels

(deftest a-squared-level-shares-the-error
  ;; a: x = 0 and b: x = 6, both :weak and squared: x^2 + (x - 6)^2 is least
  ;; at x = 3, 9 + 9 = 18. (Absolute, every x in [0, 6] would do.)
  (let* ((backend (quadratic-staging-backend))
         (problem (squared-level-problem))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((x . 3))))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 18)))
    (ok (null (solution-objective solution)))
    (ok (solution-exact-p solution))
    ;; with strengths: no duals and no certificate, as in 0.2.0
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    (expect-stages backend problem)
    ;; the stage of the squared level requires :quadratic
    (ok (some #'quadratic-stage-p (staged-problems backend)))))

(deftest weights-of-a-squared-level
  ;; a: x = 0, :weak; b: x = 6, (:weak 2): x^2 + 2 (x - 6)^2, 2x + 4 (x - 6) = 0
  ;; at x = 4. The errors 4 and 2 are in proportion 1/1 : 1/2; 16 + 2 * 4 = 24.
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint a (= x 0) :strength :weak)
                                               (:constraint b (= x 6) :strength (:weak 2)))
                                :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 4))))
    (ok (equal (solution-violations solution) '((a . 4) (b . 2))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 24))))
  ;; a: x = 0, (:weak 2); b: x = 1, :weak: 2x^2 + (x - 1)^2, 4x + 2 (x - 1) = 0
  ;; at x = 1/3, exactly. 2/9 + 4/9 = 2/3.
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint a (= x 0) :strength (:weak 2))
                                               (:constraint b (= x 1) :strength :weak))
                                :violation '((:weak :squared))))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 1/3))))
    (ok (equal (solution-violations solution) '((a . 1/3) (b . 2/3))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 2/3)))))

(deftest a-width-shared-by-squared-wishes
  ;; left + right = 100 is required; each panel wants 80, :weak and squared:
  ;; (l - 80)^2 + (r - 80)^2 on l + r = 100 is least at (50 50), 900 + 900.
  (let* ((backend (quadratic-staging-backend))
         (problem (make-problem
                   :variables '(left right)
                   :constraints '((:constraint total (= (+ left right) 100))
                                  (:constraint wide-left (= left 80) :strength :weak)
                                  (:constraint wide-right (= right 80) :strength :weak))
                   :violation :squared))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((left . 50) (right . 50))))
    (ok (equal (solution-violations solution) '((wide-left . 30) (wide-right . 30))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 1800)))
    (expect-stages backend problem))
  ;; the left panel wants it three times as much: 3 (l - 80)^2 + (r - 80)^2
  ;; with r = 100 - l: 6 (l - 80) + 2 (l - 20) = 0 at l = 65. Errors 15 and 45,
  ;; 3 * 225 + 2025 = 2700.
  (let* ((problem (make-problem
                   :variables '(left right)
                   :constraints '((:constraint total (= (+ left right) 100))
                                  (:constraint wide-left (= left 80) :strength (:weak 3))
                                  (:constraint wide-right (= right 80) :strength :weak))
                   :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((left . 65) (right . 35))))
    (ok (equal (solution-violations solution) '((wide-left . 15) (wide-right . 45))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 2700)))))

(deftest squared-soft-inequalities
  ;; lo: x >= 4 and hi: x <= 2, both :weak and squared. On [2, 4] the rows
  ;; are violated by 4 - x and x - 2: (4 - x)^2 + (x - 2)^2 is least at 3.
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint lo (>= x 4) :strength :weak)
                                               (:constraint hi (<= x 2) :strength :weak))
                                :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 3))))
    (ok (equal (solution-violations solution) '((lo . 1) (hi . 1))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 2))))
  ;; an inequality that holds costs nothing: hi: x <= 2 and a: x = 0 leave
  ;; x = 0
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint hi (<= x 2) :strength :weak)
                                               (:constraint a (= x 0) :strength :weak))
                                :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 0))))
    (ok (null (solution-violations solution)))))

(deftest a-squared-level-under-an-absolute-one
  ;; floor: x >= 3 is required. hi: x <= 2 is :strong and absolute: violated
  ;; by x - 2, least at x = 3, by 1. Then a: x = 0 and b: x = 6, :weak and
  ;; squared, have no say left: x = 3, 9 + 9 = 18.
  (let* ((backend (quadratic-staging-backend))
         (problem (make-problem :variables '(x)
                                :constraints '((:constraint floor (>= x 3))
                                               (:constraint hi (<= x 2) :strength :strong)
                                               (:constraint a (= x 0) :strength :weak)
                                               (:constraint b (= x 6) :strength :weak))
                                :violation '((:weak :squared))))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 3))))
    (ok (equal (solution-violations solution) '((hi . 1) (a . 3) (b . 3))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(1 0 18)))
    (expect-stages backend problem)
    (ok (some #'quadratic-stage-p (staged-problems backend)))
    ;; what comes before the squared level needs nothing quadratic
    (ok (only-linear-p (first (staged-problems backend)))))
  ;; without the floor the strong level holds, x <= 2, and the weak level
  ;; decides inside it: x^2 + (x - 6)^2 on x <= 2 is least at 2, 4 + 16 = 20.
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint hi (<= x 2) :strength :strong)
                                               (:constraint a (= x 0) :strength :weak)
                                               (:constraint b (= x 6) :strength :weak))
                                :violation '((:weak :squared))))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 2))))
    (ok (equal (solution-violations solution) '((a . 2) (b . 4))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 20)))))

(deftest an-absolute-level-under-a-squared-one
  ;; a: x = 0 and b: x = 6 are :strong and squared: x = 3. Then, :weak and
  ;; absolute, c: x + y = 10 with weight 2 and d: y = 5: 2 |y - 7| + |y - 5| is
  ;; least at y = 7, where d is violated by 2.
  (let* ((backend (quadratic-staging-backend))
         (problem (make-problem :variables '(x y)
                                :constraints '((:constraint a (= x 0) :strength :strong)
                                               (:constraint b (= x 6) :strength :strong)
                                               (:constraint c (= (+ x y) 10) :strength (:weak 2))
                                               (:constraint d (= y 5) :strength :weak))
                                :violation '((:strong :squared))))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 3) (y . 7))))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3) (d . 2))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(18 0 2)))
    (expect-stages backend problem)
    (ok (some #'quadratic-stage-p (staged-problems backend)))
    ;; a quadratic stage is held by linear rows: the stage of the absolute
    ;; level after it requires only :linear
    (ok (only-linear-p (first (last (staged-problems backend)))))))

(deftest two-squared-levels
  ;; :strong and squared, a: x + y = 0 and b: x + y = 6: x + y = 3, and the
  ;; point is not decided. :weak and squared, c: x = 0 and d: y = 0:
  ;; x^2 + y^2 on x + y = 3 is least at (3/2 3/2), 9/4 + 9/4.
  (let* ((backend (quadratic-staging-backend))
         (problem (make-problem :variables '(x y)
                                :constraints '((:constraint a (= (+ x y) 0) :strength :strong)
                                               (:constraint b (= (+ x y) 6) :strength :strong)
                                               (:constraint c (= x 0) :strength :weak)
                                               (:constraint d (= y 0) :strength :weak))
                                :violation :squared))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 3/2) (y . 3/2))))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3) (c . 3/2) (d . 3/2))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(18 0 9/2)))
    (expect-stages backend problem)))

(deftest the-optimum-of-a-squared-level-is-one-vector
  ;; a: x + y = 0 and b: x + y = 6, :weak and squared: x + y = 3 at every
  ;; optimal point. The violations are decided, the values are not.
  (let* ((problem (make-problem :variables '(x y)
                                :constraints '((:constraint a (= (+ x y) 0) :strength :weak)
                                               (:constraint b (= (+ x y) 6) :strength :weak))
                                :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3))))
    (ok (eql (+ (solution-value solution 'x) (solution-value solution 'y)) 3))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 0 18)))))

(deftest an-objective-after-a-squared-level
  ;; as above, x + y = 3; then maximise x on x <= 10: (10 -7)
  (let* ((backend (quadratic-staging-backend))
         (problem (make-problem :variables '((x :upper 10) y)
                                :constraints '((:constraint a (= (+ x y) 0) :strength :weak)
                                               (:constraint b (= (+ x y) 6) :strength :weak))
                                :objective '(:maximize x)
                                :violation :squared))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 10) (y . -7))))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3))))
    (ok (eql (solution-objective solution) 10))
    (expect-stages backend problem)
    (ok (some #'quadratic-stage-p (staged-problems backend)))
    ;; the stage of the objective, after the squared level, is linear
    (ok (only-linear-p (first (last (staged-problems backend))))))
  ;; without the bound the objective is unbounded where the level is at its
  ;; optimum
  (let* ((problem (make-problem :variables '(x y)
                                :constraints '((:constraint a (= (+ x y) 0) :strength :weak)
                                               (:constraint b (= (+ x y) 6) :strength :weak))
                                :objective '(:maximize x)
                                :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (eq (solution-status solution) :unbounded))
    (ok (null (solution-values solution)))
    (ok (null (solution-certificate solution)))))

(deftest required-rows-infeasible-under-a-squared-level
  ;; soft rows never make a problem infeasible, squared or not; the required
  ;; rows do, and the Farkas certificate names them
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint lo (>= x 5))
                                               (:constraint hi (<= x 3))
                                               (:constraint a (= x 0) :strength :weak))
                                :violation :squared))
         (solution (solve problem :backend (quadratic-staging-backend))))
    (ok (eq (solution-status solution) :infeasible))
    (ok (null (solution-values solution)))
    (let ((certificate (solution-certificate solution)))
      (ok (and (consp certificate) (eq (first certificate) :infeasible)))
      (ok (equal (mapcar #'car (getf (rest certificate) :multipliers)) '(lo hi)))
      (ok (eq t (check-certificate problem certificate))))))

;;; quadratic objectives inside a :lex

(defun triangle-problem (&rest objectives)
  "x + y <= 4, x >= 0, y >= 0 under (:lex OBJECTIVES...): the triangle with
the corners (0 0), (4 0) and (0 4)."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint cap (<= (+ x y) 4)))
                :objective (cons :lex objectives)))

(deftest a-quadratic-objective-in-a-lex
  ;; (x - 1)^2 is 0 on the segment x = 1, and y is greatest on it at 3
  (let* ((backend (quadratic-staging-backend))
         (problem (triangle-problem '(:minimize (square (- x 1))) '(:maximize y)))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((x . 1) (y . 3))))
    (ok (equal (solution-objective solution) '(0 3)))
    ;; a :lex objective: no duals and no certificate, as in 0.2.0
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    (expect-stages backend problem)
    (ok (some #'quadratic-stage-p (staged-problems backend)))
    ;; held by linear rows: the stage of y requires only :linear
    (ok (only-linear-p (first (last (staged-problems backend))))))
  ;; x + y is 4 on a whole edge, and x^2 + y^2 is least on it at (2 2)
  (let* ((backend (quadratic-staging-backend))
         (problem (triangle-problem '(:maximize (+ x y))
                                    '(:minimize (+ (square x) (square y)))))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 2) (y . 2))))
    (ok (equal (solution-objective solution) '(4 8)))
    (expect-stages backend problem)
    (ok (only-linear-p (first (staged-problems backend))))
    (ok (quadratic-stage-p (first (last (staged-problems backend))))))
  ;; a singular first objective: (x + y - 2)^2 is 0 on the segment
  ;; x + y = 2, and x - y is greatest on it at (2 0)
  (let ((solution (solve (triangle-problem '(:minimize (square (- (+ x y) 2)))
                                           '(:maximize (- x y)))
                         :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 2) (y . 0))))
    (ok (equal (solution-objective solution) '(0 2))))
  ;; an optimum on the boundary: (x + y - 6)^2 is least on the edge
  ;; x + y = 4, 4; (x - 3)^2 is 0 on it at (3 1); then y has no choice
  (let ((solution (solve (triangle-problem '(:minimize (square (- (+ x y) 6)))
                                           '(:minimize (square (- x 3)))
                                           '(:maximize y))
                         :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 3) (y . 1))))
    (ok (equal (solution-objective solution) '(4 0 1))))
  ;; a maximised concave objective, with a constant: 7 - (x - 1)^2 - (y - 5)^2
  ;; is greatest at the point of the triangle nearest to (1 5), which is
  ;; (0 4): 7 - 1 - 1 = 5
  (let ((solution (solve (triangle-problem '(:maximize (- 7 (square (- x 1)) (square (- y 5))))
                                           '(:minimize x))
                         :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 0) (y . 4))))
    (ok (equal (solution-objective solution) '(5 0))))
  ;; a :lex of one quadratic objective
  (let ((solution (solve (triangle-problem '(:minimize (+ (square (- x 1)) (square (- y 1)))))
                         :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 1) (y . 1))))
    (ok (equal (solution-objective solution) '(0)))
    (ok (null (solution-certificate solution)))))

(deftest unbounded-lex-objectives-with-quadratic-terms
  ;; the second objective is unbounded where the first is at its optimum
  (let ((solution (solve (make-problem :variables '(x y)
                                       :objective '(:lex (:minimize (square (- x 1)))
                                                    (:maximize y)))
                         :backend (quadratic-staging-backend))))
    (ok (eq (solution-status solution) :unbounded))
    (ok (null (solution-values solution)))
    (ok (null (solution-objective solution)))
    (ok (null (solution-certificate solution))))
  ;; a quadratic objective unbounded along a direction without curvature:
  ;; (x - y)^2 - x - y along (1 1)
  (let ((solution (solve (make-problem :variables '((x :lower 0) (y :lower 0))
                                       :objective '(:lex (:minimize (- (square (- x y)) x y))
                                                    (:minimize x)))
                         :backend (quadratic-staging-backend))))
    (ok (eq (solution-status solution) :unbounded)))
  ;; bounded by its curvature, then decided: x^2 - x is least at 1/2
  (let ((solution (solve (make-problem :variables '(x (y :lower 0 :upper 2))
                                       :objective '(:lex (:minimize (- (square x) x))
                                                    (:maximize y)))
                         :backend (quadratic-staging-backend))))
    (ok (equal (solution-values solution) '((x . 1/2) (y . 2))))
    (ok (equal (solution-objective solution) '(-1/4 2)))))

(deftest squared-levels-then-quadratic-objectives
  ;; :weak and squared, a: x = 0 and b: x = 2: x = 1. Then (y - x)^2 is 0 at
  ;; y = 1, and z, at most 3, is greatest at 3.
  (let* ((backend (quadratic-staging-backend))
         (problem (make-problem :variables '(x y (z :upper 3))
                                :constraints '((:constraint a (= x 0) :strength :weak)
                                               (:constraint b (= x 2) :strength :weak))
                                :objective '(:lex (:minimize (square (- y x))) (:maximize z))
                                :violation :squared))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 1) (y . 1) (z . 3))))
    (ok (equal (solution-violations solution) '((a . 1) (b . 1))))
    (ok (equal (solution-objective solution) '(0 3)))
    (expect-stages backend problem)))

;;; what the backend is given

(deftest-parametrize a-backend-gets-as-it-is-only-what-it-declares-of-0.3.0
    ((capabilities problem-keys as-it-is)
     :rows '(;; strengths and :lex of its own, and :quadratic: the problem
             ;; itself, and the kind of every level is the backend's to honour
             ((:linear :quadratic :strengths :lex)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :violation :squared)
              t)
             ((:linear :quadratic :strengths :lex)
              (:variables ((x :lower 0 :upper 9))
               :objective (:lex (:minimize (square (- x 4))) (:maximize x)))
              t)
             ((:linear :quadratic :strengths)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :objective (:minimize (square x))
               :violation ((:weak :squared)))
              t)
             ((:linear :quadratic)
              (:variables ((x :lower 0 :upper 9)) :objective (:minimize (square (- x 4))))
              t)
             ;; :strengths or :lex is missing: by stages
             ((:linear :quadratic)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :violation :squared)
              nil)
             ((:linear :quadratic :lex)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :violation :squared)
              nil)
             ((:linear :quadratic :strengths)
              (:variables ((x :lower 0 :upper 9))
               :objective (:lex (:minimize (square (- x 4))) (:maximize x)))
              nil)
             ((:linear :quadratic)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :objective (:lex (:minimize (square (- x 4))) (:maximize x))
               :violation :squared)
              nil)))
  (let* ((backend (make-instance 'staging-backend :capabilities capabilities))
         (problem (apply #'make-problem problem-keys))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((x . 4))))
    (if as-it-is
        (ok (equal (staged-problems backend) (list problem)))
        (expect-stages backend problem))))

(deftest a-level-that-is-not-squared-needs-nothing-quadratic
  ;; the squared level has no soft row: the stages are those of 0.2.0, with
  ;; or without an objective
  (dolist (objective '(nil (:minimize x)))
    (let* ((backend (make-instance 'staging-backend))
           (problem (make-problem :variables '(x)
                                  :constraints '((:constraint cap (<= x 5))
                                                 (:constraint want (= x 8) :strength :strong))
                                  :objective objective
                                  :violation '((:weak :squared))))
           (solution (solve problem :backend backend)))
      (ok (equal (solution-values solution) '((x . 5))))
      (ok (every #'only-linear-p (staged-problems backend))))))

;;; budget, exactness

(deftest budget-is-passed-to-the-quadratic-stages
  (let* ((backend (quadratic-staging-backend))
         (solution (solve (squared-level-problem) :backend backend :budget 100000)))
    (ok (eq (solution-status solution) :optimal))
    (ok (every (lambda (call) (eql (second call) 100000)) (staging-backend-calls backend))))
  ;; a stage that answers :budget ends the solve, whichever stage it is
  (let* ((unlimited (quadratic-staging-backend))
         (problem (squared-level-problem))
         (stages (progn (solve problem :backend unlimited)
                   (length (staging-backend-calls unlimited)))))
    (ok (>= stages 1))
    (loop for stage from 1 to stages
          do (let* ((backend (make-instance 'staging-backend
                                            :capabilities (list :linear :quadratic)
                                            :budget-from stage))
                    (solution (solve problem :backend backend)))
               (ok (eq (solution-status solution) :budget))
               (ok (eq (solution-problem solution) problem))
               (ok (null (solution-values solution)))
               (ok (null (solution-violations solution)))
               (ok (= (length (staging-backend-calls backend)) stage)))))
  ;; the reference backend itself, by stages: every solve takes a step
  (let ((solution (solve (squared-level-problem) :backend (make-instance 'reference-backend)
                                                 :budget 0)))
    (ok (eq (solution-status solution) :budget))))

(deftest exactness-through-the-quadratic-stages
  (let ((solution (solve (squared-level-problem)
                         :backend (make-instance 'staging-backend
                                                 :capabilities (list :linear :quadratic)
                                                 :exact-p nil))))
    (ok (eq (solution-status solution) :optimal))
    (ok (not (solution-exact-p solution)))))

;;; the reference backend through the stages: the oracle for squared levels

(deftest the-reference-backend-answers-squared-levels
  (let* ((problem (squared-level-problem))
         (solution (solve problem :backend (make-instance 'reference-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 3))))
    (ok (equal (solution-violations solution) '((a . 3) (b . 3))))
    (ok (solution-exact-p solution))))

(deftest-parametrize generated-problems-with-squared-levels-through-the-stages
    ((seed) :rows (loop for seed from 0 below 12 collect (list seed)))
  ;; a backend with :linear and :quadratic sees stages only, and what it
  ;; answers is as good, level by level, as the reference backend's answer
  (let* ((backend (quadratic-staging-backend))
         (problem (random-squared-problem seed))
         (solution (solve problem :backend backend))
         (expected (solve problem :backend (make-instance 'reference-backend))))
    (ok (eq (solution-status solution) (solution-status expected)))
    (when (eq (solution-status solution) :optimal)
      (ok (eq t (problem-satisfied-p problem (solution-values solution))))
      (ok (equal (problem-violation-totals problem (solution-values solution))
                 (problem-violation-totals problem (solution-values expected))))
      (ok (equal (solution-objective solution) (solution-objective expected))))
    (ok (every #'stage-without-strengths-or-lex-p (staged-problems backend)))))
