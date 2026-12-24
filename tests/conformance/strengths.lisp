(in-package #:optimize-protocol/conformance)

;;; Conformance, 0.2.0: strengths and :lex objectives. Every backend runs
;;; this, through the protocol's stages where it does not declare
;;; :strengths or :lex itself.
;;;
;;; Optimal points are not unique in general. A fixed problem here has one
;;; optimal point, worked out by hand in its comment, and is compared by
;;; values; a generated one is compared with the oracle by status, violation
;;; totals and objectives.

(defun stage-objectives (problem values)
  "The objectives of PROBLEM at VALUES, one number per objective in order,
each with its constant and its quadratic part; NIL without an objective."
  (loop for (nil terms constant quadratic) in (problem-objective-stages problem)
        collect (+ constant
                   (loop for (name . coefficient) in terms
                         sum (* coefficient (cdr (assoc name values))))
                   (quadratic-at quadratic values))))

(defun expected-objective (problem values)
  "What SOLUTION-OBJECTIVE is at VALUES: a list for a :lex objective, a
number for a single one, NIL for none."
  (let ((objectives (stage-objectives problem values)))
    (cond ((null objectives) nil)
          ((member :lex (problem-requirements problem)) objectives)
          (t (first objectives)))))

(defun expect-sound-with-strengths (problem solution)
  "The assertions that hold for the answer to a problem with strengths or a
:lex objective: the shape of the solution for its status, a point that
satisfies the required rows with its violations and objectives, and what
0.2.0 says of duals and certificates for such a problem."
  (let ((status (solution-status solution))
        (names (mapcar #'variable-name (problem-variables problem))))
    (ok (eq (solution-problem solution) problem))
    (ok (member status '(:optimal :infeasible :unbounded)))
    (cond ((eq status :optimal)
           (let ((values (solution-values solution)))
             (ok (equal (mapcar #'car values) names))
             (ok (eq t (problem-satisfied-p problem values)))
             (ok (equal (solution-violations solution) (problem-violations problem values)))
             (ok (equal (solution-objective solution) (expected-objective problem values)))
             (when (capable-p :exact)
               (ok (every #'rationalp (mapcar #'cdr values))))))
          (t
           (ok (null (solution-values solution)))
           (ok (null (solution-objective solution)))
           (ok (null (solution-violations solution)))))
    (when (capable-p :exact)
      (ok (solution-exact-p solution)))
    ;; no duals, and a certificate only for :infeasible: Farkas over the
    ;; required rows and bounds
    (ok (null (solution-duals solution)))
    (cond ((eq status :infeasible)
           (when (capable-p :certificate)
             (let ((certificate (solution-certificate solution)))
               (ok (and (consp certificate) (eq (first certificate) :infeasible)))
               (ok (eq t (check-certificate problem certificate))))))
          (t
           (ok (null (solution-certificate solution)))))))

(defun expect-soft-optimum (problem values violations objective)
  "The backend finds PROBLEM :OPTIMAL at VALUES, its only optimal point,
with VIOLATIONS and OBJECTIVE."
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) values))
    (ok (equal (solution-violations solution) violations))
    (ok (equal (solution-objective solution) objective))
    (expect-sound-with-strengths problem solution)
    solution))

(defun expect-soft-status (problem status)
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) status))
    (expect-sound-with-strengths problem solution)
    solution))

;;; Fixed problems with strengths

(deftest a-level-beats-any-weight-below-it
  ;; near: x = 0, :strong. far: x = 10, :weak with a weight of 10^30. The
  ;; :strong total is 0 at x = 0 only, whatever the weak row then costs.
  (let ((problem (make-problem
                  :variables '(x)
                  :constraints `((:constraint far (= x 10) :strength (:weak ,(expt 10 30)))
                                 (:constraint near (= x 0) :strength :strong)))))
    (expect-soft-optimum problem '((x . 0)) '((far . 10)) nil)
    (ok (equal (problem-violation-totals problem '((x . 0)))
               (list 0 0 (expt 10 31)))))
  ;; and :medium beats :weak the same way: x = 3
  (expect-soft-optimum
   (make-problem :variables '(x)
                 :constraints '((:constraint a (= x 7) :strength (:weak 1000))
                                (:constraint b (= x 3) :strength (:medium 1/1000))))
   '((x . 3)) '((a . 4)) nil))

(deftest weights-compare-inside-a-level
  ;; |x| + 3 |x - 10| is 30 at 0, 10 at 10, and falls all the way between:
  ;; least at 10 only
  (expect-soft-optimum
   (make-problem :variables '(x)
                 :constraints '((:constraint a (= x 0) :strength :medium)
                                (:constraint b (= x 10) :strength (:medium 3))))
   '((x . 10)) '((a . 10)) nil)
  ;; with the weights the other way round, 3 |x| + |x - 10|: least at 0 only
  (expect-soft-optimum
   (make-problem :variables '(x)
                 :constraints '((:constraint a (= x 0) :strength (:medium 3))
                                (:constraint b (= x 10) :strength :medium)))
   '((x . 0)) '((b . 10)) nil)
  ;; equal weights: |x| + |x - 10| is 10 everywhere on [0, 10]. Many optimal
  ;; points, one total.
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint a (= x 0) :strength :medium)
                                               (:constraint b (= x 10) :strength :medium))))
         (solution (expect-soft-status problem :optimal)))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(0 10 0)))
    (ok (<= 0 (solution-value solution 'x) 10))))

(deftest a-problem-with-its-own-levels
  ;; must, want, wish. r: x >= 3 (must) holds from 3 on; then q: x = 2
  ;; (want) is nearest at 3; p: x = 1 (wish) has no say left.
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint p (= x 1) :strength wish)
                                              (:constraint q (= x 2) :strength want)
                                              (:constraint r (>= x 3) :strength must))
                               :levels '(must want wish))))
    (expect-soft-optimum problem '((x . 3)) '((p . 2) (q . 1)) nil)
    (ok (equal (problem-violation-totals problem '((x . 3))) '(0 1 2)))))

(deftest soft-inequalities
  ;; x in [0, 10]. low: x <= 4, :strong, holds up to 4; high: x >= 6, :weak,
  ;; is then nearest at 4: short by 2. slack: x <= 9, :medium, holds there
  ;; and is not a violation.
  (expect-soft-optimum
   (make-problem :variables '((x :lower 0 :upper 10))
                 :constraints '((:constraint low (<= x 4) :strength :strong)
                                (:constraint slack (<= x 9) :strength :medium)
                                (:constraint high (>= x 6) :strength :weak)))
   '((x . 4)) '((high . 2)) nil)
  ;; a soft inequality that holds everywhere costs nothing: the objective
  ;; decides, x = 0
  (expect-soft-optimum
   (make-problem :variables '((x :lower 0 :upper 10))
                 :constraints '((:constraint easy (<= x 20) :strength :strong))
                 :objective '(:minimize x))
   '((x . 0)) '() 0))

(deftest a-soft-row-that-cannot-be-met
  ;; cap: x <= 5 is required; want: x = 8 is nearest at 5; never: 0 = 1
  ;; mentions no variable and is violated by 1 everywhere. Still :optimal.
  (expect-soft-optimum
   (make-problem :variables '(x)
                 :constraints '((:constraint cap (<= x 5))
                                (:constraint want (= x 8) :strength :strong)
                                (:constraint never (= 0 1) :strength :weak)))
   '((x . 5)) '((want . 3) (never . 1)) nil))

(deftest required-rows-infeasible-under-soft-rows
  ;; lo: x >= 5 against hi: x <= 3; the soft row between them changes
  ;; nothing. The core is over the required rows.
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((:constraint lo (>= x 5))
                                              (:constraint want (= x 4) :strength :strong)
                                              (:constraint hi (<= x 3))
                                              (:constraint other (<= y 10)))
                               :objective '(:minimize y))))
    (expect-soft-status problem :infeasible)
    (ok (equal (multiple-value-list (infeasible-core problem :backend *backend*))
               '((lo hi) t))))
  ;; soft rows that cannot hold together are no core
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint a (= x 1) :strength :strong)
                                              (:constraint b (= x 2) :strength :strong)
                                              (:constraint c (<= x 0))))))
    (ok (equal (multiple-value-list (infeasible-core problem :backend *backend*))
               '(nil nil)))
    ;; |x - 1| + |x - 2| under x <= 0: least at 0
    (expect-soft-optimum problem '((x . 0)) '((a . 1) (b . 2)) nil)))

(deftest soft-rows-come-before-the-objective
  ;; x in [0, 10]; want: x = 7, :weak; minimise x. The objective alone would
  ;; take 0.
  (expect-soft-optimum
   (make-problem :variables '((x :lower 0 :upper 10))
                 :constraints '((:constraint want (= x 7) :strength :weak))
                 :objective '(:minimize x))
   '((x . 7)) '() 7)
  ;; the objective decides among the points the soft rows leave: on
  ;; x + y = 6 with x, y >= 0, x - y is greatest at (6 0)
  (expect-soft-optimum
   (make-problem :variables '((x :lower 0) (y :lower 0))
                 :constraints '((:constraint sum (= (+ x y) 6) :strength :strong))
                 :objective '(:maximize (- x y)))
   '((x . 6) (y . 0)) '() 6)
  ;; cap: x <= 5 required; want: x = 8, :strong; low: x <= 3, :weak;
  ;; maximise x. want is nearest at 5 only.
  (expect-soft-optimum
   (make-problem :variables '(x)
                 :constraints '((:constraint cap (<= x 5))
                                (:constraint want (= x 8) :strength :strong)
                                (:constraint low (<= x 3) :strength :weak))
                 :objective '(:maximize x))
   '((x . 5)) '((want . 3) (low . 2)) 5))

(deftest unbounded-after-the-soft-rows
  ;; s holds x at 1; nothing holds y, which the objective sends up
  (expect-soft-status
   (make-problem :variables '(x y)
                 :constraints '((:constraint s (= x 1) :strength :weak))
                 :objective '(:maximize y))
   :unbounded)
  ;; unbounded only away from where the soft row is met: :optimal, y = 2
  (expect-soft-optimum
   (make-problem :variables '(x y)
                 :constraints '((:constraint s (= y 2) :strength :weak)
                                (:constraint r (= x 1)))
                 :objective '(:maximize y))
   '((x . 1) (y . 2)) '() 2))

;;; :lex objectives

(defun triangle-problem (&rest objectives)
  "x + y <= 4, x >= 0, y >= 0 under (:lex OBJECTIVES...): the triangle with
vertices (0 0), (4 0) and (0 4)."
  (make-problem :variables '(x y)
                :constraints '((:constraint sum (<= (+ x y) 4))
                               (:constraint x0 (>= x 0))
                               (:constraint y0 (>= y 0)))
                :objective (cons :lex objectives)))

(deftest lex-objectives-in-order
  ;; x is greatest at (4 0) only; the second objective has nothing to choose
  (expect-soft-optimum (triangle-problem '(:maximize x) '(:maximize (+ y 10)))
                       '((x . 4) (y . 0)) '() '(4 10))
  ;; the other way round: y + 10 is greatest at (0 4) only
  (expect-soft-optimum (triangle-problem '(:maximize (+ y 10)) '(:maximize x))
                       '((x . 0) (y . 4)) '() '(14 0))
  ;; the second decides among the optima of the first: x + y is 4 on the
  ;; edge from (4 0) to (0 4), where x is least at (0 4)
  (expect-soft-optimum (triangle-problem '(:maximize (+ x y)) '(:minimize x))
                       '((x . 0) (y . 4)) '() '(4 0))
  ;; three: x + y = 4, then y - x is least at (4 0); the third is constant
  (expect-soft-optimum (triangle-problem '(:maximize (+ x y)) '(:minimize (- y x)) '(:maximize 7))
                       '((x . 4) (y . 0)) '() '(4 -4 7))
  ;; a :lex of one: a list of one
  (expect-soft-optimum (triangle-problem '(:maximize (- x y)))
                       '((x . 4) (y . 0)) '() '(4)))

(deftest lex-objectives-and-statuses
  ;; the second is unbounded where the first is at its optimum, x = 0
  (expect-soft-status (make-problem :variables '((x :lower 0) y)
                                    :objective '(:lex (:minimize x) (:maximize y)))
                      :unbounded)
  ;; the first is unbounded
  (expect-soft-status (make-problem :variables '((x :lower 0) y)
                                    :objective '(:lex (:maximize y) (:minimize x)))
                      :unbounded)
  ;; the second would be unbounded, but the first pins it: y <= x, x least
  (expect-soft-optimum (make-problem :variables '((x :lower 0) y)
                                     :constraints '((:constraint r (<= y x)))
                                     :objective '(:lex (:minimize x) (:maximize y)))
                       '((x . 0) (y . 0)) '() '(0 0))
  ;; infeasible, whatever the objectives
  (expect-soft-status (make-problem :variables '((x :lower 4 :upper 1))
                                    :objective '(:lex (:minimize x) (:maximize x)))
                      :infeasible))

(deftest lex-after-the-soft-rows
  ;; sum: x + y = 6, :strong, on x, y >= 0; then x - y greatest: (6 0); the
  ;; second objective has nothing left to choose
  (expect-soft-optimum
   (make-problem :variables '((x :lower 0) (y :lower 0))
                 :constraints '((:constraint sum (= (+ x y) 6) :strength :strong))
                 :objective '(:lex (:maximize (- x y)) (:minimize (+ x 1))))
   '((x . 6) (y . 0)) '() '(6 7)))

(deftest exact-third-with-strengths
  ;; 3 |x - 1| + |x| on x <= 1/3 (required): falling up to 1, so least at
  ;; the bound, 1/3, exactly
  (let ((solution (expect-soft-optimum
                   (make-problem :variables '(x)
                                 :constraints '((:constraint cap (<= (* 3 x) 1))
                                                (:constraint a (= x 1) :strength (:weak 3))
                                                (:constraint b (= x 0) :strength :weak)))
                   '((x . 1/3)) '((a . 2/3) (b . 1/3)) nil)))
    (ok (eql (solution-value solution 'x) 1/3))))

;;; The oracle: generated problems with strengths

(defun expect-oracle-agreement-with-strengths (problem)
  "The backend's answer to PROBLEM equals the reference's in status,
violation totals and objectives: the optimal point itself may differ."
  (let ((expected (oracle problem))
        (actual (answer problem)))
    (ok (eq (solution-status actual) (solution-status expected)))
    (when (and (eq (solution-status actual) :optimal)
               (eq (solution-status expected) :optimal))
      (ok (equal (problem-violation-totals problem (solution-values actual))
                 (problem-violation-totals problem (solution-values expected))))
      (ok (equal (solution-objective actual) (solution-objective expected))))
    (expect-sound-with-strengths problem actual)))

(deftest-parametrize generated-problems-with-strengths-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 40 collect (list seed)))
  (expect-oracle-agreement-with-strengths (random-soft-problem seed)))

(deftest-parametrize generated-one-variable-problems-with-strengths-equal-the-oracle
    ((seed) :rows (loop for seed from 100 below 120 collect (list seed)))
  (expect-oracle-agreement-with-strengths
   (random-soft-problem seed :variables 1 :constraints 1 :soft 3)))

(deftest-parametrize cores-of-generated-problems-with-strengths
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (let ((problem (random-soft-problem seed)))
    (multiple-value-bind (ids infeasible-p) (infeasible-core problem :backend *backend*)
      (cond ((eq (solution-status (oracle problem)) :infeasible)
             (ok (eq infeasible-p t))
             ;; ids of required rows and bounds, never of a soft row
             (ok (null (intersection ids (mapcar #'first (problem-soft-rows problem))
                                     :test #'equal)))
             (expect-irreducible-core problem ids))
            (t
             (ok (null infeasible-p))
             (ok (null ids)))))))

;;; Budget, through the stages or not

(deftest budget-with-strengths
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint cap (<= x 5))
                                              (:constraint want (= x 8) :strength :strong))
                               :objective '(:maximize x))))
    ;; every solve takes a step
    (let ((solution (answer problem :budget 0)))
      (ok (eq (solution-status solution) :budget))
      (ok (eq (solution-problem solution) problem))
      (ok (null (solution-values solution)))
      (ok (null (solution-violations solution)))
      (ok (null (solution-certificate solution))))
    ;; STORE-VALUE goes on to the answer
    (multiple-value-bind (solution reported) (budget-run problem 0 1000000)
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) '((x . 5))))
      (ok (consp reported))
      (ok (every #'zerop reported)))
    ;; no handler: :budget
    (multiple-value-bind (solution reported) (budget-run problem 0 nil)
      (ok (eq (solution-status solution) :budget))
      (ok (equal reported '(0))))))
