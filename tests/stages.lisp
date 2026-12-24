(in-package #:optimize-protocol/tests)

;;; SOLVE for problems with strengths and :lex objectives: by stages through
;;; a backend that does not declare them, as it is to one that does; and
;;; INFEASIBLE-CORE over the required part.

(defclass staging-backend ()
  ((capabilities :initarg :capabilities :initform (list :linear)
                 :reader staging-backend-capabilities)
   (exact-p :initarg :exact-p :initform t :reader staging-backend-exact-p)
   (budget-from :initarg :budget-from :initform nil :reader staging-backend-budget-from
                :documentation "From this call on (the first is 1) the answer is :BUDGET.")
   (calls :initform '() :accessor staging-backend-calls))
  (:documentation "Records (problem budget) per call, last call first, and
answers with the status and the optimal values of the reference backend,
and its Farkas multipliers: no duals."))

(defmethod backend-capabilities ((backend staging-backend))
  (staging-backend-capabilities backend))

(defmethod backend-solve ((backend staging-backend) problem &key budget)
  (push (list problem budget) (staging-backend-calls backend))
  (let ((exact-p (staging-backend-exact-p backend))
        (budget-from (staging-backend-budget-from backend)))
    (if (and budget-from (>= (length (staging-backend-calls backend)) budget-from))
        (make-solution problem :budget :exact-p exact-p)
        (let ((solution (solve problem :backend (make-instance 'reference-backend))))
          (ecase (solution-status solution)
            (:optimal
             (make-solution problem :optimal :values (solution-values solution)
                                             :exact-p exact-p))
            (:infeasible
             (make-solution problem :infeasible
                                    :multipliers (getf (rest (solution-certificate solution))
                                                       :multipliers)
                                    :exact-p exact-p))
            (:unbounded
             (make-solution problem :unbounded :exact-p exact-p)))))))

(defun staged-problems (backend)
  "The problems BACKEND was given, first call first."
  (reverse (mapcar #'first (staging-backend-calls backend))))

(defun only-linear-p (problem)
  (equal (problem-requirements problem) '(:linear)))

(defun panel-problem ()
  "x and y free. Required: cap x + y <= 10. Soft: wide x = 8 (:strong), tall
y >= 5 (:strong, weight 2), low x <= 3 (:weak). Minimise x + y.

By hand. :strong costs |x - 8| + 2 max(0, 5 - y). At (5 5) it is 3. Moving
along cap to (5 + t, 5 - t) costs 3 + t; x below 5 with y = 5 costs more
than 3; y above 5 pushes x below 5 one for one. So (5 5) is the only point
with the least :strong total, 3; there low is violated by 2 and x + y is
10. Small enough for the reference backend behind the stages."
  (make-problem
   :variables '(x y)
   :constraints '((:constraint cap (<= (+ x y) 10))
                  (:constraint wide (= x 8) :strength :strong)
                  (:constraint tall (>= y 5) :strength (:strong 2))
                  (:constraint low (<= x 3) :strength :weak))
   :objective '(:minimize (+ x y))))

(defun tiny-soft-problem ()
  "cap: x <= 5 required; want: x = 8, :strong; low: x <= 3, :weak; maximise
x. want is nearest at 5, the only such point: short by 3, low over by 2,
objective 5."
  (make-problem :variables '(x)
                :constraints '((:constraint cap (<= x 5))
                               (:constraint want (= x 8) :strength :strong)
                               (:constraint low (<= x 3) :strength :weak))
                :objective '(:maximize x)))

;;; by stages

(deftest strengths-through-a-linear-backend
  ;; PANEL-PROBLEM has one optimal point, (5 5): see its documentation
  (let* ((backend (make-instance 'staging-backend))
         (problem (panel-problem))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    ;; a solution of the original problem
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((x . 5) (y . 5))))
    (ok (equal (solution-violations solution) '((wide . 3) (low . 2))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(3 0 2)))
    (ok (eql (solution-objective solution) 10))
    (ok (equal (values-of (lambda () (solution-value solution 'y))) '(5 t)))
    (ok (solution-exact-p solution))
    ;; no duals and no certificate for it in 0.2.0
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    ;; the backend saw problems that require only :linear, and never this one
    (ok (consp (staged-problems backend)))
    (ok (every #'only-linear-p (staged-problems backend)))
    (ok (notany (lambda (staged) (eq staged problem)) (staged-problems backend))))
  (let* ((backend (make-instance 'staging-backend))
         (problem (tiny-soft-problem))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 5))))
    (ok (equal (solution-violations solution) '((want . 3) (low . 2))))
    (ok (eql (solution-objective solution) 5))
    (ok (every #'only-linear-p (staged-problems backend)))))

(deftest a-level-is-not-traded-for-a-weaker-one
  ;; strong: x = 0. weak, with a weight of 10^30: x = 10. The only point
  ;; with a :strong total of 0 is x = 0.
  (let* ((problem (make-problem
                   :variables '(x)
                   :constraints `((:constraint far (= x 10)
                                               :strength (:weak ,(expt 10 30)))
                                  (:constraint near (= x 0) :strength :strong))))
         (solution (solve problem :backend (make-instance 'staging-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 0))))
    (ok (equal (solution-violations solution) '((far . 10))))
    (ok (equal (problem-violation-totals problem (solution-values solution))
               (list 0 0 (* 10 (expt 10 30)))))
    (ok (null (solution-objective solution)))))

(deftest soft-constraints-come-before-the-objective
  ;; x in [0, 10]; want: x = 7, :weak; minimise x. The objective alone
  ;; would take 0; the soft row is met first, so 7.
  (let* ((problem (make-problem :variables '((x :lower 0 :upper 10))
                                :constraints '((:constraint want (= x 7) :strength :weak))
                                :objective '(:minimize x)))
         (backend (make-instance 'staging-backend))
         (solution (solve problem :backend backend)))
    (ok (equal (solution-values solution) '((x . 7))))
    (ok (eql (solution-objective solution) 7))
    (ok (null (solution-violations solution)))
    (ok (every #'only-linear-p (staged-problems backend))))
  ;; and the objective decides among the points the soft rows leave: on
  ;; x + y = 6 with x, y >= 0, x - y is greatest at (6 0)
  (let* ((problem (make-problem :variables '((x :lower 0) (y :lower 0))
                                :constraints '((:constraint sum (= (+ x y) 6) :strength :strong))
                                :objective '(:maximize (- x y))))
         (solution (solve problem :backend (make-instance 'staging-backend))))
    (ok (equal (solution-values solution) '((x . 6) (y . 0))))
    (ok (eql (solution-objective solution) 6))))

(deftest lex-through-a-linear-backend
  ;; on x + y <= 4, x, y >= 0: x is greatest at (4 0), and there y + 10 is
  ;; 10; y + 10 is greatest at (0 4), 14, and there x is 0
  (let* ((backend (make-instance 'staging-backend))
         (problem (lex-problem '(:maximize x) '(:maximize (+ y 10))))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((x . 4) (y . 0))))
    (ok (equal (solution-objective solution) '(4 10)))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))
    (ok (consp (staged-problems backend)))
    (ok (every #'only-linear-p (staged-problems backend))))
  (let ((solution (solve (lex-problem '(:maximize (+ y 10)) '(:maximize x))
                         :backend (make-instance 'staging-backend))))
    (ok (equal (solution-values solution) '((x . 0) (y . 4))))
    (ok (equal (solution-objective solution) '(14 0))))
  ;; the second objective decides among the optima of the first: x + y is 4
  ;; on a whole edge, and x is least on it at (0 4)
  (let ((solution (solve (lex-problem '(:maximize (+ x y)) '(:minimize x))
                         :backend (make-instance 'staging-backend))))
    (ok (equal (solution-values solution) '((x . 0) (y . 4))))
    (ok (equal (solution-objective solution) '(4 0))))
  ;; a :lex of one
  (let ((solution (solve (lex-problem '(:maximize (- x y)))
                         :backend (make-instance 'staging-backend))))
    (ok (equal (solution-values solution) '((x . 4) (y . 0))))
    (ok (equal (solution-objective solution) '(4)))))

(deftest a-backend-that-declares-them-gets-the-problem-as-it-is
  (let* ((backend (make-instance 'staging-backend
                                 :capabilities (list :linear :strengths :lex)))
         (soft (tiny-soft-problem))
         (lex (lex-problem '(:maximize x) '(:maximize (+ y 10))))
         (solution (solve soft :backend backend :budget 9)))
    (ok (equal (solution-values solution) '((x . 5))))
    (solve lex :backend backend)
    ;; one call each, with the problem itself and the budget
    (ok (= 2 (length (staging-backend-calls backend))))
    (ok (eq (first (staged-problems backend)) soft))
    (ok (eq (second (staged-problems backend)) lex))
    (ok (equal (mapcar #'second (reverse (staging-backend-calls backend))) '(9 nil)))))

(deftest-parametrize a-backend-gets-as-it-is-only-what-it-declares
    ((capabilities problem-keys as-it-is)
     :rows '(;; all that the problem requires is declared
             ((:linear :strengths)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak)))
              t)
             ((:linear :lex)
              (:variables ((x :lower 0 :upper 9)) :objective (:lex (:maximize x)))
              t)
             ;; one of the two is missing: by stages
             ((:linear :lex)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak)))
              nil)
             ((:linear :strengths)
              (:variables ((x :lower 0 :upper 9)) :objective (:lex (:maximize x)))
              nil)
             ((:linear :strengths)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :objective (:lex (:maximize x)))
              nil)
             ((:linear)
              (:variables ((x :lower 0 :upper 9))
               :constraints ((:constraint c (= x 4) :strength :weak))
               :objective (:lex (:maximize x)))
              nil)))
  (let* ((backend (make-instance 'staging-backend :capabilities capabilities))
         (problem (apply #'make-problem problem-keys))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (if as-it-is
        (ok (equal (staged-problems backend) (list problem)))
        (ok (and (consp (staged-problems backend))
                 (every #'only-linear-p (staged-problems backend)))))))

;;; statuses through the stages

(deftest required-rows-infeasible-under-soft-ones
  ;; soft rows never make a problem infeasible, and never make it feasible
  (let* ((backend (make-instance 'staging-backend))
         (problem (soft-conflict-problem))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :infeasible))
    (ok (eq (solution-problem solution) problem))
    (ok (null (solution-values solution)))
    (ok (null (solution-violations solution)))
    (ok (null (solution-objective solution)))
    ;; the backend's Farkas certificate, over the required rows
    (let ((certificate (solution-certificate solution)))
      (ok (and (consp certificate) (eq (first certificate) :infeasible)))
      (ok (equal (mapcar #'car (getf (rest certificate) :multipliers)) '(lo hi)))
      (ok (eq t (check-certificate problem certificate))))
    (ok (every #'only-linear-p (staged-problems backend))))
  ;; a backend with no certificate: none
  (let ((solution (solve (soft-conflict-problem) :backend (make-instance 'plain-backend))))
    (ok (eq (solution-status solution) :infeasible))
    (ok (null (solution-certificate solution)))))

(deftest a-soft-row-that-cannot-be-met-is-not-infeasible
  ;; cap: x <= 5 required, want: x = 8: the nearest is 5, short by 3
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint cap (<= x 5))
                                               (:constraint want (= x 8) :strength :strong))))
         (solution (solve problem :backend (make-instance 'staging-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 5))))
    (ok (equal (solution-violations solution) '((want . 3)))))
  ;; two soft rows against each other, same level, weights 1 and 3: the
  ;; heavier one wins, |x| + 3 |x - 10| is least at 10
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint a (= x 0) :strength :medium)
                                               (:constraint b (= x 10) :strength (:medium 3)))))
         (solution (solve problem :backend (make-instance 'staging-backend))))
    (ok (equal (solution-values solution) '((x . 10))))
    (ok (equal (solution-violations solution) '((a . 10))))))

(deftest unbounded-after-the-levels
  ;; s holds x at 1; nothing holds y, which the objective sends up
  (let* ((backend (make-instance 'staging-backend))
         (problem (make-problem :variables '(x y)
                                :constraints '((:constraint s (= x 1) :strength :weak))
                                :objective '(:maximize y)))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :unbounded))
    (ok (eq (solution-problem solution) problem))
    (ok (null (solution-values solution)))
    (ok (null (solution-objective solution)))
    (ok (null (solution-violations solution)))
    ;; no certificate for it in 0.2.0
    (ok (null (solution-certificate solution)))
    (ok (every #'only-linear-p (staged-problems backend))))
  ;; unbounded only away from where the soft row is met: not unbounded
  (let ((solution (solve (make-problem :variables '(x y)
                                       :constraints '((:constraint s (= y 2) :strength :weak)
                                                      (:constraint r (= x 1)))
                                       :objective '(:maximize y))
                         :backend (make-instance 'staging-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 1) (y . 2))))
    (ok (eql (solution-objective solution) 2))))

(deftest unbounded-lex-objectives
  ;; the second is unbounded where the first is at its optimum, x = 0
  (let ((solution (solve (make-problem :variables '((x :lower 0) y)
                                       :objective '(:lex (:minimize x) (:maximize y)))
                         :backend (make-instance 'staging-backend))))
    (ok (eq (solution-status solution) :unbounded))
    (ok (null (solution-values solution)))
    (ok (null (solution-certificate solution))))
  ;; the first is unbounded
  (let ((solution (solve (make-problem :variables '((x :lower 0) y)
                                       :objective '(:lex (:maximize y) (:minimize x)))
                         :backend (make-instance 'staging-backend))))
    (ok (eq (solution-status solution) :unbounded)))
  ;; the second would be unbounded, but the first pins it: y <= x, x least
  (let ((solution (solve (make-problem :variables '((x :lower 0) y)
                                       :constraints '((:constraint r (<= y x)))
                                       :objective '(:lex (:minimize x) (:maximize y)))
                         :backend (make-instance 'staging-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 0) (y . 0))))
    (ok (equal (solution-objective solution) '(0 0)))))

(deftest exactness-is-that-of-the-backend-s-answers
  (ok (solution-exact-p (solve (tiny-soft-problem) :backend (make-instance 'staging-backend))))
  (let ((solution (solve (tiny-soft-problem)
                         :backend (make-instance 'staging-backend :exact-p nil))))
    (ok (eq (solution-status solution) :optimal))
    (ok (not (solution-exact-p solution))))
  (let ((solution (solve (soft-conflict-problem)
                         :backend (make-instance 'staging-backend :exact-p nil))))
    (ok (eq (solution-status solution) :infeasible))
    (ok (not (solution-exact-p solution)))))

;;; the checks

(deftest strengths-and-lex-are-never-missing
  ;; a backend that lacks :integer, for a problem with strengths and :lex
  (let* ((problem (make-problem :variables '((n :kind :integer :lower 0 :upper 5))
                                :constraints '((:constraint c (= n 3) :strength :weak))
                                :objective '(:lex (:minimize n))))
         (backend (make-instance 'staging-backend))
         (condition (handler-case (progn (solve problem :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (equal (optimize-unsupported-missing condition) '(:integer)))
    (ok (eq (optimize-unsupported-backend condition) backend))
    ;; before the backend runs
    (ok (null (staging-backend-calls backend))))
  ;; a backend with nothing
  (let* ((backend (make-instance 'staging-backend :capabilities '()))
         (condition (handler-case
                        (progn (solve (make-problem
                                       :variables '((n :kind :integer))
                                       :constraints '((:constraint c (= n 3) :strength :weak))
                                       :objective '(:lex (:minimize n)))
                                      :backend backend)
                          nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (null (set-exclusive-or (optimize-unsupported-missing condition) '(:linear :integer)))))
  ;; without :linear, strengths or not
  (let* ((backend (make-instance 'staging-backend :capabilities (list :exact :strengths)))
         (condition (handler-case (progn (solve (tiny-soft-problem) :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (equal (optimize-unsupported-missing condition) '(:linear))))
  ;; USE-BACKEND gives a backend that can take it, by stages
  (let* ((weak (make-instance 'staging-backend :capabilities '()))
         (linear (make-instance 'staging-backend))
         (solution (handler-bind ((optimize-unsupported
                                    (lambda (condition) (use-backend linear condition))))
                     (solve (tiny-soft-problem) :backend weak))))
    (ok (equal (solution-values solution) '((x . 5))))
    (ok (null (staging-backend-calls weak)))
    (ok (every #'only-linear-p (staged-problems linear)))))

;;; budget

(deftest budget-is-passed-to-each-stage
  (let ((backend (make-instance 'staging-backend)))
    (solve (tiny-soft-problem) :backend backend :budget 100000)
    (ok (consp (staging-backend-calls backend)))
    (ok (every (lambda (call) (eql (second call) 100000)) (staging-backend-calls backend))))
  (let ((backend (make-instance 'staging-backend)))
    (solve (tiny-soft-problem) :backend backend)
    (ok (consp (staging-backend-calls backend)))
    (ok (every (lambda (call) (null (second call))) (staging-backend-calls backend)))))

(deftest a-stage-that-answers-budget-ends-the-solve
  ;; whichever stage it is: the count of stages is the protocol's business
  (let* ((unlimited (make-instance 'staging-backend))
         (problem (tiny-soft-problem))
         (stages (progn (solve problem :backend unlimited)
                   (length (staging-backend-calls unlimited)))))
    (ok (>= stages 1))
    (loop for stage from 1 to stages
          do (let* ((backend (make-instance 'staging-backend :budget-from stage))
                    (solution (solve problem :backend backend)))
               (ok (eq (solution-status solution) :budget))
               (ok (eq (solution-problem solution) problem))
               (ok (null (solution-values solution)))
               (ok (null (solution-violations solution)))
               (ok (null (solution-objective solution)))
               (ok (null (solution-certificate solution)))
               ;; no stage after it
               (ok (= (length (staging-backend-calls backend)) stage))))))

(deftest budget-through-the-stages-of-the-reference-backend
  (let ((backend (make-instance 'reference-backend)))
    ;; every solve takes a step: a budget of 0 runs out in the first stage
    (let ((solution (solve (tiny-soft-problem) :backend backend :budget 0)))
      (ok (eq (solution-status solution) :budget))
      (ok (null (solution-values solution))))
    ;; STORE-VALUE in each stage goes on to the answer
    (let* ((signals 0)
           (solution (handler-bind ((optimize-budget-exceeded
                                      (lambda (condition)
                                        (incf signals)
                                        (store-value 1000000 condition))))
                       (solve (tiny-soft-problem) :backend backend :budget 0))))
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) '((x . 5))))
      (ok (>= signals 1)))
    ;; enough for every stage
    (ok (eq (solution-status (solve (tiny-soft-problem) :backend backend :budget 1000000))
            :optimal))))

;;; infeasible-core over the required part

(defclass core-recording-backend (recording-backend)
  ((core-problems :initform '() :accessor core-recording-backend-problems))
  (:default-initargs :capabilities (list :linear :core))
  (:documentation "Its own core method records the problem it is given and
answers NIL and NIL."))

(defmethod backend-infeasible-core ((backend core-recording-backend) problem &key minimal)
  (declare (ignore minimal))
  (push problem (core-recording-backend-problems backend))
  (values nil nil))

(deftest the-core-method-is-given-the-required-part
  (let* ((backend (make-instance 'core-recording-backend))
         (problem (soft-problem)))
    (ok (equal (values-of (lambda () (infeasible-core problem :backend backend)))
               '(nil nil)))
    (let ((given (first (core-recording-backend-problems backend))))
      (ok (= 1 (length (core-recording-backend-problems backend))))
      ;; the same variables, the required constraints with their ids
      (ok (equal (problem-variables given) (problem-variables problem)))
      (ok (equal (problem-rows given) (problem-rows problem)))
      ;; no soft constraints, no objective
      (ok (null (problem-soft-rows given)))
      (ok (null (problem-objective given)))
      (ok (equal (problem-requirements given) '(:linear))))
    ;; its solve method was not asked
    (ok (null (recording-backend-calls backend)))))

(deftest the-core-checks-run-on-the-required-part
  ;; :integer is still required of the backend
  (let* ((backend (make-instance 'core-recording-backend))
         (problem (make-problem :variables '((n :kind :integer))
                                :constraints '((:constraint c (= n 3) :strength :weak))))
         (condition (handler-case (progn (infeasible-core problem :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (equal (optimize-unsupported-missing condition) '(:integer)))
    (ok (null (core-recording-backend-problems backend))))
  ;; strengths and :lex are not: the control
  (let ((backend (make-instance 'core-recording-backend)))
    (infeasible-core (lex-problem '(:maximize x) '(:minimize y)) :backend backend)
    (ok (= 1 (length (core-recording-backend-problems backend))))
    (ok (null (problem-objective (first (core-recording-backend-problems backend)))))))

(deftest core-of-a-problem-with-strengths
  (let ((backend (make-instance 'reference-backend)))
    ;; the required rows that cannot hold together; a soft row is never in it
    (ok (equal (values-of (lambda () (infeasible-core (soft-conflict-problem) :backend backend)))
               '((lo hi) t)))
    (ok (equal (values-of (lambda ()
                            (infeasible-core (soft-conflict-problem)
                                             :backend (make-instance 'plain-backend))))
               '((lo hi) t)))
    ;; a bare relation after a soft row keeps its position as id, and a
    ;; bound is a row of the core
    (ok (equal (values-of
                (lambda ()
                  (infeasible-core
                   (make-problem :variables '((x :upper 3) y)
                                 :constraints '((:constraint s (= x 9) :strength :strong)
                                                (>= x 5)
                                                (:constraint other (<= y 1)))
                                 :objective '(:lex (:minimize y) (:maximize x)))
                   :backend backend)))
               '((1 (:upper x)) t)))
    ;; soft rows against each other, and against required ones, are no core
    (ok (equal (values-of
                (lambda ()
                  (infeasible-core
                   (make-problem :variables '(x)
                                 :constraints '((:constraint a (= x 1) :strength :strong)
                                                (:constraint b (= x 2) :strength :strong)
                                                (:constraint c (<= x 0))))
                   :backend backend)))
               '(nil nil)))
    (ok (equal (values-of (lambda () (infeasible-core (soft-problem) :backend backend)))
               '(nil nil)))))
