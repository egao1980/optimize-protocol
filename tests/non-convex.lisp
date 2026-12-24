(in-package #:optimize-protocol/tests)

;;; SOLVE and the two requirements of 0.3.0. :quadratic is a capability like
;;; any other: a backend without it is refused, never approximated.
;;; :nonconvex is refused with OPTIMIZE-NON-CONVEX, which names the objective
;;; and a direction, and offers USE-VALUE beside USE-BACKEND.
;;; RECORDING-BACKEND (solve.lisp) solves nothing and records its calls;
;;; STAGING-BACKEND (stages.lisp) answers with the reference backend.

(defun bowl-problem ()
  "Minimise (x - 3)^2 + (y - 2)^2 on right: x <= 1, top: y <= 1: convex, the
optimum 5 at (1 1)."
  (make-problem :variables '(x y)
                :constraints '((:constraint right (<= x 1))
                               (:constraint top (<= y 1)))
                :objective '(:minimize (+ (square (- x 3)) (square (- y 2))))))

(defun saddle-problem ()
  "Minimise x.y on the unit box: not convex, x.y is negative along (1 -1)."
  (make-problem :variables '((x :lower 0 :upper 1) (y :lower 0 :upper 1))
                :objective '(:minimize (* x y))))

(defun squared-level-problem ()
  "x free; a: x = 0 and b: x = 6, both :weak, the weak level squared."
  (make-problem :variables '(x)
                :constraints '((:constraint a (= x 0) :strength :weak)
                               (:constraint b (= x 6) :strength :weak))
                :violation '((:weak :squared))))

(defun refusal-of (thunk)
  "What calling THUNK signals as an OPTIMIZE-UNSUPPORTED: a list of the
condition and, as seen from a handler, whether the restarts USE-BACKEND and
USE-VALUE were there. NIL when THUNK returns."
  (let ((restarts nil))
    (handler-case
        (handler-bind ((optimize-unsupported
                         (lambda (condition)
                           (setf restarts
                                 (list (and (find-restart 'use-backend condition) t)
                                       (and (find-restart 'use-value condition) t))))))
          (funcall thunk)
          nil)
      (optimize-unsupported (condition)
        (list condition restarts)))))

;;; a backend without :quadratic

(deftest-parametrize a-backend-without-quadratic-is-refused
    ((capabilities problem-keys missing)
     :rows '(;; an objective with a quadratic term
             ((:linear)
              (:variables (x) :objective (:minimize (square x)))
              (:quadratic))
             ((:linear :exact :duals :certificate)
              (:variables (x y) :objective (:maximize (- x (square (- x y)))))
              (:quadratic))
             ;; a squared level with a soft row: :strengths is never missing,
             ;; :quadratic is
             ((:linear)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :violation :squared)
              (:quadratic))
             ;; a backend with strengths and :lex of its own must declare it
             ((:linear :strengths :lex)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :violation ((:weak :squared)))
              (:quadratic))
             ((:linear :strengths :lex)
              (:variables (x) :objective (:lex (:minimize x) (:minimize (square x))))
              (:quadratic))
             ;; a quadratic objective in a :lex: :lex is never missing
             ((:linear)
              (:variables (x) :objective (:lex (:minimize x) (:minimize (square x))))
              (:quadratic))
             ;; with whatever else is missing, in the order of the requirements
             ((:linear)
              (:variables ((n :kind :integer)) :objective (:minimize (square n)))
              (:integer :quadratic))
             ((:exact)
              (:variables (x) :objective (:minimize (square x)))
              (:linear :quadratic))))
  (let* ((backend (make-instance 'recording-backend :capabilities capabilities))
         (problem (apply #'make-problem problem-keys))
         (refusal (refusal-of (lambda () (solve problem :backend backend)))))
    (destructuring-bind (&optional condition restarts) refusal
      (ok (typep condition 'optimize-unsupported))
      ;; convex: the plain condition
      (ok (not (typep condition 'optimize-non-convex)))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) missing))
      ;; USE-BACKEND as before
      (ok (first restarts)))
    ;; before the backend runs
    (ok (null (recording-backend-calls backend)))))

(deftest-parametrize a-backend-is-not-refused-what-asks-nothing-quadratic
    ((problem-keys)
     :rows '(;; a squared level without a soft row
             ((:variables (x) :violation :squared))
             ((:variables (x) :constraints ((:constraint c (<= x 1))) :violation :squared))
             ((:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :violation ((:strong :squared))))
             ;; quadratic terms that cancel
             ((:variables (x) :objective (:minimize (+ x (- (square x) (* x x))))))))
  (let* ((backend (make-instance 'staging-backend))
         (solution (solve (apply #'make-problem problem-keys) :backend backend)))
    (ok (member (solution-status solution) '(:optimal :unbounded)))
    (ok (every #'only-linear-p (staged-problems backend)))))

(deftest use-backend-for-a-quadratic-problem
  (let* ((weak (make-instance 'recording-backend))
         (strong (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (problem (bowl-problem))
         (solution (handler-bind ((optimize-unsupported
                                    (lambda (condition) (use-backend strong condition))))
                     (solve problem :backend weak :budget 3))))
    (ok (eq (solution-status solution) :budget))
    (ok (null (recording-backend-calls weak)))
    ;; the problem as it is, with the budget
    (ok (equal (recording-backend-calls strong) (list (list problem 3))))))

(deftest a-backend-with-quadratic-gets-the-problem
  (let* ((backend (make-instance 'staging-backend :capabilities (list :linear :quadratic)))
         (problem (bowl-problem))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 1) (y . 1))))
    (ok (eql (solution-objective solution) 5))
    (ok (equal (staged-problems backend) (list problem)))))

;;; optimize-non-convex

(deftest a-non-convex-problem-is-refused
  (let* ((backend (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (problem (saddle-problem))
         (refusal (refusal-of (lambda () (solve problem :backend backend)))))
    (destructuring-bind (&optional condition restarts) refusal
      (ok (typep condition 'optimize-non-convex))
      (ok (typep condition 'optimize-unsupported))
      (ok (typep condition 'optimize-error))
      (ok (typep condition 'error))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) '(:nonconvex)))
      ;; the objective's index and the direction, as problem-convex-p
      (ok (eql (optimize-non-convex-objective condition) 0))
      (let ((direction (optimize-non-convex-direction condition)))
        (ok (direction-in-declaration-order-p problem direction))
        (ok (minusp (curvature-along problem 0 direction)))
        (ok (equal direction (nth-value 2 (problem-convex-p problem)))))
      ;; it prints
      (ok (stringp (princ-to-string condition)))
      ;; USE-BACKEND and USE-VALUE
      (ok (equal restarts '(t t))))
    ;; before the backend runs
    (ok (null (recording-backend-calls backend)))))

(deftest-parametrize non-convex-with-whatever-else-is-missing
    ((capabilities problem-keys missing index)
     :rows '(((:linear)
              (:variables (x y) :objective (:minimize (* x y)))
              (:quadratic :nonconvex)
              0)
             ((:linear :quadratic)
              (:variables ((n :kind :integer) y) :objective (:maximize (square n)))
              (:integer :nonconvex)
              0)
             (()
              (:variables ((n :kind :integer) y) :objective (:maximize (square n)))
              (:linear :integer :quadratic :nonconvex)
              0)
             ;; :strengths and :lex are still never missing
             ((:linear :quadratic)
              (:variables (x y)
               :constraints ((:constraint c (= x 1) :strength :weak))
               :objective (:lex (:minimize (square x)) (:minimize (- (square y)))))
              (:nonconvex)
              1)
             ((:linear :quadratic :strengths :lex :exact)
              (:variables (x y)
               :objective (:lex (:minimize x) (:maximize y) (:maximize (* x y))))
              (:nonconvex)
              2)))
  (let* ((backend (make-instance 'recording-backend :capabilities capabilities))
         (problem (apply #'make-problem problem-keys))
         (refusal (refusal-of (lambda () (solve problem :backend backend)))))
    (destructuring-bind (&optional condition restarts) refusal
      (ok (typep condition 'optimize-non-convex))
      (ok (equal (optimize-unsupported-missing condition) missing))
      (ok (eql (optimize-non-convex-objective condition) index))
      (let ((direction (optimize-non-convex-direction condition))
            (sense (first (nth index (problem-objective-stages problem)))))
        (ok (direction-in-declaration-order-p problem direction))
        (ok (if (eq sense :minimize)
                (minusp (curvature-along problem index direction))
                (plusp (curvature-along problem index direction)))))
      (ok (equal restarts '(t t))))
    (ok (null (recording-backend-calls backend)))))

(deftest a-backend-with-nonconvex-gets-the-problem
  (let* ((backend (make-instance 'recording-backend
                                 :capabilities (list :linear :quadratic :nonconvex)))
         (problem (saddle-problem))
         (solution (solve problem :backend backend :budget 2)))
    (ok (eq (solution-status solution) :budget))
    (ok (equal (recording-backend-calls backend) (list (list problem 2))))))

(deftest use-backend-for-a-non-convex-problem
  (let* ((convex-only (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (heuristic (make-instance 'recording-backend
                                   :capabilities (list :linear :quadratic :nonconvex)))
         (problem (saddle-problem))
         (solution (handler-bind ((optimize-non-convex
                                    (lambda (condition) (use-backend heuristic condition))))
                     (solve problem :backend convex-only))))
    (ok (eq (solution-status solution) :budget))
    (ok (null (recording-backend-calls convex-only)))
    (ok (equal (recording-backend-calls heuristic) (list (list problem nil)))))
  ;; checked again: a backend that lacks it too is refused in its turn
  (let* ((first-weak (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (second-weak (make-instance 'recording-backend :capabilities (list :linear)))
         (heuristic (make-instance 'recording-backend
                                   :capabilities (list :linear :quadratic :nonconvex)))
         (refused '())
         (solution (handler-bind ((optimize-non-convex
                                    (lambda (condition)
                                      (push (list (optimize-unsupported-backend condition)
                                                  (optimize-unsupported-missing condition))
                                            refused)
                                      (use-backend (if (rest refused) heuristic second-weak)
                                                   condition))))
                     (solve (saddle-problem) :backend first-weak))))
    (ok (eq (solution-status solution) :budget))
    (ok (equal (reverse refused)
               (list (list first-weak '(:nonconvex))
                     (list second-weak '(:quadratic :nonconvex)))))
    (ok (= 1 (length (recording-backend-calls heuristic))))))

(deftest use-value-solves-another-problem
  ;; SOLVE goes on with the problem the restart is given, on the same backend
  (let* ((backend (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (problem (saddle-problem))
         (replacement (bowl-problem))
         (solution (handler-bind ((optimize-non-convex
                                    (lambda (condition) (use-value replacement condition))))
                     (solve problem :backend backend :budget 7))))
    (ok (eq (solution-status solution) :budget))
    (ok (equal (recording-backend-calls backend) (list (list replacement 7)))))
  ;; and the answer is the answer to that problem
  (let* ((backend (make-instance 'staging-backend :capabilities (list :linear :quadratic)))
         (replacement (bowl-problem))
         (solution (handler-bind ((optimize-non-convex
                                    (lambda (condition) (use-value replacement condition))))
                     (solve (saddle-problem) :backend backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) replacement))
    (ok (equal (solution-values solution) '((x . 1) (y . 1))))
    (ok (eql (solution-objective solution) 5))
    (ok (equal (staged-problems backend) (list replacement)))))

(deftest use-value-is-checked-again
  ;; another problem that is not convex is refused in its turn
  (let* ((backend (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (saddle (saddle-problem))
         (ridge (make-problem :variables '(x y)
                              :objective '(:lex (:minimize x) (:maximize (square y)))))
         (bowl (bowl-problem))
         (seen '())
         (solution (handler-bind ((optimize-non-convex
                                    (lambda (condition)
                                      (push (optimize-non-convex-objective condition) seen)
                                      (use-value (if (rest seen) bowl ridge) condition))))
                     (solve saddle :backend backend))))
    (ok (eq (solution-status solution) :budget))
    ;; the first objective of SADDLE, then the second of RIDGE
    (ok (equal (reverse seen) '(0 1)))
    (ok (equal (recording-backend-calls backend) (list (list bowl nil)))))
  ;; a problem the backend cannot take for another reason: the plain refusal
  (let* ((backend (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (integer (make-problem :variables '((n :kind :integer)) :objective '(:minimize n)))
         (refusal (refusal-of
                   (lambda ()
                     (handler-bind ((optimize-non-convex
                                      (lambda (condition) (use-value integer condition))))
                       (solve (saddle-problem) :backend backend))))))
    (destructuring-bind (&optional condition restarts) refusal
      (ok (typep condition 'optimize-unsupported))
      (ok (not (typep condition 'optimize-non-convex)))
      (ok (equal (optimize-unsupported-missing condition) '(:integer)))
      (ok (first restarts)))
    (ok (null (recording-backend-calls backend))))
  ;; a problem with strengths: by stages, as if it had been given
  (let* ((backend (make-instance 'staging-backend :capabilities (list :linear :quadratic)))
         (replacement (squared-level-problem))
         (solution (handler-bind ((optimize-non-convex
                                    (lambda (condition) (use-value replacement condition))))
                     (solve (saddle-problem) :backend backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) replacement))
    (ok (equal (solution-values solution) '((x . 3))))))

(deftest a-convex-refusal-does-not-offer-use-value
  ;; USE-VALUE belongs to OPTIMIZE-NON-CONVEX
  (let ((refusal (refusal-of
                  (lambda ()
                    (solve (bowl-problem) :backend (make-instance 'recording-backend))))))
    (ok (typep (first refusal) 'optimize-unsupported))
    (ok (equal (second refusal) '(t nil)))))

(deftest non-convex-through-the-default-backend
  (let* ((backend (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (refusal (let ((*optimize-backend* backend))
                    (refusal-of (lambda () (solve (saddle-problem)))))))
    (ok (typep (first refusal) 'optimize-non-convex))
    (ok (eq (optimize-unsupported-backend (first refusal)) backend))))

;;; infeasible-core looks at the required part: no objective, no soft rows

(deftest the-core-of-a-quadratic-problem-needs-nothing-quadratic
  (dolist (problem (list
                    ;; not convex
                    (make-problem :variables '(x y)
                                  :constraints '((:constraint lo (>= x 5))
                                                 (:constraint hi (<= x 3))
                                                 (:constraint other (<= y 1)))
                                  :objective '(:minimize (* x y)))
                    ;; convex, and a squared level
                    (make-problem :variables '(x y)
                                  :constraints '((:constraint lo (>= x 5))
                                                 (:constraint hi (<= x 3))
                                                 (:constraint other (<= y 1))
                                                 (:constraint s (= y 0) :strength :weak))
                                  :objective '(:minimize (square x))
                                  :violation :squared)))
    (let ((backend (make-instance 'staging-backend)))
      (ok (equal (values-of (lambda () (infeasible-core problem :backend backend)))
                 '((lo hi) t)))
      (ok (every #'only-linear-p (staged-problems backend))))))
