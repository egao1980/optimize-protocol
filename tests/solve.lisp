(in-package #:optimize-protocol/tests)

;;; solve and infeasible-core: choosing and checking the backend, the
;;; USE-BACKEND restart, the budget signal, and the default core method.

(defclass recording-backend ()
  ((capabilities :initarg :capabilities :initform (list :linear)
                 :reader recording-backend-capabilities)
   (calls :initform '() :accessor recording-backend-calls))
  (:documentation "Solves nothing: records (problem budget) per call and
answers with a :BUDGET solution."))

(defmethod backend-capabilities ((backend recording-backend))
  (recording-backend-capabilities backend))

(defmethod backend-solve ((backend recording-backend) problem &key budget)
  (push (list problem budget) (recording-backend-calls backend))
  (make-solution problem :budget))

(defun linear-problem ()
  (make-problem :variables '(x) :constraints '((<= x 1)) :objective '(:maximize x)))

(defun integer-problem ()
  (make-problem :variables '((n :kind :integer)) :constraints '((<= n 1))
                :objective '(:maximize n)))

;;; the backend

(deftest default-backend-is-the-special
  (let ((backend (make-instance 'recording-backend)))
    (let ((*optimize-backend* backend))
      (ok (eq (default-backend) backend)))
    (let ((*optimize-backend* nil))
      (ok (null (default-backend))))))

(deftest solve-returns-what-the-backend-returns
  (let* ((backend (make-instance 'recording-backend))
         (problem (linear-problem))
         (solution (let ((*optimize-backend* nil))
                     (solve problem :backend backend :budget 7))))
    (ok (eq (solution-status solution) :budget))
    (ok (eq (solution-problem solution) problem))
    ;; the backend ran once, with the problem and the budget
    (ok (= (length (recording-backend-calls backend)) 1))
    (ok (eq (first (first (recording-backend-calls backend))) problem))
    (ok (eql (second (first (recording-backend-calls backend))) 7))))

(deftest solve-uses-the-default-backend
  (let* ((default (make-instance 'recording-backend))
         (other (make-instance 'recording-backend))
         (problem (linear-problem)))
    (let ((*optimize-backend* default))
      (solve problem)
      (ok (= (length (recording-backend-calls default)) 1))
      ;; no budget is NIL
      (ok (null (second (first (recording-backend-calls default)))))
      ;; :backend wins over the default
      (solve problem :backend other)
      (ok (= (length (recording-backend-calls default)) 1))
      (ok (= (length (recording-backend-calls other)) 1)))))

;;; no backend

(deftest solve-without-a-backend
  (let ((*optimize-backend* nil))
    (ok (signals (solve (linear-problem)) 'optimize-no-backend))
    (ok (signals (solve (linear-problem)) 'optimize-error))
    (ok (signals (solve (linear-problem) :backend nil) 'optimize-no-backend))))

(deftest no-backend-offers-use-backend
  (let* ((backend (make-instance 'recording-backend))
         (problem (linear-problem))
         (restart-seen nil)
         (solution (let ((*optimize-backend* nil))
                     (handler-bind ((optimize-no-backend
                                      (lambda (condition)
                                        (setf restart-seen
                                              (and (find-restart 'use-backend condition) t))
                                        (use-backend backend condition))))
                       (solve problem :budget 3)))))
    (ok restart-seen)
    (ok (eq (solution-status solution) :budget))
    (ok (equal (recording-backend-calls backend) (list (list problem 3))))))

;;; a backend that lacks a capability

(deftest solve-refuses-what-the-backend-cannot-take
  (let* ((backend (make-instance 'recording-backend))
         (condition (handler-case (progn (solve (integer-problem) :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (typep condition 'optimize-error))
    (ok (eq (optimize-unsupported-backend condition) backend))
    (ok (equal (optimize-unsupported-missing condition) '(:integer)))
    (ok (stringp (princ-to-string condition)))
    ;; before the backend runs
    (ok (null (recording-backend-calls backend)))))

(deftest a-capable-backend-is-not-refused
  (let ((backend (make-instance 'recording-backend
                                :capabilities (list :exact :integer :duals :linear))))
    (ok (eq (solution-status (solve (integer-problem) :backend backend)) :budget))
    (ok (= (length (recording-backend-calls backend)) 1))))

(deftest unsupported-reports-every-missing-capability
  ;; a backend with no :linear cannot even take a linear problem
  (let* ((backend (make-instance 'recording-backend :capabilities (list :exact)))
         (condition (handler-case (progn (solve (linear-problem) :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (equal (optimize-unsupported-missing condition) '(:linear))))
  (let* ((backend (make-instance 'recording-backend :capabilities '()))
         (condition (handler-case (progn (solve (integer-problem) :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (null (set-exclusive-or (optimize-unsupported-missing condition)
                                '(:linear :integer))))))

(deftest unsupported-offers-use-backend
  (let* ((weak (make-instance 'recording-backend))
         (strong (make-instance 'recording-backend :capabilities (list :linear :integer)))
         (problem (integer-problem))
         (restart-seen nil)
         (solution (handler-bind ((optimize-unsupported
                                    (lambda (condition)
                                      (setf restart-seen
                                            (and (find-restart 'use-backend condition) t))
                                      (use-backend strong condition))))
                     (solve problem :backend weak :budget 5))))
    (ok restart-seen)
    (ok (eq (solution-status solution) :budget))
    (ok (null (recording-backend-calls weak)))
    (ok (equal (recording-backend-calls strong) (list (list problem 5))))))

(deftest use-backend-is-checked-again
  ;; the restart is given another weak backend first: the check runs again
  ;; on it, and only the third backend solves
  (let* ((first-weak (make-instance 'recording-backend))
         (second-weak (make-instance 'recording-backend))
         (strong (make-instance 'recording-backend :capabilities (list :linear :integer)))
         (refused '())
         (solution (handler-bind ((optimize-unsupported
                                    (lambda (condition)
                                      (push (optimize-unsupported-backend condition) refused)
                                      (use-backend (if (rest refused) strong second-weak)
                                                   condition))))
                     (solve (integer-problem) :backend first-weak))))
    (ok (eq (solution-status solution) :budget))
    (ok (equal (reverse refused) (list first-weak second-weak)))
    (ok (null (recording-backend-calls first-weak)))
    (ok (null (recording-backend-calls second-weak)))
    (ok (= (length (recording-backend-calls strong)) 1))))

(deftest no-backend-then-unsupported
  ;; the backend the restart gives is checked like any other
  (let* ((weak (make-instance 'recording-backend))
         (seen '())
         (outcome (let ((*optimize-backend* nil))
                    (handler-case
                        (handler-bind ((optimize-no-backend
                                         (lambda (condition)
                                           (push :no-backend seen)
                                           (use-backend weak condition))))
                          (solve (integer-problem)))
                      (optimize-unsupported (condition)
                        (push :unsupported seen)
                        (optimize-unsupported-backend condition))))))
    (ok (eq outcome weak))
    (ok (equal (reverse seen) '(:no-backend :unsupported)))
    (ok (null (recording-backend-calls weak)))))

(deftest use-backend-without-the-restart
  ;; as CL:USE-VALUE: NIL when no such restart is active
  (ok (null (use-backend (make-instance 'recording-backend)))))

;;; the budget signal

(deftest budget-exceeded-unhandled-is-nil
  (ok (null (signal-budget-exceeded 10)))
  (ok (null (signal-budget-exceeded 0))))

(deftest budget-exceeded-is-a-condition-not-an-error
  (let* ((seen nil)
         (result (handler-bind ((optimize-budget-exceeded
                                  (lambda (condition) (setf seen condition))))
                   (signal-budget-exceeded 10))))
    ;; the handler declined: the answer is still NIL
    (ok (null result))
    (ok (typep seen 'optimize-budget-exceeded))
    (ok (not (typep seen 'error)))
    (ok (not (typep seen 'optimize-error)))
    (ok (eql (optimize-budget-exceeded-budget seen) 10))
    (ok (stringp (princ-to-string seen))))
  ;; an ERROR handler does not see it
  (ok (null (handler-case (signal-budget-exceeded 10)
              (error () :caught)))))

(deftest store-value-allows-further-steps
  (let* ((restart-seen nil)
         (result (handler-bind ((optimize-budget-exceeded
                                  (lambda (condition)
                                    (setf restart-seen
                                          (and (find-restart 'store-value condition) t))
                                    (store-value 25 condition))))
                   (signal-budget-exceeded 10))))
    (ok restart-seen)
    (ok (eql result 25))))

;;; infeasible-core: the backend checks, and the default method

(defclass plain-backend ()
  ((solves :initform 0 :accessor plain-backend-solves))
  (:documentation "The statuses and optimal values of the reference backend,
with no duals and no certificates."))

(defmethod backend-capabilities ((backend plain-backend))
  (list :linear :exact))

(defmethod backend-solve ((backend plain-backend) problem &key budget)
  (declare (ignore budget))
  (incf (plain-backend-solves backend))
  (let ((solution (solve problem :backend (make-instance 'reference-backend))))
    (if (eq (solution-status solution) :optimal)
        (make-solution problem :optimal :values (solution-values solution))
        (make-solution problem (solution-status solution)))))

(defun infeasible-p (problem)
  (eq (solution-status (solve problem :backend (make-instance 'reference-backend)))
      :infeasible))

(defun irreducible-core-p (problem ids)
  "IDS cannot hold together, and without any one of them the rest can."
  (and (consp ids)
       (infeasible-p (restrict-problem problem ids))
       (every (lambda (id)
                (not (infeasible-p (restrict-problem problem (remove id ids :test #'equal)))))
              ids)))

(defun several-cores-problem ()
  "low: x >= 5 against high: x <= 3 or against higher: x <= 2; y is free of
it all."
  (make-problem :variables '(x (y :lower 0))
                :constraints '((:constraint easy (<= y 9))
                               (:constraint low (>= x 5))
                               (:constraint high (<= x 3))
                               (:constraint higher (<= x 2)))
                :objective '(:minimize y)))

(deftest infeasible-core-checks-the-backend-as-solve-does
  (let ((*optimize-backend* nil))
    (ok (signals (infeasible-core (conflict-problem)) 'optimize-no-backend)))
  (let ((backend (make-instance 'recording-backend)))
    (ok (signals (infeasible-core (integer-problem) :backend backend) 'optimize-unsupported))
    (ok (null (recording-backend-calls backend))))
  ;; USE-BACKEND gives the backend that finds the core
  (ok (equal (let ((*optimize-backend* nil))
               (handler-bind ((optimize-no-backend
                                (lambda (condition)
                                  (use-backend (make-instance 'reference-backend) condition))))
                 (values-of (lambda () (infeasible-core (conflict-problem))))))
             '((lo hi) t)))
  ;; the default backend
  (ok (equal (let ((*optimize-backend* (make-instance 'reference-backend)))
               (values-of (lambda () (infeasible-core (conflict-problem)))))
             '((lo hi) t))))

(deftest default-core-from-farkas-multipliers
  (let ((backend (make-instance 'reference-backend)))
    (ok (equal (values-of (lambda () (infeasible-core (conflict-problem) :backend backend)))
               '((lo hi) t)))
    (multiple-value-bind (ids infeasible-p)
        (infeasible-core (several-cores-problem) :backend backend)
      (ok (eq infeasible-p t))
      (ok (irreducible-core-p (several-cores-problem) ids))
      (ok (member ids '((low high) (low higher)) :test #'equal)))))

(deftest default-core-without-a-certificate
  ;; no multipliers to start from: all rows, dropped one by one
  (let ((backend (make-instance 'plain-backend)))
    (ok (equal (values-of (lambda () (infeasible-core (conflict-problem) :backend backend)))
               '((lo hi) t)))
    (ok (plusp (plain-backend-solves backend)))
    (multiple-value-bind (ids infeasible-p)
        (infeasible-core (several-cores-problem) :backend backend)
      (ok (eq infeasible-p t))
      (ok (irreducible-core-p (several-cores-problem) ids))
      (ok (member ids '((low high) (low higher)) :test #'equal)))
    ;; bounds are rows of the core
    (ok (equal (values-of (lambda ()
                            (infeasible-core
                             (make-problem :variables '((x :lower 4 :upper 1) (y :upper 3))
                                           :constraints '((<= (+ x y) 50)))
                             :backend backend)))
               '(((:lower x) (:upper x)) t)))))

(deftest default-core-not-minimal
  ;; any infeasible subset of the rows, in row order
  (dolist (backend (list (make-instance 'reference-backend) (make-instance 'plain-backend)))
    (let ((problem (several-cores-problem)))
      (multiple-value-bind (ids infeasible-p)
          (infeasible-core problem :backend backend :minimal nil)
        (ok (eq infeasible-p t))
        (ok (infeasible-p (restrict-problem problem ids)))
        (ok (equal ids (remove-if-not (lambda (id) (member id ids :test #'equal))
                                      (mapcar #'first (problem-rows problem)))))))))

(deftest default-core-of-a-feasible-problem
  (dolist (backend (list (make-instance 'reference-backend) (make-instance 'plain-backend)))
    ;; :OPTIMAL
    (ok (equal (values-of (lambda () (infeasible-core (production-problem) :backend backend)))
               '(nil nil)))
    ;; :UNBOUNDED
    (ok (equal (values-of (lambda () (infeasible-core (open-problem) :backend backend)))
               '(nil nil)))
    (ok (equal (values-of (lambda ()
                            (infeasible-core (open-problem) :backend backend :minimal nil)))
               '(nil nil)))))

(defclass own-core-backend (recording-backend)
  ((minimal-arguments :initform '() :accessor own-core-backend-minimal-arguments))
  (:default-initargs :capabilities (list :linear :core))
  (:documentation "A backend with its own core method: it records MINIMAL
and answers (lo) and T."))

(defmethod backend-infeasible-core ((backend own-core-backend) problem &key minimal)
  (declare (ignore problem))
  (push minimal (own-core-backend-minimal-arguments backend))
  (values (list 'lo) t))

(deftest a-backend-s-own-core-method-is-used
  (let ((backend (make-instance 'own-core-backend)))
    (ok (equal (values-of (lambda () (infeasible-core (conflict-problem) :backend backend)))
               '((lo) t)))
    (infeasible-core (conflict-problem) :backend backend :minimal nil)
    ;; :minimal defaults to T and is passed on
    (ok (equal (reverse (own-core-backend-minimal-arguments backend)) '(t nil)))
    ;; its solve method was not asked
    (ok (null (recording-backend-calls backend)))))

;;; infeasible-core under a budget (optimize-protocol#30)

(defclass budgeted-backend (plain-backend)
  ((budgets :initform '() :accessor budgeted-backend-budgets)
   (undecided :initarg :undecided :initform (constantly nil)
              :reader budgeted-backend-undecided))
  (:documentation "A plain backend that records the budget of every solve and,
given a budget, answers :BUDGET for the problems UNDECIDED is true of."))

(defmethod backend-solve ((backend budgeted-backend) problem &key budget)
  (push budget (budgeted-backend-budgets backend))
  (if (and budget (funcall (budgeted-backend-undecided backend) problem))
      (make-solution problem :budget)
      (call-next-method)))

(defun has-row-p (problem id)
  (and (member id (problem-rows problem) :key #'first :test #'equal) t))

(deftest a-core-hands-its-budget-to-every-solve
  (let ((backend (make-instance 'budgeted-backend)))
    (ok (equal (values-of (lambda ()
                            (infeasible-core (conflict-problem) :backend backend :budget 7)))
               '((lo hi) t)))
    (ok (< 1 (length (budgeted-backend-budgets backend))))
    (ok (every (lambda (budget) (eql budget 7)) (budgeted-backend-budgets backend))))
  ;; without :budget no solve gets one
  (let ((backend (make-instance 'budgeted-backend :undecided (constantly t))))
    (ok (equal (values-of (lambda () (infeasible-core (conflict-problem) :backend backend)))
               '((lo hi) t)))
    (ok (every #'null (budgeted-backend-budgets backend)))))

(deftest a-core-not-proven-within-the-budget
  ;; the first solve runs out: nothing is proven, NIL and NIL, after one solve
  (let ((backend (make-instance 'budgeted-backend :undecided (constantly t))))
    (ok (equal (values-of (lambda ()
                            (infeasible-core (conflict-problem) :backend backend :budget 0)))
               '(nil nil)))
    (ok (equal (budgeted-backend-budgets backend) '(0)))
    (ok (equal (values-of (lambda ()
                            (infeasible-core (conflict-problem) :backend backend
                                                                :budget 0 :minimal nil)))
               '(nil nil)))))

(deftest a-row-is-dropped-only-when-the-rest-is-proven-infeasible
  ;; without EASY the backend cannot say within the budget: EASY stays in the
  ;; core, which is infeasible all the same
  (let* ((problem (several-cores-problem))
         (backend (make-instance 'budgeted-backend
                                 :undecided (lambda (rest) (not (has-row-p rest 'easy))))))
    (multiple-value-bind (ids infeasible-p)
        (infeasible-core problem :backend backend :budget 5)
      (ok (eq infeasible-p t))
      (ok (member 'easy ids))
      (ok (infeasible-p (restrict-problem problem ids)))
      (ok (member (remove 'easy ids) '((low high) (low higher)) :test #'equal)))
    ;; with no budget the same backend proves EASY needless
    (ok (not (member 'easy (infeasible-core problem :backend backend))))))

(deftest a-backend-s-own-core-method-without-the-budget-key
  ;; a method written for 0.7 names :MINIMAL only; a call with :BUDGET reaches it
  (let ((backend (make-instance 'own-core-backend)))
    (ok (equal (values-of (lambda ()
                            (infeasible-core (conflict-problem) :backend backend :budget 5)))
               '((lo) t)))
    (ok (equal (own-core-backend-minimal-arguments backend) '(t)))))
