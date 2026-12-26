(in-package #:optimize-protocol)

(define-condition optimize-error (error)
  ()
  (:documentation "Root of the errors optimize-protocol signals."))

(define-condition optimize-syntax-error (optimize-error)
  ((form :initarg :form :initform nil :reader optimize-syntax-error-form
         :documentation "The offending form.")
   (reason :initarg :reason :initform "malformed"
           :reader optimize-syntax-error-reason
           :documentation "A string saying what is wrong with the form."))
  (:report (lambda (condition stream)
             (format stream "Not valid in an optimize-protocol problem: ~S (~A)"
                     (optimize-syntax-error-form condition)
                     (optimize-syntax-error-reason condition))))
  (:documentation "A variable, expression, constraint, strength, objective,
levels or problem form outside the grammar, in MAKE-PROBLEM, READ-PROBLEM or
a change to a session."))

(define-condition optimize-no-backend (optimize-error)
  ()
  (:report (lambda (condition stream)
             (declare (ignore condition))
             (format stream "No optimize backend: pass :backend, bind ~S or load a backend system"
                     '*optimize-backend*)))
  (:documentation "SOLVE or INFEASIBLE-CORE found no backend. Restart
USE-BACKEND."))

(define-condition optimize-unsupported (optimize-error)
  ((backend :initarg :backend :reader optimize-unsupported-backend
            :documentation "The backend that cannot take the problem.")
   (missing :initarg :missing :reader optimize-unsupported-missing
            :documentation "The capabilities the problem requires and the backend lacks."))
  (:report (lambda (condition stream)
             (format stream "The backend ~S lacks ~{~S~^, ~} for this problem"
                     (optimize-unsupported-backend condition)
                     (optimize-unsupported-missing condition))))
  (:documentation "The problem requires capabilities the backend does not
declare. Restart USE-BACKEND."))

(define-condition optimize-non-convex (optimize-unsupported)
  ((objective :initarg :objective :reader optimize-non-convex-objective
              :documentation "The 0-based index of the first objective that is not convex.")
   (direction :initarg :direction :reader optimize-non-convex-direction
              :documentation "((name . d) ...), declaration order, no zeros: a direction along
which the quadratic part of that objective has the wrong sign."))
  (:report (lambda (condition stream)
             (format stream "The objective ~D of this problem is not convex (its quadratic ~
                             part has the wrong sign along ~S), and the backend ~S lacks ~
                             ~{~S~^, ~}"
                     (optimize-non-convex-objective condition)
                     (optimize-non-convex-direction condition)
                     (optimize-unsupported-backend condition)
                     (optimize-unsupported-missing condition))))
  (:documentation "The problem has an objective that is not convex and the
backend does not declare :NONCONVEX: an OPTIMIZE-UNSUPPORTED whose missing
list has :NONCONVEX, with the index of the objective and a direction that
proves it, as PROBLEM-CONVEX-P returns them. Restart USE-BACKEND; in SOLVE
also USE-VALUE, with another problem."))

(define-condition optimize-budget-exceeded (condition)
  ((budget :initarg :budget :reader optimize-budget-exceeded-budget
           :documentation "The budget, in steps, that ran out."))
  (:report (lambda (condition stream)
             (format stream "The solve budget of ~D step~:P ran out"
                     (optimize-budget-exceeded-budget condition))))
  (:documentation "Not an error: signalled with SIGNAL when a solve is about
to pass its budget. Restart STORE-VALUE allows further steps; unhandled, the
answer is a :BUDGET solution."))

(define-condition optimize-session-error (optimize-error)
  ((session :initarg :session :reader optimize-session-error-session
            :documentation "The session that was misused.")
   (reason :initarg :reason :reader optimize-session-error-reason
           :documentation "A keyword: :UNKNOWN-CONSTRAINT, :UNKNOWN-VARIABLE,
:VARIABLE-IN-USE, :NOT-AN-EDIT-VARIABLE or :ALREADY-AN-EDIT-VARIABLE.")
   (datum :initarg :datum :reader optimize-session-error-datum
          :documentation "The id or the name the reason is about."))
  (:report (lambda (condition stream)
             (format stream "~S: ~S"
                     (optimize-session-error-reason condition)
                     (optimize-session-error-datum condition))))
  (:documentation "Misuse of a session that is not a matter of syntax."))

(define-condition optimize-black-box-error (optimize-error)
  ((form :initarg :form :reader optimize-black-box-error-form
         :documentation "The function form of the objective: (:function f (name...)).")
   (value :initarg :value :reader optimize-black-box-error-value
          :documentation "What the function returned."))
  (:report (lambda (condition stream)
             (format stream "The objective ~S returned ~S, which is not a real number"
                     (optimize-black-box-error-form condition)
                     (optimize-black-box-error-value condition))))
  (:documentation "The function of a black-box objective returned something
that is not a real number (0.7.0)."))

(define-condition optimize-unlimited-run (optimize-error)
  ((run :initarg :run :reader optimize-unlimited-run-run
        :documentation "The run that was advanced."))
  (:report (lambda (condition stream)
             (format stream "Nothing can stop this advance of ~S: no budget, no timeout, no UNTIL and no ON-IMPROVE"
                     (optimize-unlimited-run-run condition))))
  (:documentation "ADVANCE (or SOLVE) was asked to search on an :ANYTIME
backend with nothing that could stop it. Restart STORE-VALUE: a budget, a
positive integer of steps, for this advance (0.7.0)."))

(define-condition optimize-refuted-bound (optimize-error)
  ((bound :initarg :bound :reader optimize-refuted-bound-bound
          :documentation "The bound, a rational.")
   (objective :initarg :objective :reader optimize-refuted-bound-objective
              :documentation "The objective of the exact point that is strictly better than the bound.")
   (run :initarg :run :initform nil :reader optimize-refuted-bound-run
        :documentation "The run whose bound it was; NIL when SOLUTION-WITH-BOUND signals."))
  (:report (lambda (condition stream)
             (format stream "The bound ~S is refuted: a point of the problem, checked exactly, has the objective ~S~@[ (in ~S)~]"
                     (optimize-refuted-bound-bound condition)
                     (optimize-refuted-bound-objective condition)
                     (optimize-refuted-bound-run condition))))
  (:documentation "A bound is a claim about the optimum: no point is better.
An exact point whose objective is strictly better, in the problem's sense,
refutes it. Signalled in a run (ADVANCE, SOLVE) for its incumbent, after the
incumbent was recorded and the run lost the bound (0.7.0), and by
SOLUTION-WITH-BOUND for the solution it is given (0.7.1). Restarts USE-VALUE
(another bound) and CONTINUE (no bound)."))

(define-condition optimize-no-values (optimize-error)
  ((solution :initarg :solution :reader optimize-no-values-solution
             :documentation "The answer that has no values."))
  (:report (lambda (condition stream)
             (let ((solution (optimize-no-values-solution condition)))
               (format stream "No values to bind: the answer to ~S is ~(~A~)"
                       (solution-problem solution) (solution-status solution)))))
  (:documentation "WITH-SOLUTION got an answer without values, one whose
status is :INFEASIBLE, :UNBOUNDED or :BUDGET. Restart USE-VALUE: another
problem, solved in place of the first (0.9.0)."))
