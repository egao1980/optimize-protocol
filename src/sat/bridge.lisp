(in-package #:optimize-protocol/sat)

;;; The bridge to sat-protocol (0.5.0): a 0-1 problem as a pseudo-Boolean
;;; MINIMIZE, and back. Here are the types and the test for a 0-1 problem;
;;; to-sat.lisp maps a problem to formulas, from-sat.lisp formulas to a
;;; problem, and backend.lisp asks sat-protocol. Only the exports of
;;; optimize-protocol, sat-protocol and sat-backend-cdcl are used.

(define-condition optimize-not-zero-one (optimize-unsupported)
  ((variable :initarg :variable :reader optimize-not-zero-one-variable)
   (reason :initarg :reason :reader optimize-not-zero-one-reason))
  (:report (lambda (condition stream)
             (format stream "Not a 0-1 problem: the variable ~S ~A"
                     (optimize-not-zero-one-variable condition)
                     (optimize-not-zero-one-reason condition))))
  (:documentation "The bridge takes 0-1 problems: every variable :BOOLEAN,
or :INTEGER with bounds inside [0, 1]. VARIABLE is the name of the first
variable that is neither and REASON, a string, says why. An
OPTIMIZE-UNSUPPORTED."))

(defclass sat-bridge-backend ()
  ((sat-backend :initarg :sat-backend
                :initform (make-instance 'sat-backend-cdcl:cdcl-backend)
                :reader sat-bridge-backend-sat-backend
                :documentation "The sat-protocol backend that searches.")
   (strategy :initarg :strategy :initform nil
             :reader sat-bridge-backend-strategy
             :documentation "The strategy of sat-protocol's MINIMIZE; NIL for
its default."))
  (:documentation "An optimize-protocol backend that answers 0-1 problems
with sat-protocol.

Limit: a weighted row together with a weighted objective (a knapsack) belongs
to branch and bound beyond about 30 variables. The bridge's time to the proof
grows about tenfold per five variables there: 30 take about 25 seconds, where
optimize-backend-simplex takes milliseconds. Load that system and pass
:BACKEND (MAKE-INSTANCE 'OPTIMIZE-BACKEND-SIMPLEX:SIMPLEX-BACKEND) to SOLVE.
With :BUDGET n, SOLVE on the bridge stops after n SAT decisions and answers
:FEASIBLE with the best point found, or :BUDGET when it has none."))

(defclass pseudo-boolean ()
  ((names :initarg :names :reader pseudo-boolean-names
          :documentation "The variables of the problem, in declaration order.")
   (formula :initarg :formula :reader pseudo-boolean-formula
            :documentation "True exactly when the 0/1 values satisfy the problem.")
   (named :initarg :named :reader pseudo-boolean-named
          :documentation "((row-id . formula) ...), every row in row order.")
   (objective :initarg :objective :reader pseudo-boolean-objective
              :documentation "What sat-protocol's MINIMIZE takes: NIL when there
is nothing to minimise, ((weight . literal) ...) or (:lex part...).")
   (cost-maps :initarg :cost-maps :reader pseudo-boolean-cost-maps
              :documentation "((factor . offset) ...), one per objective of the
problem: the objective is factor times the SAT cost plus offset."))
  (:documentation "The SAT side of a 0-1 problem, as data: what
PROBLEM-PSEUDO-BOOLEAN returns and the PSEUDO-BOOLEAN-... functions read."))

(defun first-not-zero-one (problem)
  "Two values: the name of the first variable of PROBLEM, in declaration
order, that is not a 0-1 variable, and a string saying why; NIL when every
variable is one."
  (dolist (variable (problem-variables problem))
    (let ((lower (variable-lower variable))
          (upper (variable-upper variable)))
      (ecase (variable-kind variable)
        (:boolean)
        (:real
         (return (values (variable-name variable) "is :REAL")))
        (:integer
         (unless (and lower upper (<= 0 lower 1) (<= 0 upper 1))
           (return (values (variable-name variable)
                           "is an :INTEGER without both bounds inside [0, 1]"))))))))
