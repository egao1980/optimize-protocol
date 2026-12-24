(in-package #:optimize-protocol/sat)

;;; The bridge to sat-protocol (0.5.0): a 0-1 problem as a pseudo-Boolean
;;; MINIMIZE, and back. Stubs of the contract commit: the names are the
;;; contract, every function signals "not built yet", and the backend has
;;; no methods. The OP3 section of the brief says what each one does. Only
;;; the exports of optimize-protocol, sat-protocol and sat-backend-cdcl are
;;; to be used here.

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
  ((sat-backend :initarg :sat-backend :initform nil
                :reader sat-bridge-backend-sat-backend
                :documentation "The sat-protocol backend that searches.")
   (strategy :initarg :strategy :initform nil
             :reader sat-bridge-backend-strategy
             :documentation "The strategy of sat-protocol's MINIMIZE; NIL for
its default."))
  (:documentation "An optimize-protocol backend that answers 0-1 problems
with sat-protocol."))

(defclass pseudo-boolean ()
  ()
  (:documentation "The SAT side of a 0-1 problem, as data: what
PROBLEM-PSEUDO-BOOLEAN returns and the PSEUDO-BOOLEAN-... functions read."))

(defun not-built (name)
  (error "optimize-protocol/sat 0.5.0: ~A is not built yet" name))

(defun problem-pseudo-boolean (problem)
  "The SAT side of the 0-1 problem PROBLEM, as data: a PSEUDO-BOOLEAN."
  (declare (ignore problem))
  (not-built 'problem-pseudo-boolean))

(defun pseudo-boolean-formula (pseudo-boolean)
  (declare (ignore pseudo-boolean))
  (not-built 'pseudo-boolean-formula))

(defun pseudo-boolean-named (pseudo-boolean)
  (declare (ignore pseudo-boolean))
  (not-built 'pseudo-boolean-named))

(defun pseudo-boolean-objective (pseudo-boolean)
  (declare (ignore pseudo-boolean))
  (not-built 'pseudo-boolean-objective))

(defun pseudo-boolean-values (pseudo-boolean model)
  (declare (ignore pseudo-boolean model))
  (not-built 'pseudo-boolean-values))

(defun pseudo-boolean-cost (pseudo-boolean cost)
  (declare (ignore pseudo-boolean cost))
  (not-built 'pseudo-boolean-cost))

(defun pseudo-boolean-problem (formula objective)
  "The 0-1 problem of the sat-protocol FORMULA and OBJECTIVE."
  (declare (ignore formula objective))
  (not-built 'pseudo-boolean-problem))
