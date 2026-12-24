(in-package #:optimize-protocol)

;;; Stubs of the 0.2.0 contract (slice OP1): what the tests need to load.
;;; Nothing here is an implementation. The solver replaces every definition
;;; in this file, and the file itself, with the real ones.

(defun not-implemented (name)
  (error "~S is not implemented in the contract: optimize-protocol 0.2.0 (OP1)" name))

;;; the problem and its normal forms

(defun problem-levels (problem)
  (declare (ignore problem))
  (not-implemented 'problem-levels))

(defun problem-soft-rows (problem)
  (declare (ignore problem))
  (not-implemented 'problem-soft-rows))

(defun problem-objective-stages (problem)
  (declare (ignore problem))
  (not-implemented 'problem-objective-stages))

(defun problem-satisfied-p (problem values)
  (declare (ignore problem values))
  (not-implemented 'problem-satisfied-p))

(defun problem-violations (problem values)
  (declare (ignore problem values))
  (not-implemented 'problem-violations))

(defun problem-violation-totals (problem values)
  (declare (ignore problem values))
  (not-implemented 'problem-violation-totals))

;;; solutions

(defun solution-violations (solution)
  (declare (ignore solution))
  (not-implemented 'solution-violations))

;;; conditions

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

;;; sessions, for backends

(defclass session ()
  ()
  (:documentation "A problem that changes, and the last answer to it. A
backend with :SESSIONS subclasses it."))

(defgeneric backend-session (backend problem)
  (:documentation "A fresh session of BACKEND for PROBLEM.")
  (:method (backend problem)
    (declare (ignore backend problem))
    (not-implemented 'backend-session)))

(defgeneric session-change (session change)
  (:documentation "Tell SESSION of CHANGE, data, after the protocol accepted it."))

(defgeneric session-solve (session &key budget)
  (:documentation "Two values: the status and, when :OPTIMAL, an alist with a
value for every variable of SESSION."))

;;; sessions

(defun make-session (problem &key backend)
  (declare (ignore problem backend))
  (not-implemented 'make-session))

(defun session-backend (session)
  (declare (ignore session))
  (not-implemented 'session-backend))

(defun session-problem (session)
  (declare (ignore session))
  (not-implemented 'session-problem))

(defun add-constraint (session constraint)
  (declare (ignore session constraint))
  (not-implemented 'add-constraint))

(defun remove-constraint (session id)
  (declare (ignore session id))
  (not-implemented 'remove-constraint))

(defun add-variable (session variable)
  (declare (ignore session variable))
  (not-implemented 'add-variable))

(defun remove-variable (session name)
  (declare (ignore session name))
  (not-implemented 'remove-variable))

(defun add-edit-variable (session name &optional (strength :strong))
  (declare (ignore session name strength))
  (not-implemented 'add-edit-variable))

(defun remove-edit-variable (session name)
  (declare (ignore session name))
  (not-implemented 'remove-edit-variable))

(defun session-edit-variables (session)
  (declare (ignore session))
  (not-implemented 'session-edit-variables))

(defun suggest-value (session name number)
  (declare (ignore session name number))
  (not-implemented 'suggest-value))

(defun update (session &key budget)
  (declare (ignore session budget))
  (not-implemented 'update))

(defun session-status (session)
  (declare (ignore session))
  (not-implemented 'session-status))

(defun session-values (session)
  (declare (ignore session))
  (not-implemented 'session-values))

(defun session-value (session name)
  (declare (ignore session name))
  (not-implemented 'session-value))

(defun session-infeasible-core (session &key (minimal t))
  (declare (ignore session minimal))
  (not-implemented 'session-infeasible-core))
