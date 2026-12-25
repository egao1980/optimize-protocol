(in-package #:optimize-protocol)

;;; Backends and solving. The protocol holds no solver: SOLVE and
;;; INFEASIBLE-CORE choose a backend, check it and hand over.

(defvar *optimize-backend* nil
  "The default backend: NIL until a backend system is loaded or the caller
binds it.")

(defun default-backend ()
  "The backend SOLVE uses when none is given: the value of
*OPTIMIZE-BACKEND*."
  *optimize-backend*)

(defgeneric backend-solve (backend problem &key budget)
  (:documentation "Solve PROBLEM with BACKEND and answer with MAKE-SOLUTION.
BUDGET is NIL or a number of steps; before a step that would pass it the
backend calls SIGNAL-BUDGET-EXCEEDED, and answers with a :BUDGET solution
when that returns NIL."))

(defgeneric backend-capabilities (backend)
  (:documentation "What BACKEND can do: a subset of (:linear :integer :exact
:duals :certificate :core :strengths :lex :sessions :quadratic :nonconvex).
:QUADRATIC: convex quadratic objectives, and with :STRENGTHS of its own the
kind of every level; :NONCONVEX: objectives that are not convex."))

(defgeneric backend-infeasible-core (backend problem &key minimal)
  (:documentation "Two values: the ids of rows of PROBLEM that cannot hold
together, in row order, and T; or NIL and NIL when PROBLEM is feasible. With
MINIMAL the core is irreducible. The default method solves with BACKEND,
starts from the rows with a non-zero Farkas multiplier (all rows when the
backend gives no certificate) and, for MINIMAL, drops rows one by one while
the rest stays infeasible."))

;;; Choosing and checking the backend

(defun read-backend ()
  "The argument list of the restart USE-BACKEND, asked of the user."
  (format *query-io* "~&A form that evaluates to a backend: ")
  (force-output *query-io*)
  (list (eval (read *query-io*))))

(defun read-replacement ()
  "The argument list of the restart USE-VALUE of SOLVE, asked of the user."
  (format *query-io* "~&A form that evaluates to a problem: ")
  (force-output *query-io*)
  (list (eval (read *query-io*))))

(defun missing-capabilities (problem backend &key strict also)
  "The requirements of PROBLEM that BACKEND does not declare, in the order
of the requirements. Unless STRICT, :STRENGTHS and :LEX are never missing:
SOLVE serves them by stages on any backend. ALSO is a list of capabilities
the caller needs beyond what PROBLEM requires (:EXACT for the operations on
a region); those BACKEND lacks come after the requirements."
  (let ((capabilities (backend-capabilities backend)))
    (remove-if (lambda (requirement)
                 (or (member requirement capabilities)
                     (and (not strict)
                          (member requirement '(:strengths :lex)))))
               (append (%problem-requirements problem) also))))

(defun sessions-backend-p (backend)
  "True when BACKEND declares :SESSIONS: its sessions are its own."
  (and (member :sessions (backend-capabilities backend)) t))

(defun refusal (problem backend missing)
  "The condition for BACKEND, which lacks MISSING for PROBLEM:
OPTIMIZE-NON-CONVEX, with what PROBLEM-CONVEX-P found, when :NONCONVEX is
among MISSING, else OPTIMIZE-UNSUPPORTED."
  (if (member :nonconvex missing)
      (destructuring-bind (index . direction) (%problem-convexity problem)
        (make-condition 'optimize-non-convex
                        :backend backend :missing missing
                        :objective index :direction (copy-alist direction)))
      (make-condition 'optimize-unsupported :backend backend :missing missing)))

(defun checked-backend (problem backend &key sessions replace also)
  "Two values: BACKEND, else the default backend, once it can take PROBLEM,
and the problem it can take. Signals OPTIMIZE-NO-BACKEND when there is no
backend, OPTIMIZE-UNSUPPORTED when it lacks a capability PROBLEM requires
and OPTIMIZE-NON-CONVEX when :NONCONVEX is among what it lacks, all with
the restart USE-BACKEND; the checks run again on the backend the restart
gives. With REPLACE, OPTIMIZE-NON-CONVEX also offers USE-VALUE, which takes
a problem: the checks run again on it, and it is the second value.
:STRENGTHS and :LEX are never missing, the stages serve them; except, with
SESSIONS, for a backend that declares :SESSIONS, whose own sessions get the
problem as it is. ALSO is a list of capabilities the backend must declare
beyond the requirements of PROBLEM."
  (let ((candidate (or backend (default-backend))))
    (loop
      (let ((missing (and candidate
                          (missing-capabilities
                           problem candidate
                           :strict (and sessions (sessions-backend-p candidate))
                           :also also))))
        (when (and candidate (null missing))
          (return (values candidate problem)))
        (let ((condition (if candidate
                             (refusal problem candidate missing)
                             (make-condition 'optimize-no-backend))))
          (if (and replace (typep condition 'optimize-non-convex))
              (restart-case (error condition)
                (use-backend (new-backend)
                  :report "Use another backend."
                  :interactive read-backend
                  (setf candidate new-backend))
                (use-value (new-problem)
                  :report "Solve another problem."
                  :interactive read-replacement
                  (check-type new-problem problem)
                  (setf problem new-problem)))
              (restart-case (error condition)
                (use-backend (new-backend)
                  :report "Use another backend."
                  :interactive read-backend
                  (setf candidate new-backend)))))))))

(defun use-backend (backend &optional condition)
  "Invoke the restart USE-BACKEND with BACKEND, as CL:USE-VALUE does with its
restart: returns NIL when no such restart is active."
  (let ((restart (find-restart 'use-backend condition)))
    (when restart
      (invoke-restart restart backend))))

(defun solve (problem &key backend budget
                        (timeout nil timeout-p) (seed nil seed-p) (hint nil hint-p)
                        (bound nil bound-p) (moves nil moves-p)
                        (on-improve nil on-improve-p) (until nil until-p))
  "Solve PROBLEM with BACKEND, else (default-backend). Signals
OPTIMIZE-NO-BACKEND when there is none and OPTIMIZE-UNSUPPORTED, before the
backend runs, when it lacks a capability the problem requires; both offer
the restart USE-BACKEND, and the checks run again on the backend it gives.
A backend without :QUADRATIC is refused a problem that requires it, never
given an approximation. A problem with an objective that is not convex, on
a backend without :NONCONVEX, is refused with OPTIMIZE-NON-CONVEX, an
OPTIMIZE-UNSUPPORTED that also offers USE-VALUE: SOLVE goes on with the
problem it is given in place of PROBLEM, the checks run again, and the
value is a solution of that problem.
:STRENGTHS and :LEX are never missing: a backend that declares what the
problem requires gets it as it is, and the value is what BACKEND-SOLVE
returns; one that lacks either gets the problem by stages (the required
rows, each level, each objective), and the value is a solution of PROBLEM
made from its answers. The stage of a squared level and of an objective
with quadratic terms requires :QUADRATIC. BUDGET is NIL or a non-negative
integer, passed to each stage.
0.7.0: SOLVE is MAKE-RUN with SEED, HINT, BOUND, MOVES, ON-IMPROVE and
UNTIL, one ADVANCE with BUDGET and TIMEOUT, and RUN-SOLUTION; see those.
With none of the seven keys of 0.7.0, on a backend without :ANYTIME, it is
exactly the above: the same calls to BACKEND-SOLVE, the same value.
Contract commit: giving any of the seven keys is not implemented."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (when (or timeout-p seed-p hint-p bound-p moves-p on-improve-p until-p)
    (not-implemented (list 'solve :timeout timeout :seed seed :hint hint :bound bound
                                  :moves moves :on-improve on-improve :until until)))
  (multiple-value-bind (backend problem)
      (checked-backend problem backend :replace t)
    (if (missing-capabilities problem backend :strict t)
        (solve-by-stages backend problem budget)
        (backend-solve backend problem :budget budget))))

(defun infeasible-core (problem &key backend (minimal t))
  "Two values: row ids of PROBLEM, in row order, whose restriction is
infeasible, and T; or NIL and NIL when the required rows and bounds of
PROBLEM can hold together. With MINIMAL (the default) the core is
irreducible. Soft rows and the objective play no part: the backend is
chosen and checked as in SOLVE on the required part of PROBLEM, and
BACKEND-INFEASIBLE-CORE is given that part."
  (check-type problem problem)
  (let ((required (required-part problem)))
    (backend-infeasible-core (checked-backend required backend) required
                             :minimal minimal)))

;;; The default core: a deletion filter over BACKEND-SOLVE

(defun core-candidates (problem solution)
  "The row ids to look for a core among, in row order: the rows with a
non-zero Farkas multiplier when SOLUTION, an :INFEASIBLE answer to PROBLEM,
has a certificate that CHECK-CERTIFICATE accepts; else all rows. An accepted
certificate proves that its rows alone cannot hold together."
  (let ((ids (problem-row-ids problem))
        (certificate (solution-certificate solution)))
    (if (and (consp certificate)
             (eq (first certificate) :infeasible)
             (check-certificate problem certificate))
        (let ((multipliers (getf (rest certificate) :multipliers)))
          (remove-if-not (lambda (id)
                           (let ((entry (assoc id multipliers :test #'equal)))
                             (and entry (not (zerop (cdr entry))))))
                         ids))
        ids)))

(defmethod backend-infeasible-core (backend problem &key minimal)
  (let ((solution (backend-solve backend problem)))
    (if (eq (solution-status solution) :infeasible)
        (let ((core (core-candidates problem solution)))
          (when minimal
            ;; Infeasibility is kept by adding rows, so one pass is enough: a
            ;; row that stays was needed by a superset of the final core.
            ;; Only an :INFEASIBLE answer drops a row.
            (dolist (id core)
              (let ((rest (remove id core :test #'equal)))
                (when (eq (solution-status
                           (backend-solve backend (restrict-problem problem rest)))
                          :infeasible)
                  (setf core rest)))))
          (values (copy-tree core) t))
        (values nil nil))))

;;; For backends

(defun read-steps ()
  "The argument list of the restart STORE-VALUE, asked of the user."
  (format *query-io* "~&Further steps to allow (a positive integer): ")
  (force-output *query-io*)
  (list (read *query-io*)))

(defun signal-budget-exceeded (budget)
  "Signal OPTIMIZE-BUDGET-EXCEEDED (with SIGNAL) for BUDGET inside a
STORE-VALUE restart. (store-value n), n a positive integer, allows n further
steps: the function returns n. With no handler it returns NIL."
  (restart-case (signal 'optimize-budget-exceeded :budget budget)
    (store-value (steps)
      :report "Allow further steps and go on."
      :interactive read-steps
      (check-type steps (integer 1))
      steps)))
