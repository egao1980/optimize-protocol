(in-package #:optimize-protocol)

;;; Backends and solving. The protocol holds no solver: SOLVE checks the
;;; backend against the problem's requirements and delegates.
;;;
;;; Rules of this file: CHECKED-BACKEND is the one check of a backend
;;; (SOLVE, MAKE-RUN, MAKE-SESSION and the region operations call it);
;;; SOLVE-ONCE is the one solve; SIGNAL-BUDGET-EXCEEDED is the one budget
;;; signal, for BACKEND-SOLVE and RUN-ADVANCE alike. SOLVE with none of the
;;; keys of 0.7.0 on a backend without :ANYTIME makes no run: it is the code
;;; path of 0.6.0. The runs themselves are in run.lisp.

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
:duals :certificate :core :strengths :lex :sessions :quadratic :nonconvex
:ranges). :QUADRATIC: convex quadratic objectives, and with :STRENGTHS of its
own the kind of every level; :NONCONVEX: objectives that are not convex;
:RANGES: SOLVE-RANGE may know how an answer moves."))

(defgeneric backend-infeasible-core (backend problem &key minimal)
  (:documentation "Two values: the ids of rows of PROBLEM that cannot hold
together, in row order, and T; or NIL and NIL when PROBLEM is feasible. With
MINIMAL the core is irreducible. The default method solves with BACKEND,
starts from the rows with a non-zero Farkas multiplier (all rows when the
backend gives no certificate) and, for MINIMAL, drops rows one by one while
the rest stays infeasible.

INFEASIBLE-CORE also passes :BUDGET when it was given one (a number of
steps). The generic function does not name that key, so a method written
without it stays valid and is not limited by it; a method that names BUDGET
honours it. The default method names it and hands it to each solve as it is.
Only a solve that answers :INFEASIBLE proves anything: NIL and NIL also when
the first solve does not prove PROBLEM infeasible within the budget, and a
row stays in the core unless the rest is proven infeasible within it."))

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

(defun anytime-backend-p (backend)
  "True when BACKEND declares :ANYTIME: its runs are its own."
  (and (member :anytime (backend-capabilities backend)) t))

(defun strict-session-backend-p (backend)
  "True when a session on BACKEND gives it the problem as it is, soft rows
and a :lex objective included, so that it must declare :STRENGTHS and :LEX
itself: it declares :SESSIONS (its sessions are its own) or :ANYTIME (the
re-solving session solves through its runs, which the stages do not
serve)."
  (or (sessions-backend-p backend) (anytime-backend-p backend)))

(defun proofless-backend-p (backend)
  "True when BACKEND proves nothing, so that the default core, a deletion
filter over proofs of infeasibility, cannot be had of it: it declares
:HEURISTIC or :ANYTIME."
  (and (intersection '(:heuristic :anytime) (backend-capabilities backend)) t))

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

(defun checked-backend (problem backend &key sessions run replace also core)
  "Two values: BACKEND, else the default backend, once it can take PROBLEM,
and the problem it can take. Signals OPTIMIZE-NO-BACKEND when there is no
backend, OPTIMIZE-UNSUPPORTED when it lacks a capability PROBLEM requires
and OPTIMIZE-NON-CONVEX when :NONCONVEX is among what it lacks, all with
the restart USE-BACKEND; the checks run again on the backend the restart
gives. With REPLACE, OPTIMIZE-NON-CONVEX also offers USE-VALUE, which takes
a problem: the checks run again on it, and it is the second value.
:STRENGTHS and :LEX are never missing, the stages serve them; except, with
SESSIONS, for a backend that declares :SESSIONS, whose own sessions get the
problem as it is, and, with RUN or SESSIONS, for a backend that declares
:ANYTIME, whose own runs do. Which it is is decided for each backend that
is tried, the one USE-BACKEND gives included. ALSO is a list of
capabilities the backend must declare beyond the requirements of PROBLEM.
With CORE, a backend that proves nothing (PROOFLESS-BACKEND-P) lacks :CORE
unless it declares it. This is the one check of a backend: SOLVE, MAKE-RUN,
MAKE-SESSION, INFEASIBLE-CORE and the operations on a region all come
here."
  (let ((candidate (or backend (default-backend))))
    (loop
      (let ((missing (and candidate
                          (missing-capabilities
                           problem candidate
                           :strict (or (and sessions (strict-session-backend-p candidate))
                                       (and run (anytime-backend-p candidate)))
                           :also (if (and core (proofless-backend-p candidate))
                                     (append also (list :core))
                                     also)))))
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

(defun solve-once (backend problem budget)
  "One solve of PROBLEM by BACKEND, which CHECKED-BACKEND passed: what
BACKEND-SOLVE returns when BACKEND declares all PROBLEM requires, else the
answer of the stages. The whole of the SOLVE of 0.6.0 after its checks, and
the step of the one-shot run: there is no second copy."
  (if (missing-capabilities problem backend :strict t)
      (solve-by-stages backend problem budget)
      (backend-solve backend problem :budget budget)))

(defun solve (problem &key backend budget timeout seed hint bound moves on-improve until)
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
With none of the seven keys of 0.7.0, or all of them NIL, on a backend
without :ANYTIME, it is exactly the above: the same calls to BACKEND-SOLVE,
the same value. On a backend that declares :ANYTIME it is always a run, and
needs an end as any advance does (OPTIMIZE-UNLIMITED-RUN)."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (check-type timeout (or null (and (real 0) finite-real)))
  (let ((start (read-run-arguments problem seed hint bound moves on-improve until)))
    (multiple-value-bind (backend checked)
        (checked-backend problem backend :replace t :run t :also (and moves '(:moves)))
      (if (or (anytime-backend-p backend)
              timeout seed hint bound moves on-improve until)
          (values
           (advance (start-run checked backend
                               :seed seed
                               ;; USE-VALUE gave another problem: the hint
                               ;; is read again, against that one
                               :hint (if (eq checked problem)
                                         start
                                         (read-hint checked hint))
                               :bound bound :moves moves
                               :on-improve on-improve :until until)
                    :budget budget :timeout timeout))
          ;; The SOLVE of 0.6.0: no run is made.
          (solve-once backend checked budget)))))

(defun solve-for-values (variables &key constraints objective backend)
  "The solution of the problem of VARIABLES, CONSTRAINTS and OBJECTIVE, the
arguments of MAKE-PROBLEM, by BACKEND: :OPTIMAL or :FEASIBLE, so that every
variable has a value. Any other answer is an OPTIMIZE-NO-VALUES."
  (let ((problem (make-problem :variables variables :constraints constraints
                               :objective objective)))
    (loop
      (let ((solution (solve problem :backend backend)))
        (when (member (solution-status solution) '(:optimal :feasible))
          (return solution))
        (restart-case (error 'optimize-no-values :solution solution)
          (use-value (new-problem)
            :report "Solve another problem."
            :interactive read-replacement
            (check-type new-problem problem)
            (setf problem new-problem)))))))

(defmacro with-solution ((variables &optional objective-value solution)
                         (&rest options &key constraints objective backend)
                         &body body)
  "Solve a problem and evaluate BODY with its answer bound; the values are
those of BODY.

VARIABLES are the variables of the problem and are bound to their values in
the solution: name or (name &key lower upper kind). A name is not evaluated,
the bounds and the kind are. As in MAKE-PROBLEM a variable is free, negative
values included, unless it has a :LOWER bound. OBJECTIVE-VALUE and SOLUTION
name two variables more, for the objective and for the solution object
(status, duals, certificate); NIL or left out, they are not bound.

CONSTRAINTS and OBJECTIVE are evaluated and are the arguments of
MAKE-PROBLEM, BACKEND that of SOLVE. BODY may start with declarations.

  (with-solution (((x :lower 0) (y :lower 0)) total)
      (:constraints '((<= (+ x y) 4))
       :objective '(:maximize (+ (* 3 x) y)))
    (list x y total))                       ; => (4 0 12)

An answer without values (:INFEASIBLE, :UNBOUNDED, :BUDGET) is an
OPTIMIZE-NO-VALUES, and BODY does not run; the restart USE-VALUE takes
another problem to solve. A :FEASIBLE answer is bound like an :OPTIMAL one:
SOLUTION-STATUS tells them apart. The other keys of MAKE-PROBLEM and SOLVE
are for those functions."
  (declare (ignore constraints objective backend))
  (let* ((answer (gensym "SOLUTION"))
         (names (loop for form in variables
                      collect (if (consp form) (first form) form)))
         (bindings (append (loop for name in names
                                 collect `(,name (solution-value ,answer ',name)))
                           (and objective-value
                                `((,objective-value (solution-objective ,answer))))
                           (and solution
                                `((,solution ,answer))))))
    `(let ((,answer (solve-for-values
                     (list ,@(loop for form in variables
                                   collect (if (consp form)
                                               `(list ',(first form) ,@(rest form))
                                               `',form)))
                     ,@options)))
       (declare (ignorable ,answer))
       (let ,bindings
         (declare (ignorable ,@(mapcar #'first bindings)))
         ,@body))))

(defgeneric backend-solve-range (backend problem id &key budget)
  (:documentation "Two values: what BACKEND-SOLVE of PROBLEM returns, and the range of the
right-hand side of the row ID as SOLVE-RANGE describes it, or NIL. The
default method knows no range. A backend with a method of its own declares
:RANGES, and must mean it: inside the range the answer is the one its own
BACKEND-SOLVE gives, to the last value.")
  (:method (backend problem id &key budget)
    (declare (ignore id))
    (values (backend-solve backend problem :budget budget) nil)))

(defun solve-range (problem id &key backend budget)
  "Two values: the solution of PROBLEM, as SOLVE with the same BACKEND and
BUDGET answers it, and how that answer moves with the right-hand side of the
row ID, a constraint or a bound: NIL, not known, or the range
(:LOW l :HIGH h :SLOPES ((name . slope) ...)), rationals, with an entry for
every variable in order. L is negative and H positive, each NIL when there is
no end. For every t between L and H, both excluded, SOLVE on the same backend
of the problem whose row ID has its right-hand side plus t, everything else
the same, answers :OPTIMAL with the value of each variable plus t times its
slope: that very answer, also where several are optimal.
Only a backend that declares :RANGES knows one, only for an :OPTIMAL answer,
and not always then. The right-hand side is the one PROBLEM-ROWS and
PROBLEM-SOFT-ROWS read. The backend is chosen and checked as in SOLVE, with
the restart USE-BACKEND only. An ID that names no row is an
OPTIMIZE-SYNTAX-ERROR."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (unless (or (assoc id (problem-rows problem) :test #'equal)
              (assoc id (problem-soft-rows problem) :test #'equal))
    (syntax-error id "no row of the problem has this id"))
  (let ((backend (checked-backend problem backend)))
    (if (or (anytime-backend-p backend)
            (missing-capabilities problem backend :strict t))
        (values (solve problem :backend backend :budget budget) nil)
        (backend-solve-range backend problem id :budget budget))))

(defun infeasible-core (problem &key backend (minimal t) budget)
  "Two values: row ids of PROBLEM, in row order, whose restriction is
infeasible, and T; or NIL and NIL when the required rows and bounds of
PROBLEM can hold together. With MINIMAL (the default) the core is
irreducible. Soft rows and the objective play no part: the backend is
chosen and checked as in SOLVE on the required part of PROBLEM, and
BACKEND-INFEASIBLE-CORE is given that part. A core is a proof: a backend
that declares :HEURISTIC or :ANYTIME proves nothing and is refused with
OPTIMIZE-UNSUPPORTED, missing (:CORE), and the restart USE-BACKEND, unless
it declares :CORE.

BUDGET (NIL: none, or a non-negative integer) is given to each solve the
search runs, as it is; OPTIMIZE-BUDGET-EXCEEDED with STORE-VALUE comes from
those solves. Under a budget only what was proven within it counts: NIL and
NIL also mean that PROBLEM was not proven infeasible, and a core is infeasible
but may keep a row whose removal could not be decided. So a core of a problem
with integer variables, where a restriction may have no end of search,
returns."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (let ((required (required-part problem)))
    (if budget
        (backend-infeasible-core (checked-backend required backend :core t) required
                                 :minimal minimal :budget budget)
        (backend-infeasible-core (checked-backend required backend :core t) required
                                 :minimal minimal))))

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

(defmethod backend-infeasible-core (backend problem &key minimal budget)
  (flet ((proven-infeasible-p (problem)
           (eq (solution-status (backend-solve backend problem :budget budget))
               :infeasible)))
    (let ((solution (backend-solve backend problem :budget budget)))
      (if (eq (solution-status solution) :infeasible)
          (let ((core (core-candidates problem solution)))
            (when minimal
              ;; Infeasibility is kept by adding rows, so one pass is enough: a
              ;; row that stays was needed by a superset of the final core.
              ;; Only an :INFEASIBLE answer drops a row.
              (dolist (id core)
                (let ((rest (remove id core :test #'equal)))
                  (when (proven-infeasible-p (restrict-problem problem rest))
                    (setf core rest)))))
            (values (copy-tree core) t))
          (values nil nil)))))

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
