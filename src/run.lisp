(in-package #:optimize-protocol)

;;; Anytime runs (0.7.0). A run is to SOLVE what a session is to a changing
;;; problem: an object that holds a search and its best answer so far, that
;;; an application or an agent can watch (ON-IMPROVE), stop (UNTIL,
;;; STOP-RUN, a timeout, a budget) and resume (ADVANCE). It works on every
;;; backend: one that declares :ANYTIME makes its own run (BACKEND-RUN,
;;; RUN-ADVANCE, REPORT-INCUMBENT); any other gets the one-shot run, whose
;;; first advance is the SOLVE of 0.6.0.
;;;
;;; The protocol's part of a run is the problem, the seed, the bound, the
;;; observers, the incumbent as a solution, the nearest point, the reason of
;;; the last advance and the deadline; it does all the checking: a point a
;;; backend reports is checked exactly before it becomes an answer. The
;;; backend's part is the search and its count of steps.
;;;
;;; SOLVE is MAKE-RUN, one ADVANCE, RUN-SOLUTION. With none of the keys of
;;; 0.7.0 it is exactly the SOLVE of 0.6.0: the same calls to BACKEND-SOLVE,
;;; the same value.
;;;
;;; Contract commit: stubs. The lambda lists and the docstrings are final;
;;; the slots of ANYTIME-RUN are the implementation's.

(defvar *run-clock*
  (lambda ()
    (/ (get-internal-real-time) internal-time-units-per-second))
  "A function of no arguments: the time now, in seconds, as a real number.
ADVANCE reads it once when it is given a TIMEOUT and
RUN-DEADLINE-PASSED-P once per call; nothing else reads it. A test binds it
to a clock it controls.")

(defclass anytime-run ()
  ()
  (:documentation "A search and its best answer so far. A backend with
:ANYTIME subclasses it; BACKEND-RUN returns a fresh instance made with the
backend's own initargs, and MAKE-RUN fills the protocol's part afterwards."))

;;; The backend side

(defgeneric backend-run (backend problem &key seed hint moves)
  (:documentation "A fresh run of BACKEND for PROBLEM: an instance of its
subclass of ANYTIME-RUN, which has searched nothing yet. Called by MAKE-RUN
after the checks. SEED is a non-negative integer (0 when the caller gave
none): every random choice of the run is drawn from (make-random-source
seed). HINT is NIL or ((name . rational) ...) over some or all variables,
in declaration order: a start, not a constraint. MOVES is a list of sources
of moves, (default-moves problem) when the caller gave none. The default
method, for a backend without :ANYTIME, returns the one-shot run and ignores
the three keys."))

(defmethod backend-run (backend problem &key seed hint moves)
  (declare (ignore problem seed hint moves))
  (not-implemented (list 'backend-run backend)))

(defgeneric run-advance (run &key budget)
  (:documentation "Continue the search of RUN where it stopped. Called by
ADVANCE, never by a caller. BUDGET is NIL or a non-negative integer: the
steps this advance may take; before a step that would pass it the backend
calls (signal-budget-exceeded budget), goes on when that returns more steps
and stops when it returns NIL. Once per step, before the step, the backend
asks RUN-DEADLINE-PASSED-P and stops when it is true; it tells each better
feasible point through REPORT-INCUMBENT and stops when that returns true;
while there is no incumbent it tells its least-violating point through
REPORT-NEAREST. The value is :FINISHED when the search has nothing more to
do, else :BUDGET (also when it stopped because it was told to: the protocol
knows why). The state it leaves must be the state a longer advance would
have passed through, so that stopping and resuming changes nothing."))

(defgeneric run-steps (run)
  (:documentation "The steps the search of RUN has taken, over all its
advances: a non-negative integer. A backend's subclass of ANYTIME-RUN has a
method; the count is part of the state of its search. Of the one-shot run:
the advances that called the backend."))

(defmethod run-steps (run)
  (not-implemented (list 'run-steps run)))

(defun report-incumbent (run values &key bound (exact-p t) accuracy)
  "For a backend, inside RUN-ADVANCE: VALUES, ((name . number) ...) with
every variable, is a point of the problem. The protocol checks it exactly:
a point that breaks a row or a bound of PROBLEM-ROWS, or has a fraction
where an integer must be, is an OPTIMIZE-ERROR and is not recorded. With
EXACT-P NIL the point is a float backend's: it is not checked, and the
solution says it is inexact, with ACCURACY, as MAKE-SOLUTION does. BOUND,
NIL or a real, is a proven bound of the backend's own: it tightens the
bound of the run (RUN-BOUND), whether or not the point becomes the
incumbent, and a bound never loosens. A point whose objective is not
strictly better, in the problem's sense, than the incumbent's is ignored
(for a problem without an objective, every point after the first) and the
value is NIL. Otherwise it becomes the incumbent: RUN-SOLUTION is the
:FEASIBLE solution of it, its values as MAKE-SOLUTION keeps them, with the
bound of the run; RUN-IMPROVEMENTS grows by one; ON-IMPROVE is called with
the solution, with the restart STOP-RUN available; then, unless the run was
stopped, the UNTIL in force is tested on it. True when the backend must
stop searching now: STOP-RUN was invoked, or UNTIL held. An error signalled
by ON-IMPROVE passes through, after the incumbent was recorded. Not defined
in 0.7.0 for a problem with a (:lex ...) objective or a soft row."
  (declare (ignore values bound exact-p accuracy))
  (not-implemented (list 'report-incumbent run)))

(defun report-nearest (run values)
  "For a backend, inside RUN-ADVANCE, while RUN has no incumbent: VALUES,
((name . number) ...) with every variable, is the least-violating point the
search holds. RUN-NEAREST reads it. Ignored once there is an incumbent.
Returns NIL."
  (declare (ignore values))
  (not-implemented (list 'report-nearest run)))

(defun run-deadline-passed-p (run)
  "For a backend, inside RUN-ADVANCE, once per step and before the step:
true when the TIMEOUT of this advance has passed, that is when the time
*RUN-CLOCK* gives now is at least the time it gave when the advance began
plus the timeout. Always false for an advance without a timeout, and then
the clock is not read."
  (not-implemented (list 'run-deadline-passed-p run)))

;;; The caller's side

(defun make-run (problem &key backend seed hint bound moves on-improve until)
  "A run on PROBLEM with BACKEND, else (default-backend). It searches
nothing. The arguments are read first: SEED is NIL (the seed 0) or a
non-negative integer, BOUND is NIL or a real, ON-IMPROVE and UNTIL are NIL
or functions, MOVES is a list, else a TYPE-ERROR; HINT is NIL, a solution
(its values; none when it has no values) or ((name . number) ...) over some
or all variables, each at most once: a name PROBLEM does not declare is an
OPTIMIZE-SYNTAX-ERROR whose form is the name, and anything else that is not
a hint is an OPTIMIZE-SYNTAX-ERROR. Then the backend is chosen and checked
as in SOLVE (OPTIMIZE-NO-BACKEND, OPTIMIZE-UNSUPPORTED, OPTIMIZE-NON-CONVEX,
the restart USE-BACKEND, the checks again on the backend it gives), with two
additions: a backend that declares :ANYTIME must itself declare everything
PROBLEM requires, :STRENGTHS and :LEX included (the stages are not used
inside its run); and MOVES that are not NIL need a backend that declares
:MOVES, else OPTIMIZE-UNSUPPORTED naming (:moves). The other keys are never
refused: a backend that has no use for them ignores them."
  (declare (ignore problem backend seed hint bound moves on-improve until))
  (not-implemented 'make-run))

(defun advance (run &key budget timeout (until nil until-p))
  "Continue the search of RUN where it stopped. Two values: the answer as it
stands (RUN-SOLUTION) and the reason this advance ended, also RUN-REASON:
:FINISHED, the backend has nothing more to do (a finished run stays
finished: every later advance returns at once with :FINISHED and takes no
step); :ACCEPTED, the UNTIL in force held for the incumbent; :TIMEOUT;
:STOPPED, the restart STOP-RUN was invoked from ON-IMPROVE; :BUDGET, the
steps of this advance ran out. BUDGET is NIL or a non-negative integer:
steps of this advance, with SIGNAL-BUDGET-EXCEEDED and STORE-VALUE as in
SOLVE. TIMEOUT is NIL or a non-negative real: seconds of *RUN-CLOCK* for
this advance. UNTIL, when given (NIL included), replaces the UNTIL of the
run for this advance. In order: a finished run returns; the UNTIL in force
is tested when there is an incumbent, and true ends the advance with
:ACCEPTED and no step; a TIMEOUT of 0 ends it with :TIMEOUT and no step; an
advance of a run on an :ANYTIME backend with no BUDGET, no TIMEOUT, no UNTIL
in force and no ON-IMPROVE signals OPTIMIZE-UNLIMITED-RUN, with the restart
STORE-VALUE (a budget); then the backend searches."
  (declare (ignore budget timeout until until-p))
  (not-implemented (list 'advance run)))

(defun run-solution (run)
  "The answer of RUN as it stands. With an incumbent: a :FEASIBLE solution
of it, with the certificate (:FEASIBLE :VALUES ...) and the bound of the
run; the same object from call to call, and the one ON-IMPROVE was given,
until the incumbent or the bound changes. With none: a :BUDGET solution, no
values, with the bound of the run. Of the one-shot run after its backend
answered: that answer as the backend gave it (:OPTIMAL, :FEASIBLE,
:INFEASIBLE, :UNBOUNDED or :BUDGET), the very object unless the run has a
tighter bound to add (then SOLUTION-WITH-BOUND of it). A run of an :ANYTIME
backend never answers :OPTIMAL, :INFEASIBLE or :UNBOUNDED: it has no proof."
  (not-implemented (list 'run-solution run)))

(defun run-reason (run)
  "The reason the last ADVANCE of RUN ended: :ACCEPTED, :BUDGET, :TIMEOUT,
:STOPPED or :FINISHED; NIL before the first."
  (not-implemented (list 'run-reason run)))

(defun run-improvements (run)
  "How many incumbents RUN has had so far."
  (not-implemented (list 'run-improvements run)))

(defun run-problem (run)
  "The problem of RUN."
  (not-implemented (list 'run-problem run)))

(defun run-backend (run)
  "The backend of RUN."
  (not-implemented (list 'run-backend run)))

(defun run-seed (run)
  "The seed of RUN: a non-negative integer, 0 when none was given."
  (not-implemented (list 'run-seed run)))

(defun run-bound (run)
  "The bound of RUN, a rational, NIL when there is none: the tightest of the
bound MAKE-RUN was given and those its backend reported so far. It is the
bound of RUN-SOLUTION, except of a one-shot answer that is proven or
carries a tighter bound of its own."
  (not-implemented (list 'run-bound run)))

(defun run-nearest (run)
  "Two values while RUN has no incumbent and its backend reported a nearest
point: the last one reported, ((name . value) ...) in declaration order, a
fresh list, and the ids of the rows of PROBLEM-ROWS it breaks, in row
order. NIL and NIL otherwise."
  (not-implemented (list 'run-nearest run)))

(defun stop-run (&optional condition)
  "Invoke the restart STOP-RUN, which is available while ON-IMPROVE runs:
the advance ends with :STOPPED, after the incumbent ON-IMPROVE was called
with is recorded. As CL:CONTINUE does with its restart: returns NIL when no
such restart is active."
  (declare (ignore condition))
  (not-implemented 'stop-run))
