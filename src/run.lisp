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
;;; Rules of this file.
;;; - The protocol's part is one struct, the LEDGER, in the one slot of
;;;   ANYTIME-RUN; MAKE-RUN puts it there after BACKEND-RUN returned. LEDGER-OF
;;;   is the only way in.
;;; - The state of one advance is a PASS: fresh per advance, in the ledger
;;;   for the dynamic extent of RUN-ADVANCE only (UNWIND-PROTECT), so
;;;   nothing of an advance reaches the next, whatever way it was left.
;;; - Order is contract: in ADVANCE (finished, UNTIL on the incumbent,
;;;   timeout 0, the unlimited check, the search), in REPORT-INCUMBENT
;;;   (check, bound, strictly better, record, ON-IMPROVE, UNTIL), in
;;;   MAKE-RUN (arguments, hint, backend).
;;; - *RUN-CLOCK* is read in two places: once in ADVANCE when a timeout
;;;   that is not 0 starts, once per RUN-DEADLINE-PASSED-P while a deadline
;;;   is set. :TIMEOUT is what a reading said, never a reading at the end.
;;; - One recorder (RECORD-INCUMBENT) and one observer (OBSERVE-INCUMBENT)
;;;   serve a backend's run and the one-shot run; the answer is replaced
;;;   nowhere else but where a bound tightens.
;;; - An :ANYTIME run answers :FEASIBLE or :BUDGET only. Exact arithmetic
;;;   only. A run is advanced by its caller: no threads in 0.7.0.

(defvar *run-clock*
  (lambda ()
    (/ (get-internal-real-time) internal-time-units-per-second))
  "A function of no arguments: the time now, in seconds, as a real number,
a rational or a finite float (it is read with RATIONAL); any other value
is a TYPE-ERROR of the call that read it, with the value as its datum.
ADVANCE reads it once when it is given a TIMEOUT and
RUN-DEADLINE-PASSED-P once per call; nothing else reads it. A test binds it
to a clock it controls.")

(defun clock-now ()
  "The time *RUN-CLOCK* gives now, as a rational: the one reading of the
clock. A value that is not a finite real is a TYPE-ERROR."
  (let ((now (funcall *run-clock*)))
    (check-type now finite-real "a finite real number from *RUN-CLOCK*")
    (rational now)))

(define-condition misused-run (simple-condition optimize-error)
  ()
  (:documentation "A run was used in a way the contract does not allow and
that is not a matter of the type of an argument: a report outside an
advance of its run, a run BACKEND-RUN gave twice."))

(defun misused-run (control &rest arguments)
  (error 'misused-run :format-control control :format-arguments arguments))

; the advance in progress

(defstruct (pass (:copier nil) (:predicate nil))
  "The state of one advance: what ADVANCE was given and what happened in
it. In the ledger only while RUN-ADVANCE runs."
  (until nil :type (or null function) :read-only t)    ; the UNTIL in force
  (deadline nil :type (or null rational) :read-only t) ; of *RUN-CLOCK*; NIL: no timeout
  (stopped-p nil)                                       ; STOP-RUN was invoked
  (accepted-p nil)                                      ; UNTIL held for an incumbent
  (late-p nil))

(defstruct (ledger (:copier nil) (:predicate nil))
  "The protocol's part of a run."
  (problem nil :type problem :read-only t)
  (backend nil :read-only t)
  (seed 0 :type (integer 0) :read-only t)
  ;; the tightest of the caller's bound and those reported; of the
  ;; one-shot run, the caller's
  (bound nil :type (or null rational))
  (on-improve nil :type (or null function) :read-only t)
  (until nil :type (or null function) :read-only t)
  ;; the answer as it stands, NIL until it is first asked for or recorded;
  ;; replaced only by the recorder, by a tighter bound or by the answer of a
  ;; one-shot solve, which is what keeps RUN-SOLUTION the same object
  (answer nil :type (or null solution))
  (incumbent-p nil)                    ; ANSWER has values
  (nearest nil :type list)             ; ((name . number) ...), declaration order
  (improvements 0 :type (integer 0))
  (reason nil :type (member nil :finished :accepted :timeout :stopped :budget))
  (finished-p nil)                     ; never goes back to NIL
  (pass nil :type (or null pass)))                                         ; the deadline was seen to have passed

(defclass anytime-run ()
  ((%ledger :initform nil :accessor run-ledger))
  (:documentation "A search and its best answer so far. A backend with
:ANYTIME subclasses it; BACKEND-RUN returns a fresh instance made with the
backend's own initargs, and MAKE-RUN fills the protocol's part afterwards.
That part is the one slot %LEDGER, named by a symbol this package does not
export, so that no slot of a subclass can be the same slot."))

(defclass one-shot-run (anytime-run)
  ((%solves :initform 0 :accessor one-shot-solves))
  (:documentation "The run of a backend without :ANYTIME: its step is one
solve, and any answer but :BUDGET finishes it. Not exported: a caller sees
an ANYTIME-RUN."))

(deftype made-run ()
  "An ANYTIME-RUN whose protocol part MAKE-RUN has filled in."
  '(and anytime-run (satisfies run-ledger)))

(defun ledger-of (run)
  "The ledger of RUN, an ANYTIME-RUN that MAKE-RUN made; anything else is a
TYPE-ERROR. Every function of this file that is given a run comes here."
  (or (and (typep run 'anytime-run) (run-ledger run))
      (error 'type-error :datum run :expected-type 'made-run)))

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
  (declare (ignore backend problem seed hint moves))
  (make-instance 'one-shot-run))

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

(defmethod run-steps ((run one-shot-run))
  (one-shot-solves run))

(defmethod run-advance ((run one-shot-run) &key budget)
  ;; The step of the one-shot run is one solve, the solve of SOLVE. The
  ;; budget signal is the backend's own and reaches the caller of ADVANCE;
  ;; the deadline is not asked: a solve is not interrupted.
  (let* ((ledger (ledger-of run))
         (problem (ledger-problem ledger))
         (answer (solve-once (ledger-backend ledger) problem budget))
         (bound (ledger-bound ledger))
         ;; the backend's own object, unless the caller knows a tighter
         ;; bound than an unproven answer carries
         (standing (if (and bound
                            (not (solution-proven-p answer))
                            (tighter-bound-p problem bound (solution-bound answer)))
                       (rebound answer bound)
                       answer))
         (out-of-budget-p (eq (solution-status answer) :budget)))
    (incf (one-shot-solves run))
    (setf (ledger-answer ledger) standing)
    ;; Finished before the observers run: an error of ON-IMPROVE, or a
    ;; refuted bound, leaves a run that has its answer.
    (unless out-of-budget-p
      (setf (ledger-finished-p ledger) t))
    (when (solution-values standing)
      (record-incumbent run standing)
      (settle-run-bound run answer)
      (observe-incumbent run (ledger-answer ledger)))
    (if out-of-budget-p :budget :finished)))

(defun bounded-problem-p (problem)
  "True when an answer to PROBLEM can have a bound: it has one objective
and no soft row."
  (and (%problem-sense problem)
       (not (staged-problem-p problem))))

(defun tighter-bound-p (problem new old)
  "True when the bound NEW, a rational, says more than OLD, a rational or
NIL, about the one objective of PROBLEM: smaller under :MAXIMIZE, larger
under :MINIMIZE, anything against none. Never for a problem that has no
bound: one without an objective, with a :lex objective or with a soft row."
  (and (bounded-problem-p problem)
       (or (null old)
           (if (eq (%problem-sense problem) :maximize) (< new old) (> new old)))))

(defun tightest-bound (problem old reported)
  "The tighter of OLD, the bound of a run (a rational or NIL), and
REPORTED, a real or NIL: a bound only tightens."
  (let ((reported (and reported (rational reported))))
    (if (and reported (tighter-bound-p problem reported old))
        reported
        old)))

(defun better-objective-p (problem new old)
  "True when the solution NEW is strictly better than the solution OLD in
the sense of PROBLEM. Never for a problem without a single objective:
there only the first point counts."
  (let ((sense (%problem-sense problem))
        (new (solution-objective new))
        (old (solution-objective old)))
    (and sense (realp new) (realp old)
         (if (eq sense :maximize) (> new old) (< new old)))))

(defun record-incumbent (run solution)
  "SOLUTION, which has values, is the incumbent and the answer of RUN from
now on: the one place an incumbent is recorded, for a backend's run and for
the one-shot run. The nearest point is forgotten."
  (let ((ledger (ledger-of run)))
    (setf (ledger-answer ledger) solution
          (ledger-incumbent-p ledger) t
          (ledger-nearest ledger) nil)
    (incf (ledger-improvements ledger))
    solution))

(defun call-observer (observer solution)
  "Call OBSERVER, an ON-IMPROVE or an UNTIL, with SOLUTION under the restart
STOP-RUN: the one place an observer of a run is called. Two values: what
OBSERVER returned, and true when it invoked the restart instead."
  (restart-case (values (funcall observer solution) nil)
    (stop-run ()
      :report "Stop this advance of the run."
      (values nil t))))

(defun ask-until (run solution)
  "Test the UNTIL in force (the one of the advance in progress, else the
run's) on SOLUTION, the answer of RUN, which has values. True when the
search must stop now: UNTIL held, or invoked STOP-RUN; the advance in
progress, if any, is told which."
  (let* ((ledger (ledger-of run))
         (pass (ledger-pass ledger))
         (until (if pass (pass-until pass) (ledger-until ledger))))
    (when until
      (multiple-value-bind (held-p stopped-p) (call-observer until solution)
        (cond (stopped-p
               (when pass (setf (pass-stopped-p pass) t))
               t)
              (held-p
               (when pass (setf (pass-accepted-p pass) t))
               t)
              (t nil))))))

(defun observe-incumbent (run solution)
  "Tell the observers of RUN about SOLUTION, its incumbent, which is
recorded already: ON-IMPROVE, then, unless it invoked STOP-RUN, the UNTIL
in force. True when the search must stop now; the advance in progress, if
any, is told why. An error of an observer passes through."
  (let* ((ledger (ledger-of run))
         (pass (ledger-pass ledger))
         (on-improve (ledger-on-improve ledger)))
    (cond ((and on-improve (nth-value 1 (call-observer on-improve solution)))
           (when pass (setf (pass-stopped-p pass) t))
           t)
          (t (ask-until run solution)))))

(defun settle-run-bound (run &optional origin)
  "After the answer of RUN changed: when it refutes the bound it carries
(BOUND-REFUTED-P), the run first loses its bound, so that a handler that
unwinds leaves a run without the false claim, and then
OPTIMIZE-REFUTED-BOUND is signalled for RUN (SETTLED-BOUND): CONTINUE goes
on without a bound, USE-VALUE with another. The answer is ORIGIN, by
default the answer there was, with the bound that stands; ORIGIN itself
when that is its bound already (the one-shot run: the backend's own
object)."
  (let* ((ledger (ledger-of run))
         (answer (ledger-answer ledger))
         (bound (and answer (%solution-bound answer))))
    (when (and answer (bound-refuted-p answer bound))
      (let ((origin (or origin answer)))
        (flet ((stand (bound)
                 (setf (ledger-bound ledger) bound
                       (ledger-answer ledger)
                       (if (eql (%solution-bound origin) bound)
                           origin
                           (rebound origin bound)))))
          (stand nil)
          (let ((another (settled-bound answer bound run)))
            (when another
              (stand another))))))))

(defun check-reporting (run ledger what)
  "WHAT, a report of a backend, is for the advance of RUN in progress: a
MISUSED-RUN (an OPTIMIZE-ERROR) when there is none, and for the one-shot
run, which has no search to report from."
  (when (or (typep run 'one-shot-run)
            (null (ledger-pass ledger)))
    (misused-run "~A outside an advance of the run ~S: a backend reports ~
                  from inside its RUN-ADVANCE, to the run that is advanced"
                 what run)))

(defun report-incumbent (run values
                         &key bound (exact-p t) accuracy (objective nil objective-p))
  "For a backend, inside RUN-ADVANCE, to the run that is advanced (anywhere
else, and for a one-shot run: an OPTIMIZE-ERROR, after the types of the
arguments were read, and nothing is recorded): VALUES, ((name . number) ...)
with every variable, is a point of the problem. The protocol checks it
exactly: a point that breaks a row or a bound of PROBLEM-ROWS, or has a
fraction where an integer must be, is an OPTIMIZE-ERROR and is not
recorded. The solution is exact when every value is a rational; a float
among them makes it inexact, checked as it is. With EXACT-P NIL the point
is a float backend's: it is not checked, and the solution says it is
inexact, with ACCURACY, as MAKE-SOLUTION does. OBJECTIVE, when it is given
and not NIL, is the objective at VALUES as the backend already has it, a
finite real (else a TYPE-ERROR) read with RATIONAL: the backend's word, not
checked, and the objective is then not evaluated; it is not looked at for a
problem without an objective. BOUND, NIL or a real, is a proven bound of
the backend's own: it tightens the bound of the run (RUN-BOUND), whether or
not the point becomes the incumbent, and a bound never loosens. A point
whose objective is not strictly better, in the problem's sense, than the
incumbent's is ignored (for a problem without an objective, every point
after the first): the value is NIL, unless the bound tightened while there
is an incumbent; the answer is then a fresh solution, the UNTIL in force is
tested on it (ON-IMPROVE is not called: the incumbent is the same), and the
value is true when it held. Otherwise the point becomes the incumbent:
RUN-SOLUTION is the :FEASIBLE solution of it, its values as MAKE-SOLUTION
keeps them, with the bound of the run; RUN-IMPROVEMENTS grows by one;
ON-IMPROVE is called with the solution; then, unless the run was stopped,
the UNTIL in force is tested on it. The restart STOP-RUN is available in
both. True when the backend must stop searching now: STOP-RUN was invoked,
or UNTIL held. An exact answer that is strictly better than the bound it
would carry refutes that bound: after the incumbent and before the
observers, the run loses its bound and OPTIMIZE-REFUTED-BOUND is signalled
with the run, with the restarts CONTINUE (no bound) and USE-VALUE (another
bound). An error signalled by an observer passes through, after the
incumbent was recorded. Not defined in 0.7.0 for a problem with a
(:lex ...) objective or a soft row."
  (let* ((ledger (ledger-of run))
         (problem (ledger-problem ledger)))
    (check-type bound (or null real))
    (check-type objective (or null finite-real))
    (check-reporting run ledger 'report-incumbent)
    ;; 1. The exact check, with the public checkers of a point; nothing is
    ;; recorded of a point they refuse, and its objective is not evaluated.
    (when exact-p
      (multiple-value-bind (satisfied-p row) (problem-satisfied-p problem values)
        (unless satisfied-p
          (invalid-solution problem "the reported incumbent ~S breaks the row ~S"
                            values row)))
      (multiple-value-bind (integral-p name) (problem-integral-p problem values)
        (unless integral-p
          (invalid-solution problem "the reported incumbent ~S has no integer for ~S"
                            values name))))
    ;; The solution of the point, with the bound the run will have: the one
    ;; evaluation of the objective, unless the backend gave it. An error
    ;; here records nothing either.
    (let* ((old (ledger-bound ledger))
           (tightest (tightest-bound problem old bound))
           (candidate (apply #'build-solution problem :feasible
                             :values values
                             ;; a float is not an exact number of the point
                             :exact-p (and exact-p
                                           (every (lambda (pair) (rationalp (cdr pair)))
                                                  values))
                             :accuracy accuracy :bound tightest
                             (and objective-p objective (list :objective objective))))
           (incumbent-p (ledger-incumbent-p ledger))
           (standing (ledger-answer ledger)))
      ;; 2. The bound, whether or not the point is taken.
      (setf (ledger-bound ledger) tightest)
      (cond
        ;; 3. Only a strictly better point counts. 4. to 6. Record, the
        ;; bound against the new answer, then the observers.
        ((or (not incumbent-p)
             (better-objective-p problem candidate standing))
         (record-incumbent run candidate)
         (settle-run-bound run)
         (observe-incumbent run (ledger-answer ledger)))
        ((eql tightest old)
         nil)
        ;; The answer there was is that point with the new bound, a fresh
        ;; solution: it may be good enough now.
        (t
         (setf (ledger-answer ledger) (rebound standing tightest))
         (settle-run-bound run)
         (ask-until run (ledger-answer ledger)))))))

(defun report-nearest (run values)
  "For a backend, inside RUN-ADVANCE, to the run that is advanced (anywhere
else, and for a one-shot run: an OPTIMIZE-ERROR, and nothing is recorded),
while RUN has no incumbent: VALUES, ((name . number) ...) with every
variable, is the least-violating point the search holds. RUN-NEAREST reads
it. Ignored once there is an incumbent. Returns NIL."
  (let* ((ledger (ledger-of run))
         (problem (ledger-problem ledger))
         (table (point-table problem values)))
    (check-reporting run ledger 'report-nearest)
    (unless (ledger-incumbent-p ledger)
      (setf (ledger-nearest ledger)
            (loop for name in (problem-names problem)
                  collect (cons name (gethash name table)))))
    nil))

(defun run-deadline-passed-p (run)
  "For a backend, inside RUN-ADVANCE, once per step and before the step:
true when the TIMEOUT of this advance has passed, that is when the time
*RUN-CLOCK* gives now is at least the time it gave when the advance began
plus the timeout. Always false for an advance without a timeout, and then
the clock is not read."
  (let* ((pass (ledger-pass (ledger-of run)))
         (deadline (and pass (pass-deadline pass))))
    (when (and deadline (>= (clock-now) deadline))
      (setf (pass-late-p pass) t))))

;;; The caller's side

(defun read-hint (problem hint)
  "HINT as BACKEND-RUN gets it: ((name . rational) ...) in the declaration
order of PROBLEM, only what was named, NIL for none. HINT is NIL, a
solution (its values) or pairs of a declared variable and a finite real
number, each variable at most once; anything else is an
OPTIMIZE-SYNTAX-ERROR, whose form is the name for a name PROBLEM does not
declare."
  (let ((pairs (if (solution-p hint) (%solution-values hint) hint))
        (given (make-hash-table :test 'eq)))
    (unless (proper-list-p pairs)
      (syntax-error hint "not a hint: NIL, a solution or ((name . number) ...)"))
    (dolist (pair pairs)
      (unless (and (consp pair) (finite-real-p (cdr pair)))
        (syntax-error pair "not a (name . number) pair of a hint"))
      (destructuring-bind (name . number) pair
        (unless (find name (%problem-declarations problem) :key #'first)
          (syntax-error name "the variable ~S of the hint is not declared" name))
        (when (nth-value 1 (gethash name given))
          (syntax-error pair "the hint names ~S twice" name))
        (setf (gethash name given) (rational number))))
    (loop for name in (problem-names problem)
          for (number given-p) = (multiple-value-list (gethash name given))
          when given-p
            collect (cons name number))))

(defun read-run-arguments (problem seed hint bound moves on-improve until)
  "The arguments MAKE-RUN and SOLVE share, read in the order the contract
pins: the types first (a TYPE-ERROR), then the hint (an
OPTIMIZE-SYNTAX-ERROR), all before a backend is looked for. The value is
the hint as READ-HINT gives it."
  (check-type seed (or null (integer 0)))
  (check-type bound (or null real))
  (check-type moves list)
  (check-type on-improve (or null function))
  (check-type until (or null function))
  (read-hint problem hint))

(defun start-run (problem backend &key seed hint bound moves on-improve until)
  "The run of BACKEND, which CHECKED-BACKEND passed, on PROBLEM: the
backend's own for one that declares :ANYTIME, else the one-shot run, with
the protocol's part filled in. The arguments were read by
READ-RUN-ARGUMENTS; HINT is the normalised one. It searches nothing. What
BACKEND-RUN gives is a fresh instance of the backend's own subclass of
ANYTIME-RUN, one RUN-ADVANCE has a method for: anything else is a
TYPE-ERROR, and a run that is in use already (BACKEND-RUN gave it before)
is an OPTIMIZE-ERROR and is left as it was. BOUND is kept only for a
problem whose answers can have one."
  (let* ((seed (or seed 0))
         (run (if (anytime-backend-p backend)
                  (backend-run backend problem
                               :seed seed :hint hint
                               :moves (or moves (default-moves problem)))
                  (make-instance 'one-shot-run))))
    (when (anytime-backend-p backend)
      ;; its own subclass: the one-shot run is not a search of its own,
      ;; and neither is a class nothing advances
      (unless (and (typep run '(and anytime-run (not one-shot-run)))
                   (compute-applicable-methods #'run-advance (list run)))
        (error 'type-error :datum run
                           :expected-type '(and anytime-run (not one-shot-run))))
      (when (run-ledger run)
        (misused-run "BACKEND-RUN of ~S gave the run ~S, which is in use: ~
                      a run is made for one MAKE-RUN"
                     backend run)))
    (setf (run-ledger run)
          (make-ledger :problem problem :backend backend :seed seed
                       :bound (and bound
                                   (bounded-problem-p problem)
                                   (rational bound))
                       :on-improve on-improve :until until))
    run))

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
  (check-type problem problem)
  (let ((hint (read-run-arguments problem seed hint bound moves on-improve until)))
    (start-run problem
               ;; no USE-VALUE: a run is of the problem it was given
               (checked-backend problem backend :run t :also (and moves '(:moves)))
               :seed seed :hint hint :bound bound :moves moves
               :on-improve on-improve :until until)))

(defun advance (run &key budget timeout (until nil until-p))
  "Continue the search of RUN where it stopped. Two values: the answer as it
stands (RUN-SOLUTION) and the reason this advance ended, also RUN-REASON:
:FINISHED, the backend has nothing more to do (a finished run stays
finished: every later advance returns at once with :FINISHED and takes no
step); :ACCEPTED, the UNTIL in force held for the answer; :TIMEOUT;
:STOPPED, the restart STOP-RUN was invoked from ON-IMPROVE or from UNTIL;
:BUDGET, the steps of this advance ran out. BUDGET is NIL or a non-negative
integer: steps of this advance, with SIGNAL-BUDGET-EXCEEDED and STORE-VALUE
as in SOLVE. TIMEOUT is NIL or a non-negative finite real: seconds of
*RUN-CLOCK* for this advance. UNTIL, when given (NIL included), replaces
the UNTIL of the run for this advance. In order: the arguments are read (a
TYPE-ERROR) and RUN-REASON is NIL from then until this advance returns, so
it is NIL after an advance that was left any other way; a finished run
returns; the UNTIL in force is tested when there is an incumbent, with
STOP-RUN available, and true ends the advance with :ACCEPTED and no step
(STOP-RUN: with :STOPPED); a TIMEOUT of 0 ends it with :TIMEOUT and no
step; an advance of a run on an :ANYTIME backend with no BUDGET, no TIMEOUT,
no UNTIL in force and no ON-IMPROVE signals OPTIMIZE-UNLIMITED-RUN, with
the restart STORE-VALUE (a budget); then the backend searches."
  (let ((ledger (ledger-of run)))
    (check-type budget (or null (integer 0)))
    (check-type timeout (or null (and (real 0) finite-real)))
    (check-type until (or null function))
    (setf (ledger-reason ledger) nil)
    (let ((until (if until-p until (ledger-until ledger))))
      (flet ((end (reason)
               (setf (ledger-reason ledger) reason)
               (values (run-solution run) reason)))
        ;; 1. A finished run stays finished.
        (when (ledger-finished-p ledger)
          (return-from advance (end :finished)))
        ;; 2. The incumbent there is already passes.
        (when (and until (ledger-incumbent-p ledger))
          (multiple-value-bind (held-p stopped-p)
              (call-observer until (run-solution run))
            (cond (stopped-p (return-from advance (end :stopped)))
                  (held-p (return-from advance (end :accepted))))))
        ;; 3. No time at all: the clock is not read.
        (when (and timeout (zerop timeout))
          (return-from advance (end :timeout)))
        ;; 4. A search of the backend's own that nothing would end.
        (when (and (not (typep run 'one-shot-run))
                   (null budget) (null timeout) (null until)
                   (null (ledger-on-improve ledger)))
          (setf budget
                (restart-case (error 'optimize-unlimited-run :run run)
                  (store-value (steps)
                    :report "Give this advance a budget of steps."
                    :interactive read-steps
                    (check-type steps (integer 1))
                    steps))))
        ;; 5. The search. The state of this advance is a fresh pass, in
        ;; the ledger only while RUN-ADVANCE runs, whatever way it is left;
        ;; the pass there was (an observer may advance the run it watches)
        ;; is put back.
        (let* ((pass (make-pass
                      :until until
                      :deadline (and timeout
                                     ;; the one reading of the start
                                     (+ (clock-now) (rational timeout)))))
               (outer (ledger-pass ledger))
               (said (unwind-protect
                          (progn (setf (ledger-pass ledger) pass)
                            (run-advance run :budget budget))
                       (setf (ledger-pass ledger) outer))))
          (when (eq said :finished)
            (setf (ledger-finished-p ledger) t))
          (end (cond ((pass-stopped-p pass) :stopped)
                     ((pass-accepted-p pass) :accepted)
                     ((pass-late-p pass) :timeout)
                     ((eq said :finished) :finished)
                     (t :budget))))))))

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
  (let ((ledger (ledger-of run)))
    ;; The answer is kept, so that it is the same object until the
    ;; recorder or a tighter bound replaces it; with none yet it is made
    ;; here, once.
    (or (ledger-answer ledger)
        (setf (ledger-answer ledger)
              (make-solution (ledger-problem ledger) :budget
                             :bound (ledger-bound ledger))))))

(defun run-reason (run)
  "The reason the last ADVANCE of RUN ended: :ACCEPTED, :BUDGET, :TIMEOUT,
:STOPPED or :FINISHED; NIL before the first."
  (ledger-reason (ledger-of run)))

(defun run-improvements (run)
  "How many incumbents RUN has had so far."
  (ledger-improvements (ledger-of run)))

(defun run-problem (run)
  "The problem of RUN."
  (ledger-problem (ledger-of run)))

(defun run-backend (run)
  "The backend of RUN."
  (ledger-backend (ledger-of run)))

(defun run-seed (run)
  "The seed of RUN: a non-negative integer, 0 when none was given."
  (ledger-seed (ledger-of run)))

(defun run-bound (run)
  "The bound of RUN, a rational, NIL when there is none: the bound of its
answer as it stands, (solution-bound (run-solution run)). For a backend's
own run that is the tightest of the bound MAKE-RUN was given and those its
backend reported so far; of a one-shot answer, its own when it is proven
or carries a tighter one. NIL for a problem whose answers have no bound,
and once an answer refuted the bound (OPTIMIZE-REFUTED-BOUND)."
  (solution-bound (run-solution run)))

(defun run-nearest (run)
  "Two values while RUN has no incumbent and its backend reported a nearest
point: the last one reported, ((name . value) ...) in declaration order, a
fresh list, and the ids of the rows of PROBLEM-ROWS it breaks, in row
order. NIL and NIL otherwise."
  (let* ((ledger (ledger-of run))
         (nearest (ledger-nearest ledger))
         (problem (ledger-problem ledger)))
    (if (or (null nearest) (ledger-incumbent-p ledger))
        (values nil nil)
        (let ((table (point-table problem nearest)))
          (values (copy-alist nearest)
                  (loop for (id relation terms rhs) in (%problem-rows problem)
                        when (plusp (row-violation relation terms rhs table))
                          collect (copy-tree id)))))))

(defun stop-run (&optional condition)
  "Invoke the restart STOP-RUN, which is available while an observer of a
run is called, ON-IMPROVE or UNTIL: the advance that called it, the
innermost one, ends with :STOPPED, after the incumbent the observer was
called with is recorded. As CL:CONTINUE does with its restart: returns NIL
when no such restart is active."
  (let ((restart (find-restart 'stop-run condition)))
    (when restart
      (invoke-restart restart))))
