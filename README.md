# optimize-protocol

Linear optimisation for [cl-stack](https://github.com/egao1980/cl-stack): problems as data, `solve`, statuses as values, duals, infeasibility cores and certificates anyone can check, behind a CLOS solver protocol (nickname `stack-optimize`). Exact rational arithmetic. No dependencies.

**Status:** 0.2.0 (slices OP0 and OP1, Track L): linear problems over real variables, constraint strengths, `:lex` objectives and sessions. Brief and the full contract: [cl-stack/docs/capabilities/optimize.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/optimize.md). First backend: [`optimize-backend-simplex`](https://github.com/egao1980/optimize-backend-simplex). Quadratic objectives and integer variables are later slices.

```lisp
(asdf:load-system "optimize-backend-simplex")   ; sets *optimize-backend*
(use-package :optimize-protocol)

(defvar *p*
  (make-problem
   :variables   '((doors :lower 0) (windows :lower 0))
   :constraints '((:constraint plant-1 (<= doors 4))
                  (:constraint plant-2 (<= (* 2 windows) 12))
                  (:constraint plant-3 (<= (+ (* 3 doors) (* 2 windows)) 18)))
   :objective   '(:maximize (+ (* 3 doors) (* 5 windows)))))

(let ((s (solve *p*)))
  (solution-status s)        ; => :OPTIMAL
  (solution-values s)        ; => ((DOORS . 2) (WINDOWS . 6))
  (solution-objective s)     ; => 36
  (solution-duals s)         ; => ((PLANT-2 . 3/2) (PLANT-3 . 1))
  (check-certificate *p* (solution-certificate s)))   ; => T
```

- **A problem is data.** Variables are `name` or `(name :lower l :upper u :kind k)`; they are free unless bounded. Constraints are `(<= e e)`, `(>= e e)`, `(= e e)`, optionally `(:constraint id relation)`. Expressions are linear: numbers, names, `+`, `-`, `*` with one non-constant factor, `/` by constants. Floats are read as exact rationals. `problem-form` / `read-problem` round-trip; `problem-rows` and `problem-objective-terms` give the normal form.
- **Statuses are values:** `:optimal`, `:infeasible`, `:unbounded`, `:budget`. An infeasible problem is a normal answer.
- **Why not:** `(infeasible-core p)` returns an irreducible set of row ids (constraint ids, and `(:lower x)` / `(:upper x)` for bounds); `(restrict-problem p ids)` is the sub-problem.
- **Certificates** are plain lists: a dual solution for `:optimal`, Farkas multipliers for `:infeasible`, a point and a ray for `:unbounded`. `check-certificate` checks one with a few exact sums, no backend and no search; it returns `T`, or `NIL` and a reason.
- **Conditions:** `optimize-syntax-error` (the offending form and a reason), `optimize-no-backend` and `optimize-unsupported` (restart `use-backend`), `optimize-budget-exceeded` (not an error; restart `store-value` allows further steps, unhandled the answer is a `:budget` solution).
- **Backends** implement `backend-solve` and `backend-capabilities`, and answer with `make-solution`.

## 0.2.0: strengths, `:lex` objectives, sessions

```lisp
(defvar *split*
  (make-problem
   :variables   '((left :lower 0) (right :lower 0))
   :constraints '((:constraint total (= (+ left right) 100))
                  (:constraint room  (>= left 20))
                  (:constraint even  (= left right) :strength :weak))))

(let ((s (solve *split*)))
  (solution-values s)        ; => ((LEFT . 50) (RIGHT . 50))
  (solution-violations s))   ; => NIL

(let ((session (make-session *split*)))
  (update session)                       ; => ((LEFT NIL 50) (RIGHT NIL 50)), :OPTIMAL
  (add-edit-variable session 'left)      ; :strong by default
  (suggest-value session 'left 70)
  (update session)                       ; => ((LEFT 50 70) (RIGHT 50 30)), :OPTIMAL
  (suggest-value session 'left 10)
  (update session)                       ; => ((LEFT 70 20) (RIGHT 30 80)), :OPTIMAL
  (problem-form (session-problem session)))
;; => (:PROBLEM :VARIABLES ((LEFT :LOWER 0) (RIGHT :LOWER 0))
;;     :CONSTRAINTS ((:CONSTRAINT TOTAL (= (+ LEFT RIGHT) 100))
;;                   (:CONSTRAINT ROOM (>= LEFT 20))
;;                   (:CONSTRAINT EVEN (= LEFT RIGHT) :STRENGTH :WEAK)
;;                   (:CONSTRAINT (:EDIT LEFT) (= LEFT 10) :STRENGTH :STRONG))
;;     :OBJECTIVE NIL)
```

- **Strengths and levels.** `(:constraint id relation :strength s)`, with `s` one of `:required`, a level, or `(level weight)` with a positive weight. The levels are `(:strong :medium :weak)`, or the problem's own: `(make-problem … :levels '(must wish))`, strongest first. A constraint without a strength is required, and so are bounds. A soft row is violated by `|a·x − b|` (`=`) or by the excess (`<=`, `>=`); a level's total is the sum of weight times violation.
- **What is optimal.** Among the points that satisfy the required rows: the least total of the first level, then of each next level, then each objective in order. No weight in a weaker level outweighs a stronger level; soft rows come before the objective and never make a problem infeasible.
- **`:lex` objectives.** `(:lex (:minimize e) (:maximize e) …)`: each objective is optimised on the points where the ones before it are at their optimum. `solution-objective` is then a list.
- **Ids.** A constraint id may also be `(:edit name)` for a declared variable; sessions use it for wishes.
- **Readers.** `problem-levels`; `problem-rows` (the required rows and the bounds, as in 0.1.0) and `problem-soft-rows` (`(id relation terms rhs level weight)`); `problem-objective-stages` (`(sense terms constant)` per objective); `problem-requirements` (`:linear`, then `:integer`, `:strengths`, `:lex` as they apply); `(problem-satisfied-p p values)`, `(problem-violations p values)` and `(problem-violation-totals p values)` for any point; `solution-violations`. `problem-form` ends with `:levels L` when levels were given, and `read-problem` takes it. `restrict-problem` keeps soft constraints, with their strength, and the levels.
- **Any `:linear` backend solves them.** `:strengths` and `:lex` are never missing in `solve`. A backend that declares them gets the problem as it is. Any other gets it by stages, through its own `backend-solve`, on problems that require neither: the required rows, one stage per level that has soft rows (with error variables), one per objective, each holding the earlier ones at their optimum. The answer is a solution of the original problem, exact when the backend's answers were. `budget` goes to each stage, and a stage that runs out ends the solve with `:budget`.
- **Duals and certificates.** An `:optimal` or `:unbounded` answer to a problem with a soft row or a `:lex` objective has no duals and no certificate in 0.2.0 (`check-certificate` answers `:unsupported` for such claims). An `:infeasible` answer keeps its Farkas certificate over the required rows and bounds, and `infeasible-core` looks at that required part only.
- **Sessions.** `(make-session problem &key backend)` does not solve. `add-constraint` / `remove-constraint`, `add-variable` / `remove-variable`, `add-edit-variable` / `suggest-value` / `remove-edit-variable` change the problem; `session-problem` is the problem as it stands, as data. `(update session &key budget)` solves it and returns the delta `((name old new) …)` for the variables that moved, and the status. When the status is not `:optimal` the delta is NIL and `session-values` stays: the last answer that worked is still there. `session-status`, `session-values`, `session-value`, `session-edit-variables`, `session-infeasible-core` read the session.
- **Changes are checked like the problem.** What `make-problem` would refuse in the changed problem is an `optimize-syntax-error`. Other misuse is an `optimize-session-error` with a reason (`:unknown-constraint`, `:unknown-variable`, `:variable-in-use`, `:not-an-edit-variable`, `:already-an-edit-variable`) and the id or name as datum. A change that needs a capability the backend lacks is an `optimize-unsupported`; from a change it offers no `use-backend` restart, because a session keeps its backend. A variable is in use (`:variable-in-use`) while a constraint or an objective mentions it, a constraint has the id `(:edit name)` or it is an edit variable. An operation that signals leaves the session as it was.
- **Sessions work on every backend.** A backend without `:sessions` gets the re-solving session: each `update` is a `solve` of `session-problem`. A backend with `:sessions` subclasses `session`, returns a fresh instance from `(backend-session backend problem)`, and implements two generic functions. `(session-change session change)` receives every accepted change as data, when the operation is called: `(:add-variable name)`, `(:remove-variable name)`, `(:add-row id relation terms rhs level weight)` (level NIL for a required row; bounds arrive as rows `(:lower x)` / `(:upper x)` after their variable; a wish is the row `((:edit x) = ((x . 1)) value level weight)`), `(:remove-row id)` and `(:set-rhs id rhs)` for a new value of a wish. `make-session` sends the initial problem the same way. `(session-solve session &key budget)` returns the status and, when `:optimal`, an alist with a value for every variable. The protocol keeps the problem, the wishes and the values, does all the checking and computes the delta. Such a backend must itself declare everything the problem requires, `:strengths` and `:lex` included: the stages are not used inside its sessions.

## Systems

- `optimize-protocol`: the above.
- `optimize-protocol/conformance`: the Rove suite every backend runs on itself, `(optimize-protocol/conformance:run-conformance backend)`, with `reference-backend`, an exponential oracle that enumerates basic solutions, and the generators `random-problem`, `random-soft-problem`, `random-session-script` and `run-session-script`. The reference backend declares neither `:strengths`, `:lex` nor `:sessions`: it reaches them through the stages and the re-solving session.
- `optimize-protocol/tests`: the protocol's own tests plus the conformance suite on `reference-backend`.

## License

MIT, see [LICENSE](LICENSE).
