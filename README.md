# optimize-protocol

Linear and convex quadratic optimisation for [cl-stack](https://github.com/egao1980/cl-stack): problems as data, `solve`, statuses as values, duals, infeasibility cores and certificates anyone can check, behind a CLOS solver protocol (nickname `stack-optimize`). Exact rational arithmetic. No dependencies.

**Status:** 0.14.0 (slices OP0, OP1, the protocol part of OP2, acceptance criteria, the protocol parts of OP3, OP7 and OP8, Track L): linear problems over real, integer and Boolean variables, constraint strengths, `:lex` objectives, sessions, quadratic objectives and squared levels, acceptance criteria, a bridge to SAT, the region of a problem (bounds, entailment, projection), and anytime runs with black-box objectives, moves and seeds. Brief and the full contract: [cl-stack/docs/capabilities/optimize.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/optimize.md). First backend: [`optimize-backend-simplex`](https://github.com/egao1980/optimize-backend-simplex). [Changelog](#changelog).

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

- **A problem is data.** Variables are `name` or `(name :lower l :upper u :kind k)`; they are free unless bounded. Constraints are `(<= e e)`, `(>= e e)`, `(= e e)`, optionally `(:constraint id relation)`. Expressions in constraints are linear: numbers, names, `+`, `-`, `*` with one non-constant factor, `/` by constants (objectives may be quadratic, see [0.3.0](#030-quadratic-objectives-squared-levels)). Floats are read as exact rationals. `problem-form` / `read-problem` round-trip; `problem-rows` and `problem-objective-terms` give the normal form.
- **Statuses are values:** `:optimal`, `:feasible` (since [0.5.0](#050-integer-and-boolean-variables-feasible-the-sat-bridge)), `:infeasible`, `:unbounded`, `:budget`. An infeasible problem is a normal answer.
- **Why not:** `(infeasible-core p)` returns an irreducible set of row ids (constraint ids, and `(:lower x)` / `(:upper x)` for bounds); `(restrict-problem p ids)` is the sub-problem. Since 0.8.0 `(infeasible-core p :budget n)` gives `n` to each solve of the search and counts only what was proven within it: `NIL`, `NIL` also when `p` was not proven infeasible, and a row stays in the core unless the rest was proven infeasible. So the core of a problem with integer variables returns, where a restriction without its bound rows may have no end of search.
- **Certificates** are plain lists: a dual solution for `:optimal`, Farkas multipliers for `:infeasible`, a point and a ray for `:unbounded`. `check-certificate` checks one with a few exact sums, no backend and no search; it returns `T`, or `NIL` and a reason.
- **Conditions:** `optimize-syntax-error` (the offending form and a reason), `optimize-no-backend` and `optimize-unsupported` (restart `use-backend`), `optimize-budget-exceeded` (not an error; restart `store-value` allows further steps, unhandled the answer is a `:budget` solution).
- **Backends** implement `backend-solve` and `backend-capabilities`, and answer with `make-solution`.

## The short form: `with-solution`

Since 0.9.0. States a problem, solves it and binds the answer around a body:

```lisp
(with-solution (((x :lower 0) (y :lower 0) (z :lower 0)) total)
    (:constraints '((<= (+ (* 2 x) y) 8)
                    (<= (+ y z) 7))
     :objective '(:maximize (+ x (* 4 y) (* 3 z))))
  (list x y z total))                      ; => (1/2 7 0 57/2)

;; run-time numbers, an integer variable, and the solution object as S
(let ((stock 7) (price 5))
  (with-solution (((n :kind :integer :lower 0 :upper stock) (y :lower 0)) total s)
      (:constraints `((:constraint cap (<= (+ (* 2 n) y) ,stock)))
       :objective `(:maximize (+ (* ,price n) y)))
    (list n y total (solution-status s)))) ; => (3 1 16 :OPTIMAL)
```

- **First list: what is bound.** The variables, then a name for the objective and a name for the solution object, both optional (`NIL` skips one). A variable is `name` or `(name :lower l :upper u :kind k)`; its bounds are evaluated.
- **Second list: what is solved.** `:constraints` and `:objective` are ordinary arguments in the format of `make-problem`, so backquote puts run-time values in; `:backend` is that of `solve`. For the other keys use `make-problem` and `solve`.
- **A variable without `:lower` is free** and may come out negative, as in `make-problem`. Some libraries assume `>= 0`: write the bound.
- **No values, no body.** An `:infeasible`, `:unbounded` or `:budget` answer signals `optimize-no-values` (reader `optimize-no-values-solution`). The restart `use-value` takes another problem and goes on with its answer. `solve` still returns these statuses as values.
- A `:feasible` answer is bound like an `:optimal` one; `solution-status` tells them apart.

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
- **The answer as a solution.** Since 0.12.0 `(session-solution session)` is the answer of the last `update` as a solution of the problem it solved, without solving again: `check-certificate`, and `answer-facts` and `judge` of the acceptance criteria, look at what the session shows. `NIL` before the first `update`, and after a change until the next one. The duals and the certificate are there when the backend gives them; the re-solving session keeps those of its `solve`.
- **Changes are checked like the problem.** What `make-problem` would refuse in the changed problem is an `optimize-syntax-error`. Other misuse is an `optimize-session-error` with a reason (`:unknown-constraint`, `:unknown-variable`, `:variable-in-use`, `:not-an-edit-variable`, `:already-an-edit-variable`) and the id or name as datum. A change that needs a capability the backend lacks is an `optimize-unsupported`; from a change it offers no `use-backend` restart, because a session keeps its backend. A variable is in use (`:variable-in-use`) while a constraint or an objective mentions it, a constraint has the id `(:edit name)` or it is an edit variable. An operation that signals leaves the session as it was.
- **Sessions work on every backend.** A backend without `:sessions` gets the re-solving session: each `update` is a `solve` of `session-problem`. A backend with `:sessions` subclasses `session`, returns a fresh instance from `(backend-session backend problem)`, and implements two generic functions. `(session-change session change)` receives every accepted change as data, when the operation is called: `(:add-variable name)`, `(:remove-variable name)`, `(:add-row id relation terms rhs level weight)` (level NIL for a required row; bounds arrive as rows `(:lower x)` / `(:upper x)` after their variable; a wish is the row `((:edit x) = ((x . 1)) value level weight)`), `(:remove-row id)` and `(:set-rhs id rhs)` for a new value of a wish. `make-session` sends the initial problem the same way. `(session-solve session &key budget)` returns the status and, when `:optimal`, an alist with a value for every variable. A third value, optional since 0.12.0, is the whole solution (duals, certificate, accuracy) for `session-solution`. The protocol keeps the problem, the wishes and the values, does all the checking and computes the delta. Such a backend must itself declare everything the problem requires, `:strengths` and `:lex` included: the stages are not used inside its sessions.

## 0.3.0: quadratic objectives, squared levels

Everything above is unchanged. 0.3.0 adds quadratic terms to objectives and a second way to total the soft rows of a level.

```lisp
(defvar *nearest*
  (make-problem
   :variables   '(x y)
   :constraints '((:constraint right (<= x 1))
                  (:constraint top   (<= y 1)))
   :objective   '(:minimize (+ (square (- x 3)) (square (- y 2))))))

(problem-requirements *nearest*)       ; => (:LINEAR :QUADRATIC)
(problem-objective-terms *nearest*)
;; => :MINIMIZE, ((X . -6) (Y . -4)), 13, (((X . X) . 1) ((Y . Y) . 1))

(let ((s (solve *nearest* :backend a-backend-with-quadratic)))
  (solution-values s)        ; => ((X . 1) (Y . 1))
  (solution-objective s)     ; => 5
  (solution-duals s)         ; => ((RIGHT . -4) (TOP . -2))
  (check-certificate *nearest* (solution-certificate s)))   ; => T

(defvar *share*
  (make-problem
   :variables   '((left :lower 0) (right :lower 0))
   :constraints '((:constraint total (= (+ left right) 100))
                  (:constraint l (= left 80)  :strength :weak)
                  (:constraint r (= right 60) :strength (:weak 3)))
   :violation   '((:weak :squared))))

(let ((s (solve *share* :backend a-backend-with-quadratic)))
  (solution-values s)                                   ; => ((LEFT . 50) (RIGHT . 50))
  (solution-violations s)                               ; => ((L . 30) (R . 10))
  (problem-violation-totals *share* (solution-values s)))   ; => (0 0 1200)
```

- **The grammar.** An objective's expression is a `q`: a number, a name, `(+ q…)`, `(- q q…)`, `(* q…)`, `(/ q d…)` with constant non-zero divisors, or `(square q)`, of **degree at most 2**. A number has degree 0 and a name degree 1; `+` and `-` have the largest degree of their arguments, `*` the sum, `/` that of what is divided, `square` twice that of its argument. `square` takes exactly one argument and is recognised by its name in any package. The degree is read off the form, before anything cancels: `(* x y (- z z))` is refused although its value is 0. So `(square (- x 3))`, `(* x y)`, `(* (+ x 1) (- y 2))` and `(* 1/2 (square x))` are quadratic expressions, and `(square 3)` is the constant 9. `(expt e n)` and anything of a higher degree is an `optimize-syntax-error` on the innermost offending form.
- **The normal form and `quadratic-form`.** A quadratic expression is `Σ q_xy·x·y + Σ c_x·x + k`. The coefficient of `x·y` is the whole coefficient of that product (`(* x y)` and `(* y x)` are one term, and `(square (+ x y))` has 2 on `x·y`); the coefficient of `x·x` is that of `x²`. There is no factor 1/2. `(quadratic-form q)` returns three values: the quadratic part `(((x . y) . coefficient) …)`, the terms and the constant, zero coefficients dropped. Names are ranked by first occurrence in `q`; a pair has its earlier name first, and the pairs are sorted by the rank of their first name, then of their second. With no quadratic term left it returns `NIL` and the values of `linear-form`: `(quadratic-form '(+ (square (- x 3)) (* x y) 5))` is `(((X . X) . 1) ((X . Y) . 1))`, `((X . -6))`, `14`.
- **Quadratic terms are for objectives.** `linear-form` and each side of a relation, read on its own, refuse an expression whose normal form keeps a quadratic term. One whose quadratic terms cancel is linear: `(<= (- (square x) (* x x) y) 1)` is a row, `(<= (* x y) (* y x))` is not. This is the one place where 0.3.0 accepts what 0.2.0 refused.
- **Objectives.** `problem-objective-stages` gives `(sense terms constant quadratic)` for an objective with quadratic terms and `(sense terms constant)`, as before, for a linear one. `problem-objective-terms` returns a fourth value, the quadratic part, when the first objective has quadratic terms, and three values otherwise. `solution-objective` includes the quadratic part.
- **`:violation` and squared levels.** `make-problem` and `read-problem` take `:violation`: `NIL` or `:absolute` (what 0.2.0 does), `:squared` (every level), or `((level kind) …)` with kind `:absolute` or `:squared`, a level it does not name being `:absolute`. The total of a squared level is the sum of weight times the **square** of the violation over its rows; the violation of a row is what it was. So a squared level spreads its error over its rows (weights `w` leave errors in proportion `1/w` where the rows compete for one quantity), an absolute level puts it on as few rows as it can, and a problem may have both. The violations of the rows of a squared level are the same at every optimal point. `(problem-violation p)` lists `(level . kind)` for every level in force, strongest first. `problem-violations` and `solution-violations` are still the plain amounts; `problem-violation-totals` follows the kind. `problem-form` ends with `:violation V`, as given, when a non-NIL one was given (after `:levels`); `restrict-problem` and sessions keep it.
- **Convexity.** A `:minimize` objective is convex when its quadratic part is positive semidefinite, a `:maximize` objective when it is negative semidefinite; linear objectives and the totals of levels always are. This is decided when the problem is made, exactly, by a symmetric elimination over rationals, on the whole space and not on the feasible region. `(problem-convex-p p)` returns `T`; or `NIL`, the 0-based index of the first objective that is not convex and a direction `((name . d) …)` (no zeros, declaration order) along which its quadratic part has the wrong sign, which anyone can check by one sum. A problem that is not convex is still a problem: it is built, printed and read like any other.
- **Requirements.** `problem-requirements` is `(:linear)`, then `:integer`, `:strengths`, `:lex`, `:quadratic`, `:nonconvex` as they apply. `:quadratic`: an objective has a quadratic term, or a level that has a soft row is squared. `:nonconvex`: an objective is not convex. A problem that 0.2.0 accepts requires what it did. Backends declare the same two keywords among their capabilities.
- **`solve` and `optimize-non-convex`.** A backend without `:quadratic` is refused a problem that requires it with `optimize-unsupported`; nothing is approximated. A problem that requires `:nonconvex`, on a backend that does not declare it, is refused with `optimize-non-convex`: an `optimize-unsupported` whose missing list has `:nonconvex` (with whatever else is missing), and the readers `optimize-non-convex-objective` (the index) and `optimize-non-convex-direction` (the direction), as `problem-convex-p` returns them. Both come before the backend runs and offer `use-backend`. `optimize-non-convex` from `solve` also offers `use-value` with one argument, a problem: `solve` goes on with it in place of the one given, the checks run again, and the answer is a solution of that problem. `make-session` signals the same conditions with `use-backend` only.
- **What the stages need from a backend.** `:strengths` and `:lex` are still never missing. A backend with `:linear` and `:quadratic` answers squared levels, mixed levels and quadratic objectives inside `:lex`, exactly, through the stages: the stage of a squared level and the stage of an objective with quadratic terms require `:quadratic` (and `:linear`, and `:integer` if the problem does), every other stage what it did in 0.2.0. A quadratic stage is held at its optimum by linear rows only, so the stages after it are no harder. A backend with `:strengths` and `:lex` of its own must declare `:quadratic` to be given such a problem as it is, and then honours the kind of every level itself. One case the stages cannot serve: an objective that is not convex and is not the last, on a backend with `:nonconvex` and without `:lex`, is an `optimize-unsupported` with missing `(:lex)`.
- **Duals and certificates: the KKT checks.** For a problem that requires `:quadratic` and neither `:strengths` nor `:lex`, answers carry duals and certificates of the 0.1.0 shapes. With the gradient `g = c + H x` at the point (`H_xx = 2 q_xx`, `H_xy = q_xy`), `check-certificate` accepts an `:optimal` claim when the values satisfy every row (`:infeasible-point`), the dual signs are right (`:dual-sign`), `Σ y_i a_i = g` for every variable (`:stationarity`) and `g · x = Σ y_i b_i` (`:duality-gap`): the KKT conditions, which for a linear objective are the 0.1.0 checks. An `:unbounded` claim also needs a ray with no curvature, `Σ q_xy d_x d_y = 0`, else `:not-improving`. An `:infeasible` claim is unchanged. For a problem that requires `:nonconvex`, `:optimal` and `:unbounded` claims are `:unsupported`; with `:strengths` or `:lex`, as in 0.2.0.
- **Sessions.** `session-problem` has the `:violation` of the initial problem, and a wish follows the kind of its level. The change stream is unchanged; a backend with `:sessions` reads the kinds from the problem given to `backend-session` (`problem-violation`). A backend without `:quadratic` is refused at `make-session` when the problem requires it, and at the change that would make it required (`optimize-unsupported`, no restart, the session as it was); `add-edit-variable` at a squared level is such a change. On a backend with `:quadratic` and without `:sessions` the re-solving session works as it is.

## 0.4.0: acceptance criteria

Everything above is unchanged. 0.4.0 answers one question about the answer of an inexact backend: is it good enough for what the optimization was for. That is not the same as optimal: an answer that misses the optimum can meet the purpose, and one claimed optimal can fail it. `optimize-protocol` gains the accuracy of a solution; the new system `optimize-protocol/acceptance` (package of the same name) turns an answer into interval facts and judges them by criteria written as Datalog rules and a Boolean goal, with [logic-protocol](https://github.com/egao1980/logic-protocol) on [logic-backend-datalog](https://github.com/egao1980/logic-backend-datalog). A caller that never judges loads none of it.

```lisp
(defvar *plan*
  (make-problem
   :variables   '((x :lower 0 :upper 3) (y :lower 0))
   :constraints '((:constraint cap (<= (+ x y) 4))
                  (:constraint mix (<= (+ x (* 3 y)) 9)))
   :objective   '(:maximize (+ (* 3 x) (* 2 y)))))

;; A float backend's answer: x a little over its bound, accuracy stated.
(defvar *answer*
  (make-solution *plan* :optimal :values '((x . 301/100) (y . 1))
                                 :exact-p nil :accuracy 1/100))

(solution-accuracy *answer*)             ; => 1/100

(answer-facts *answer*)                  ; as of 0.5.0: with estimates, the bound and the gaps
;; => ((:STATUS :OPTIMAL) (:ACCURACY 1/100)
;;     (:MEASURED :VALUE X 29799/10000 30401/10000)
;;     (:EXPECTED :VALUE X 3) (:COARSENESS :VALUE X 301/30000)
;;     (:MEASURED :VALUE Y 99/100 101/100) (:NO-ESTIMATE :VALUE Y)
;;     (:MEASURED :ROW CAP 39699/10000 40501/10000)
;;     (:EXPECTED :ROW CAP 4) (:COARSENESS :ROW CAP 401/40000) (:AT-MOST :ROW CAP 4)
;;     (:MEASURED :ROW MIX 59499/10000 60701/10000)
;;     (:EXPECTED :ROW MIX 9) (:COARSENESS :ROW MIX 601/90000) (:AT-MOST :ROW MIX 9)
;;     (:AT-LEAST :VALUE X 0) (:AT-MOST :VALUE X 3) (:AT-LEAST :VALUE Y 0)
;;     (:MEASURED :OBJECTIVE 0 109197/10000 111403/10000) (:NO-ESTIMATE :OBJECTIVE 0)
;;     (:MEASURED :BOUND 0 109197/10000 111403/10000)
;;     (:MEASURED :GAP 0 0 0) (:MEASURED :RELATIVE-GAP 0 0 0))

(let ((j (judge *answer*)))
  (judgement-accepted-p j)                           ; => T
  (judgement-query j '(:crossing ?kind ?subject)))
;; => (((?KIND . :ROW) (?SUBJECT . CAP)) ((?KIND . :VALUE) (?SUBJECT . X)))

;; The purpose as one more fact: "worth at least 12".
(explain-judgement (judge *answer* :facts '((:at-least :objective 0 12))))
;; not accepted: status :optimal, accuracy 1/100
;;   held (:answered)
;;   failed (not (:contradicted))
;;     (:at-least :objective 0 12)
;;     (:measured :objective 0 109197/10000 111403/10000)
;;   held (not (:unsure))
;;   held (not (:coarse))
;;   no estimate, not judged for coarseness: :value y, :objective 0

(judgement-accepted-p (judge *answer* :facts '((:strict :row))))             ; => NIL, cap crosses its limit
(judgement-accepted-p (judge *answer* :facts '((:accuracy-limit 1/1000))))   ; => NIL, too coarse

;; Criteria of the caller's own: rules and a Boolean goal.
(judgement-results
 (judge *answer*
        :criteria (extend-criteria *default-criteria*
                    :rules '((rule (:worth-it) :- (:measured :objective 0 ?lo ?hi) (>= ?lo 10)))
                    :goal  '(and (:answered) (or (:exact) (:worth-it))))))
;; => (((:ANSWERED) . T) ((OR (:EXACT) (:WORTH-IT)) . T))

(accept *answer*)                        ; => *answer*, its judgement
(accept *answer* :accuracy 1/1000)       ; signals OPTIMIZE-NOT-ACCEPTED: CONTINUE, USE-VALUE, USE-BACKEND
```

- **Accuracy.** `make-solution` takes `:accuracy`: the backend's statement of how far a number of its answer may be from the number it stands for, relative to `max(1, |number|)`. A non-negative real (a float is read with `rational`), or NIL, the default, for no statement; anything else is a `type-error`. `(solution-accuracy s)` is 0 for an exact solution whatever was stated, else the accuracy stated as a rational, else NIL, for every status. Nothing else of a solution changes, and `check-certificate` does not read it.
- **Facts.** `(answer-facts solution &key accuracy)` gives ground atoms headed by keywords, in no specified order. The accuracy used is `:accuracy`, else `solution-accuracy`, else `+default-accuracy+` (`1/1000000`); the interval of a number `v` is `[v - a·max(1,|v|), v + a·max(1,|v|)]`, in exact rationals. Always `(:status S)` and `(:accuracy A)`, and `(:exact)` for an exact answer. For an `:optimal` answer also `(:measured :value X LO HI)` per variable, `(:measured :row ID LO HI)` per constraint (the sum of its terms, end by end; a negative coefficient turns the interval; a row without terms measures `[0, 0]`), `(:measured :objective I LO HI)` per objective from 0 (quadratic terms included: `x·x` is the square of the interval, from 0 when it holds 0; `x·y` the least and greatest of the four products of the ends), the limits `(:at-least :value X L)` / `(:at-most :value X U)` per bound and `(:at-least :row ID B)` / `(:at-most :row ID B)` per required constraint (`=` gives both), and `(:soft :row ID)` for a soft constraint, which is measured and has no limit. An answer that is not `:optimal` has no values and so only the first three. The kinds `:value`, `:row`, `:objective` and these relations are the vocabulary, stable from 0.4.0.
- **Criteria.** `(make-criteria &key rules facts (goal '(and)))` makes an immutable `criteria`; `criteria-rules`, `criteria-facts` and `criteria-goal` return what was given; `(extend-criteria criteria &key rules facts goal)` appends rules and facts after its own and replaces the goal when one is given. Rules are logic-protocol rules, `(rule HEAD :- BODY…)`, as data. Facts are added to those of the answer: thresholds and switches. The goal is a Boolean program, `atom | (and goal…) | (or goal…) | (not goal)`, with `and`, `or`, `not` recognised by name in any package; an atom may have variables and holds when something matches it; `(and)` holds, `(or)` does not. Anything else is an `optimize-syntax-error` with the goal as its form. The goal is compiled to Datalog rules, one relation `:criterion-N` per node (those names are the checker's own). A rule or fact that logic-protocol refuses is its own `logic-error`, from `judge`.
- **The default criteria.** `*default-criteria*`: there is an answer (`(:answered)`, the status is `:optimal`), and no measured quantity is **outside** a limit, its whole interval missing it. A quantity whose interval holds its limit is **crossing**, which is good enough; a point on its limit is neither. Two switches are facts: `(:strict KIND)` makes crossing not good enough for that kind, `(:accuracy-limit L)` refuses an answer whose accuracy is coarser than `L`. The goal is `(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse)))`. Optimality is not among them: a caller that wants it states a limit on the objective (`(:at-least :objective 0 B)`), or uses the exact `check-certificate` beside the judgement. 0.5.0 adds a [default limit on the coarseness](#050-integer-and-boolean-variables-feasible-the-sat-bridge) of each quantity.
- **Judging.** `(judge solution &key (criteria *default-criteria*) accuracy facts)` returns an immutable `judgement` and never signals for an answer that is not accepted. `judgement-accepted-p` is T or NIL; `judgement-status` is the solution's status, independent of it; `judgement-solution`, `judgement-criteria`; `judgement-facts` are the base facts, the answer's, the criteria's, then `:facts`; `judgement-results` is `((goal . T|NIL) …)`, one entry per part of a top-level `and` in order, else one entry for the goal; `(judgement-query j pattern)` is logic-protocol's `query` over the facts and everything derived. The judge runs on `logic-protocol:*logic-backend*` (since 0.10.0): load a backend, for example [logic-backend-datalog](https://github.com/egao1980/logic-backend-datalog), which sets it. Without one, `logic-no-backend` with the restart `use-backend`.
- **The explanation.** `(judgement-explanation j)` is the text above; `(explain-judgement j &optional stream)` writes it and returns `j`. A head line, `accepted` or `not accepted`, then `: status S, accuracy A`; one line per result, `held` or `failed` and the goal. Under a failed `(not ATOM)` come the base facts of one proof of the atom, the facts that make the forbidden thing true; under a failed atom a line `no LITERAL` per reason of logic-protocol's why-not (`no (:status :optimal)`); under any other failed goal nothing more. Symbols are printed by name in lower case without a package, keywords with their colon, numbers as rationals.
- **Accepting.** `(accept solution &key criteria accuracy facts)` judges with the keys of `judge` and returns the solution and its judgement when it is accepted. Otherwise it signals `optimize-not-accepted`, an `optimize-error` whose report is the explanation and whose judgement is `optimize-not-accepted-judgement`, with three restarts: `continue` returns the solution and its judgement, which says not accepted; `use-value` with a solution judges that one in its place; `use-backend` with a backend (the protocol's restart and function) solves the solution's problem with `solve` on it and judges that answer. A replacement is judged with the same keys and signalled in its turn when it fails.
- **Conformance.** `(run-conformance backend &key suite)` takes `:exact`, the 0.3.0 suite unchanged, `:accepted`, or `:both`; the default is `:both` for a backend that declares `:exact` and `:accepted` for one that does not. The accepted suite holds a backend to the reference backend's status and, for each `:optimal` answer, to the default criteria with an accuracy no coarser than `1/1000` and an objective interval that holds the reference optimum. Problems with strengths and `:lex`, sessions, duals, certificates, cores and budgets stay exact-only in 0.4.0.

## 0.5.0: integer and Boolean variables, `:feasible`, the SAT bridge

Everything above is unchanged unless this section says so. 0.5.0 adds integer and Boolean variables to every part of the protocol, a status and a bound for an answer that is not proven optimal, and the system `optimize-protocol/sat`, a bridge to [sat-protocol](https://github.com/egao1980/sat-protocol) both ways.

```lisp
(defvar *load*
  (make-problem
   :variables   '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
   :constraints '((:constraint weight (<= (+ (* 2 a) (* 3 b) c) 5)))
   :objective   '(:maximize (+ (* 5 a) (* 4 b) (* 3 c)))))

(problem-requirements *load*)            ; => (:LINEAR :INTEGER)
(problem-integer-variables *load*)       ; => (A B C)

(let ((s (solve *load* :backend a-backend-with-integer)))
  (solution-status s)                    ; => :OPTIMAL
  (solution-values s)                    ; => ((A . 1) (B . 1) (C . 0))
  (solution-bound s)                     ; => 9, the objective: proven
  (solution-certificate s))              ; => (:FEASIBLE :VALUES ((A . 1) (B . 1) (C . 0)))

;; What a backend answers when its budget ends with an answer in hand.
(defvar *found*
  (make-solution *load* :feasible :values '((a . 1) (b . 0) (c . 1)) :bound 32/3))

(solution-objective *found*)             ; => 8
(solution-gap *found*)                   ; => 8/3
(check-certificate *load* (solution-certificate *found*))                    ; => T
(check-certificate *load* '(:feasible :values ((a . 1/2) (b . 0) (c . 1))))  ; => NIL, :NOT-INTEGRAL

;; Is it good enough? By default, yes. For a purpose that needs a gap of at most 1, no.
(judgement-accepted-p (judge *found*))   ; => T
(explain-judgement (judge *found* :facts '((:at-most :gap 0 1))))
;; not accepted: status :feasible, accuracy 0
;;   held (:answered)
;;   failed (not (:contradicted))
;;     (:at-most :gap 0 1)
;;     (:measured :gap 0 8/3 8/3)
;;   held (not (:unsure))
;;   held (not (:coarse))
```

- **The grammar.** `:kind` is `:real`, `:integer` or `:boolean`. A Boolean is an integer variable whose bounds are met with `[0, 1]`: `variable-lower` is at least 0, `variable-upper` at most 1, and `problem-rows` has both bound rows. `(b :kind :boolean :lower 2)` has an empty range, which is an infeasible problem and not a syntax error. The forms are kept as given. A problem with an `:integer` or `:boolean` variable requires `:integer`; there is no `:boolean` capability.
- **Integral points.** `(problem-integer-variables p)` lists both kinds in declaration order. `(problem-integral-p p values)` returns `T`, or `NIL` and the first integer variable whose value is not an integer; `2.0d0` is one. `problem-satisfied-p` still reads rows and bounds only.
- **`restrict-problem` keeps the kind.** A Boolean in a restriction still has its two range rows, whatever the ids name; a bound of its own is kept only when its row id is named. So a core of a problem of Booleans never names a row that only states the range. An `:integer` variable without its bound rows is unbounded.
- **`:feasible`.** A point that satisfies the required rows, the bounds and integrality, the best the backend found, not proven optimal. `:optimal` still means proven. A `:feasible` solution has values, an objective and violations, and no duals. When a budget runs out unhandled and the backend holds such a point the answer is `:feasible`; without one it is `:budget`, as before.
- **The bound.** `make-solution` takes `:bound`, a real (a float is read with `rational`) or NIL, for any status: the best proven bound on the optimal objective, in the problem's sense. It is the backend's word and is not checked. `solution-bound` reads it; it is NIL for a problem without an objective, with a `:lex` objective or with a soft row, and the objective for an `:optimal` answer whose backend gave none. `solution-gap` is `|objective - bound|`, or NIL. No solver option takes a gap tolerance: how large a gap is good enough is the caller's purpose, stated as acceptance criteria.
- **Certificates.** The claim `(:feasible :values ((name . v) …))` says that the values are a point of the problem, and nothing about optimality. `check-certificate` checks it for any problem, with the reasons `:infeasible-point` and `:not-integral`. Problems with integer variables are no longer `:unsupported`: an `:optimal` or `:unbounded` claim needs an integral point (`:not-integral`) and is then checked on the relaxation, which is a full proof; Farkas multipliers of the relaxation prove the integer problem infeasible. An optimum or an infeasibility found by search has no such proof: `make-solution` without `:duals` gives an integer optimum the `:feasible` certificate, and an `:infeasible` answer has none.
- **Stages and sessions.** Strengths, `:lex` and sessions take integer variables on any backend with `:integer`. A stage that answers `:feasible` ends the solve with `:feasible`, that stage's values and no bound. `update` treats `:feasible` like `:optimal`: the values become the session's. The change stream says `(:add-variable name kind)` for a variable that is not `:real`, and `(:add-variable name)` as before for one that is. A method of `session-change` must not signal: a backend records a change it cannot serve and says so from `session-solve`.
- **Acceptance.** Four new kinds of facts. `(:measured :integrality X LO HI)`, the distance of the value of an integer variable from the nearest integer, with the limit `(:at-most :integrality X 0)`: a float near an integer crosses it, which is good enough unless `(:strict :integrality)`; one that is far is outside. `(:measured :bound 0 LO HI)` for any status with a bound. `(:measured :gap 0 LO HI)` and `(:measured :relative-gap 0 LO HI)`, the gap over `max(1, |objective|)`, for an answer with values and a bound; `[0, 0]` for an `:optimal` one, by its status. These three have no limit of their own. `*default-criteria*` gains the rule `(rule (:answered) :- (:status :feasible))`. A limit on a quantity that was not measured contradicts nothing, so an answer without a bound passes `(:at-most :gap 0 1)`; a purpose that needs the measurement adds `(:measured :gap 0 ?lo ?hi)` to its goal, and one that needs a proof adds `(:status :optimal)`.
- **The accuracy of a staged solution.** A solution built by stages (strengths, `:lex`) states the coarsest `solution-accuracy` of the stage answers it was built from, the one that ended the solve included, for every status. An exact stage answer counts as 0; when an inexact one stated none, the solution states none.
- **Coarseness is relative to an estimate.** For an answer with values, each measured `:value`, `:row` and `:objective` has either `(:expected KIND SUBJECT E)`, the size to expect of it, with `(:coarseness KIND SUBJECT R)`, the half-width of its interval over `E`; or `(:no-estimate KIND SUBJECT)`. The problem gives the estimate: of a value the larger absolute bound, when it has both; of a row the absolute right-hand side; of an objective the larger absolute end of its range over the box of the bounds, when every variable it mentions has both (its constant when it mentions none). An estimate of 0 is no estimate. The other kinds are not judged for coarseness.
- **Stated estimates.** `(:expected :objective 0 12)` among the `:facts` of `judge` and `accept`, or among the facts of the criteria, replaces the derived estimate of that quantity, and its coarseness is computed from it; of two stated for one quantity both are applied. So `judgement-facts` is the answer's facts less those replaced, the criteria's, `:facts`, then the coarseness of each stated estimate. An estimate that is not a positive real is an `optimize-syntax-error` with the fact as its form, from `judge` and `accept`. One for a quantity that was not measured, or of another kind, is only a fact.
- **The default limit.** `*default-criteria*` has the fact `(:coarseness-limit 1)`, from `+default-coarseness-limit+`, and two more rules: a quantity whose coarseness exceeds a limit is `(:wide KIND SUBJECT)`, and an answer with a wide quantity is `(:coarse)`. An interval whose half-width exceeds the expected size of the quantity says nothing about it. `(:coarseness-limit 1/100)` among the facts is stricter; every limit applies, so a looser one needs criteria of its own. `(:accuracy-limit L)` works as before.
- **Quantities without an estimate** are not judged for coarseness, and the last line of the explanation names them, whether the answer is accepted or not. There is no such line when every measured quantity has an estimate or the answer has no values.

```lisp
;; A float backend's answer that says nothing: its stated accuracy is 110000.
(defvar *blend*
  (make-problem
   :variables   '((x :lower 0) (y :lower 0) (z :lower 0 :upper 1/2))
   :constraints '((:constraint edge  (<= (+ x (* 2 y)) 4))
                  (:constraint level (= (+ x y z) 7/2)))
   :objective   '(:minimize (+ (square (- x 1)) (square y) (square z)))))

(defvar *rough*
  (make-solution *blend* :optimal
                 :values '((x . 214/125) (y . -293/1000) (z . -1577/500))
                 :exact-p nil :accuracy 110000))

(explain-judgement (judge *rough*))
;; not accepted: status :optimal, accuracy 110000
;;   held (:answered)
;;   held (not (:contradicted))
;;   held (not (:unsure))
;;   failed (not (:coarse))
;;     (:coarseness :row edge 102080)
;;     (:coarseness-limit 1)
;;     (:expected :row edge 4)
;;     (:measured :row edge -204159437/500 204160563/500)
;;   no estimate, not judged for coarseness: :value x, :value y, :objective 0

(judgement-query (judge *rough*) '(:wide ?kind ?subject))
;; => (((?KIND . :ROW) (?SUBJECT . EDGE)) ((?KIND . :ROW) (?SUBJECT . LEVEL))
;;     ((?KIND . :VALUE) (?SUBJECT . Z)))
```

### The bridge: `optimize-protocol/sat`

```lisp
(asdf:load-system "optimize-protocol/sat")   ; chooses no default backend
(use-package :optimize-protocol/sat)

;; A 0-1 problem answered by sat-protocol.
(defvar *bridge* (make-instance 'sat-bridge-backend))

(solution-values (solve *load* :backend *bridge*))   ; => ((A . 1) (B . 1) (C . 0))

(infeasible-core
 (make-problem :variables   '((a :kind :boolean) (b :kind :boolean))
               :constraints '((:constraint both (>= (+ a b) 2))
                              (:constraint one  (<= (+ a b) 1))
                              (:constraint some (>= (+ a b) 1))))
 :backend *bridge*)                                  ; => (BOTH ONE), T

;; And back: a pseudo-Boolean MINIMIZE as a 0-1 problem.
(let ((x (sat-protocol:sat-var 'x))
      (y (sat-protocol:sat-var 'y)))
  (problem-form
   (pseudo-boolean-problem (sat-protocol:sat-and (sat-protocol:sat-or x y)
                                                 (sat-protocol:sat-not x))
                           (list (cons 2 x) (cons 3 y)))))
;; => (:PROBLEM :VARIABLES ((X :KIND :BOOLEAN) (Y :KIND :BOOLEAN))
;;              :CONSTRAINTS ((>= (+ X Y) 1) (>= (- 1 X) 1))
;;              :OBJECTIVE (:MINIMIZE (+ (* 2 X) (* 3 Y))))
```

- **A backend for 0-1 problems.** Every variable is `:boolean`, or `:integer` with both bounds inside `[0, 1]`; coefficients are any rationals. It declares `(:linear :integer :exact :lex :core)`. Another variable is an `optimize-not-zero-one`, an `optimize-unsupported` with `optimize-not-zero-one-variable` and `optimize-not-zero-one-reason`; from `solve` it offers `use-backend`. Soft rows are refused, because the stages add error variables, which are not 0-1. `:sat-backend` is the sat-protocol backend that searches (a fresh `cdcl-backend` by default), `:strategy` the strategy of sat-protocol's `minimize`.
- **Answers.** A proven model is `:optimal`, with the `:feasible` certificate and no duals; UNSAT is `:infeasible` without a certificate. `:budget` counts SAT decisions. Out of budget with a model the answer is `:feasible`, with the objective's best value over the box, rows ignored, as its bound. `store-value n` allows `n` more decisions: a new `minimize` runs with the whole allowance and the best model as its hint, so the work is not shared.
- **Limit:** a weighted row with a weighted objective is slow beyond about 30 Booleans; use branch and bound there ([below](#when-to-use-branch-and-bound-instead)).
- **Cores** are sat-protocol's `unsat-core`, for problems whose variables are all `:boolean`; with an `:integer` variable `optimize-not-zero-one` is signalled, because its range is rows that a core may need.
- **The mapping as data.** `(problem-pseudo-boolean p)` has the readers `pseudo-boolean-formula`, `pseudo-boolean-named` (a formula per row, by row id) and `pseudo-boolean-objective`; `pseudo-boolean-values` maps a model to values and `pseudo-boolean-cost` a SAT cost to the objective, exactly.
- **And back.** `pseudo-boolean-problem` takes constants, literals, clauses, at-most nodes over literals and conjunctions of those, and an objective `((weight . literal) …)` with positive integer weights; its objective is the SAT cost. Anything else is an `optimize-syntax-error`.

#### When to use branch and bound instead

A weighted row together with a weighted objective (a knapsack) belongs to branch and bound beyond about 30 Booleans. The bridge's time to the proof grows about tenfold per five items. Nothing stops or warns you: the call just runs.

```lisp
(asdf:load-system "optimize-backend-simplex")

(defun knapsack (n)
  (loop for i from 1 to n
        for item = (intern (format nil "ITEM-~D" i))
        for weight = (+ 10 (mod (* 17 i) 40))
        collect `(,item :kind :boolean) into variables
        collect `(* ,weight ,item) into weights
        collect `(* ,(+ weight (mod (* 7 i) 15)) ,item) into worths
        sum weight into total
        finally (return (make-problem :variables variables
                                      :constraints `((<= (+ ,@weights) ,(floor total 2)))
                                      :objective `(:maximize (+ ,@worths))))))

;; Branch and bound: name the backend in the call.
(solve (knapsack 30) :backend (make-instance 'optimize-backend-simplex:simplex-backend))
;; => :OPTIMAL, objective 629, in 6 ms

;; The bridge with a budget of SAT decisions: the best point so far.
(solve (knapsack 30) :backend *bridge* :budget 20000)
;; => :FEASIBLE, objective 614, in 0.8 s
```

Seconds to the proof for this problem:

| items | the bridge | branch and bound |
|---|---|---|
| 20 | 0.05 | 0.001 |
| 25 | 0.92 | 0.013 |
| 30 | 23.9 | 0.006 |
| 35 | not run | 0.27 |
| 40 | not run | 0.75 |

One run each on an Apple M4 (macOS 27.2.1, arm64), SBCL 2.6.11, optimize-protocol 0.10.0, optimize-backend-simplex 0.4.0, sat-protocol 0.8.0, sat-backend-cdcl 0.5.1. On another knapsack of 35 items the bridge had no proof after 90 seconds.

- With `:budget n` an answer that is not proven is `:feasible`, with the best point found, or `:budget` when there is none yet.
- The limit is about this shape, not about size. Assignments and set covers of 16 to 20 Booleans take the bridge milliseconds, and it was faster than branch and bound on the larger set cover ([times](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/optimize.md)).

## 0.6.0: the region of a problem: `implied-bounds`, `entails-p`, `project`

Three questions about the **region** of a problem, the set of points its required rows and bounds allow, every variable read as real. The objective, the levels and the soft rows have no part in it.

```lisp
(defvar *kite*
  (make-problem :variables   '((x :lower 0) (y :lower 0))
                :constraints '((:constraint c1 (<= (+ x y) 4))
                               (:constraint c2 (<= (- x y) 2)))))

;; Which values does an expression take on the region?
(implied-bounds *kite* 'x)              ; => 0, 3, :BOUNDS
(implied-bounds *kite* '(- y x))        ; => -2, 4, :BOUNDS

;; Does a constraint hold everywhere on it? With evidence a checker reads.
(entails-p *kite* '(<= x 3))
;; => T, (:ENTAILED :AT-MOST ((C1 . 1/2) (C2 . 1/2))), T
(entails-p *kite* '(<= x 5/2))
;; => NIL, (:NOT-ENTAILED :VALUES ((X . 3) (Y . 1))), T
(check-entailment *kite* '(<= x 3) '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))   ; => T
(check-entailment *kite* '(<= x 5/2) '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2)))) ; => NIL, :TOO-WEAK

;; What does it say about some of its variables alone? One canonical problem.
(problem-form (project *kite* '(x)))
;; => (:PROBLEM :VARIABLES ((X :LOWER 0 :UPPER 3)) :CONSTRAINTS NIL :OBJECTIVE NIL)
(problem-form (project *kite* '(x y)))
;; => (:PROBLEM :VARIABLES ((X :LOWER 0) (Y :LOWER 0))
;;              :CONSTRAINTS ((<= (+ (* 1 X) (* -1 Y)) 2) (<= (+ (* 1 X) (* 1 Y)) 4))
;;              :OBJECTIVE NIL)
```

- **Exact or not at all.** There is no tolerance anywhere in these operations. The backend is chosen as `solve` chooses it and must declare `:linear` and `:exact`; a float backend is refused with `optimize-unsupported`, missing `(:exact)`, and `use-backend`. `:integer` is never needed: the backend is only given regions. Arguments are read first, so a syntax error comes before any backend is looked for.
- **The region.** `(problem-region p)` is the region as a problem: the variables in order (a `:real` variable as given; any other as its name, or `(name :lower L :upper U)` with the bounds it has, a Boolean as `(b :lower 0 :upper 1)`), the required constraints with their ids, no levels and no objective. Its `problem-rows` are those of `p`.
- **Bounds.** `(implied-bounds p expression &key backend budget)` returns the least and the greatest value of a linear expression on the region, as rationals, and `:bounds`. A side without a bound is `NIL`. An empty region is `NIL`, `NIL`, `:infeasible`.
- **Entailment.** `(entails-p p constraint &key backend budget)` takes a relation or `(:constraint id relation)`; nothing may follow the relation. Three values: the answer, the evidence, and whether the question was decided (`NIL`, `NIL`, `NIL` when the budget ran out). An empty region entails everything.
- **Evidence** is given by a backend that declares `:duals` and `:certificate`, and is `NIL` otherwise. `M` is `((row-id . number) …)` over the ids of `problem-rows`:

  | Answer | Evidence | What it claims |
  |---|---|---|
  | true, `(<= a b)` | `(:entailed :at-most M)` | the rows times their multipliers add up to the constraint, written with its variables on the left and its constant on the right, with a right-hand side at least as tight |
  | true, `(>= a b)` | `(:entailed :at-least M)` | the same for `>=` |
  | true, `(= a b)` | `(:entailed :at-most M :at-least M')` | both |
  | true, the region is empty | `(:infeasible :multipliers M)` | the rows contradict each other; it is the certificate of `solve`, and `check-certificate` accepts it too |
  | false | `(:not-entailed :values ((name . number) …))` | a point of the region where the constraint does not hold |

  Signs are those of the duals: for `:at-most` a multiplier is `>= 0` on a `<=` row and `<= 0` on a `>=` row, for `:at-least` the opposite, either sign on an `=` row. `(check-entailment p constraint evidence)` checks evidence with rational sums over `problem-rows`, no backend and no search: `T`, or `NIL` and the first reason of `:malformed`, `:dual-sign`, `:not-a-contradiction`, `:not-a-combination`, `:too-weak`, `:infeasible-point`, `:not-violated`. The default method gives the duals of the maximisation (`:at-most`) or minimisation (`:at-least`) of the constraint's left side minus its right side; a backend's own method may give any evidence the checker accepts.
- **Projection.** `(project p variables &key backend budget)` returns a problem over `variables` (declared names, any order, each once; the empty list is allowed) whose region is exactly the values of those variables for which the others can be chosen, and `:projected`. The result is in **one canonical form**, so two problems over the same variables in the same order have the same projection exactly when `problem-form` of the two results is `equal`:
  1. the affine hull first: every equality that holds, written or not, in reduced row echelon form over the kept variables in declaration order, `(= (+ (* 1 xp) (* c xj) …) f)`; a pivot alone is a fixed variable, `(xp :lower f :upper f)`;
  2. then the inequalities over the free variables: exactly the rows that are needed, each once, as coprime integers, `(<= (+ (* c v) …) b)`, in ascending order of their coefficient vectors;
  3. a row with one variable is a bound of that variable, not a constraint;
  4. constraints are bare relations, every term `(* c v)` in declaration order;
  5. a variable is its name or `(name [:lower L] [:upper U] [:kind K])`;
  6. an empty region has one projection, status `:infeasible`: the kept variables without bounds and the constraint `(<= 0 -1)`. A region with a point projected onto no variable is the problem with no variable and no constraint.

  There is no provenance in a projection: why a row of it holds is a question for `entails-p` on the original problem.
- **Budget.** `budget` is `NIL` or a non-negative integer. Each solve an operation runs is given it as it is, and a solve that answers `:budget` ends the operation with its `:budget` answer (`NIL NIL :budget`, `NIL NIL NIL`, `NIL :budget`). The elimination of `project` also keeps one count, over the operation, of the rows it makes by pairing a row that bounds an eliminated variable from below with one that bounds it from above (p·q rows for p and q such rows); a variable taken out through an equality counts nothing. Before the row that would pass the budget it signals `optimize-budget-exceeded` with the caller's budget; `(store-value n)` allows `n` more rows. It is not an error. With no budget nothing stops a projection. A budget bounds the rows the elimination makes and each solve separately, not the number of solves: with the default bounds method `project` runs two solves for each row it checks. A backend that answers `:feasible` to one of these solves has not decided it: the operation returns its `:budget` answer and nothing is signalled. Between two eliminations the rows that follow from the others are removed when their number has grown, so the count is of the rows made from what is left.
- **With integer or Boolean variables** the region is the relaxation, and it contains every integer point. Bounds are outer bounds; an entailment that is true holds for every integer point, one that is false may still hold for all of them (the counterexample need not be integral); a projection contains the projection of the integer points and may be larger. A kept variable keeps its kind: `(b :lower 1/3 :upper 1 :kind :boolean)`. `problem-integer-variables` tells which case a caller is in.
- **Backends** get all three through default methods of `backend-implied-bounds`, `backend-entails-p` and `backend-project`, built on `backend-solve`; each is given the region. A backend with methods of its own declares `:bounds` (bounds and entailment) or `:project`; the capabilities are information and are required by nothing. The default projection is the protocol's elimination and asks its questions through `backend-implied-bounds` only, so a backend with `:bounds` serves it.

## 0.7.0: anytime runs, black-box objectives, moves, seeds

A search that proves nothing still answers honestly: a point the protocol checked, `:feasible`, a bound when someone has one, and why it stopped. A **run** is a search that can be continued. The examples use `walker`, the small random-walk backend of [The backend's side](#the-backends-side) below.

```lisp
(defvar *pack*
  (make-problem :variables   '((x :kind :integer :lower 0 :upper 5)
                               (y :kind :integer :lower 0 :upper 5))
                :constraints '((:constraint cap (<= (+ x y) 5)))
                :objective   '(:maximize (+ (* 3 x) (* 2 y)))))

(let ((run (make-run *pack* :backend (make-instance 'walker) :seed 7)))
  (advance run :budget 5)     ; => :FEASIBLE ((X . 2) (Y . 0)), objective 6; :BUDGET
  (advance run :budget 50)    ; => :FEASIBLE ((X . 5) (Y . 0)), objective 15; :BUDGET
  (run-steps run)             ; => 55
  (run-improvements run))     ; => 8
```

- **A run.** `(make-run problem &key backend seed hint bound moves on-improve until)` searches nothing. `(advance run &key budget timeout until)` continues the search and returns the answer as it stands and the reason. `run-solution`, `run-reason`, `run-steps`, `run-improvements`, `run-problem`, `run-backend`, `run-seed` and `run-bound` read it. With no incumbent the answer is a `:budget` solution, never an infeasible point; `(run-nearest run)` then gives the point the search is at and the ids of the rows it breaks.
- **The reasons**, the first that applies: `:stopped` (an observer invoked `stop-run`), `:accepted` (`until` held for the answer), `:timeout`, `:finished` (the backend has nothing more to do; every later advance says so at once), `:budget`. `run-reason` is `NIL` after an advance that was left by an error or a throw. A timeout is a non-negative finite real, in seconds of `*run-clock*`; `:timeout 0` returns at once. The clock may give any finite real (a float is read with `rational`); anything else is a `type-error` with the value.
- **`solve`** takes the same keys (`timeout seed hint bound moves on-improve until`) and is `make-run`, one `advance`, `run-solution`. Without them, on a backend that does not declare `:anytime`, it is the `solve` of 0.6.0.
- **Any backend has a run.** A backend without `:anytime` gets the one-shot run: one step is one solve, the answer finishes it, and seed, hint and moves have no effect.

  ```lisp
  (let ((run (make-run *pack* :backend (make-instance 'optimize-protocol/conformance:reference-backend))))
    (advance run))            ; => :OPTIMAL ((X . 5) (Y . 0)); :FINISHED
  ```
- **No end is an error.** An advance of an `:anytime` run with no budget, no timeout, no `until` and no `on-improve` signals `optimize-unlimited-run`; the restart `store-value` gives it a budget.

### An observer that stops

`on-improve` is called with each new incumbent. `until` is a test of the answer, asked after it, and also when a tighter bound alone changed the answer. While either runs the restart `stop-run` is there: it stops the advance that called the observer, the innermost one.

```lisp
(let* ((seen '())
       (run (make-run *pack* :backend (make-instance 'walker) :seed 7
                             :on-improve (lambda (s)
                                           (push (solution-objective s) seen)
                                           (when (>= (solution-objective s) 10)
                                             (stop-run))))))
  (advance run)               ; => objective 10; :STOPPED
  (reverse seen))             ; => (0 3 6 8 10)

(let ((run (make-run *pack* :backend (make-instance 'walker) :seed 7
                            :until (lambda (s) (>= (solution-objective s) 10)))))
  (advance run))              ; => objective 10; :ACCEPTED
```

An error of the observer passes through after the incumbent was recorded, and the run stays usable.

### A black-box objective

`(:function f (name…))` is the whole objective: `f`, a symbol or a function, applied to the values of the names. Its value is read with `rational`.

```lisp
(defun bowl (x y) (+ (expt (- x 3) 2) (expt (- y 1) 2)))

(defvar *bowl*
  (make-problem :variables   '((x :kind :integer :lower 0 :upper 5)
                               (y :kind :integer :lower 0 :upper 5))
                :constraints '((:constraint cap (<= (+ x y) 5)))
                :objective   '(:minimize (:function bowl (x y)))))

(problem-requirements *bowl*)                             ; => (:LINEAR :INTEGER :BLACK-BOX)
(problem-objective-function *bowl*)                       ; => BOWL, (X Y)
(problem-objective-value *bowl* '((x . 0) (y . 0)))       ; => 10
(solve *bowl* :backend (make-instance 'walker) :seed 1 :budget 200)
;; => :FEASIBLE ((X . 3) (Y . 1)), objective 0
(solve *bowl* :backend (make-instance 'optimize-protocol/conformance:reference-backend))
;; optimize-unsupported, missing (:BLACK-BOX)
```

- It does not nest in an expression, is not a stage of `(:lex …)`, and does not go with soft constraints: each is an `optimize-syntax-error`.
- `problem-objective-value` is the one evaluator of every objective, and what `solution-objective` reports. A value that is not a finite real (not a number, a complex one, an infinity, a NaN) is an `optimize-black-box-error` (`-form`, `-value`); what `f` signals passes through.
- `problem-objective-terms` returns the form `(:function f (name…))` in place of the terms: a backend that declares `:black-box` must look.
- Optimality of a black box has no certificate. `check-certificate` answers `NIL`, `:unsupported` to an `:optimal` or `:unbounded` claim; a point is checked as ever.

### A seed

A run is deterministic in its seed: the same seed, the same answer after the same steps. The generator is SplitMix64, exact integers and rationals, no floats and no `cl:random`.

```lisp
(solve *pack* :backend (make-instance 'walker) :seed 3 :budget 10)   ; => ((X . 1) (Y . 2)), objective 7
(solve *pack* :backend (make-instance 'walker) :seed 3 :budget 10)   ; => the same
(solve *pack* :backend (make-instance 'walker) :seed 4 :budget 10)   ; => ((X . 2) (Y . 2)), objective 10

(let ((r (make-random-source 0)))
  (list (random-integer r 6) (random-integer r 6) (random-fraction r)))
;; => (5 2 487617019471545679/18446744073709551616)
```

`(copy-random-source source)` continues from the same state independently. No seed is the seed 0.

### A hint

A hint is a start, not a constraint: a solution, or pairs over some of the variables, which need not be a point of the problem. Its numbers are finite reals; an infinity or a NaN is an `optimize-syntax-error`.

```lisp
(solve *pack* :backend (make-instance 'walker) :hint '((x . 4)) :budget 1)   ; => ((X . 4) (Y . 0)), objective 12
(solve *pack* :backend (make-instance 'walker) :budget 1)                    ; => ((X . 0) (Y . 0)), objective 0
```

### Moves

A move is data: `(:set name number)`, `(:step name number)`, `(:swap name name)`, `(:moves move…)`. `apply-move` returns a fresh point and checks the move, not the point. A **source** of moves is one of `:flip`, `:step`, `:swap`, `:nudge`, a function of `(problem values random)`, or an object with a `propose-move` method.

```lisp
(default-moves *pack*)                                                  ; => (:STEP)
(apply-move *pack* '((x . 2) (y . 3)) '(:moves (:step x 1) (:step y -1)))   ; => ((X . 3) (Y . 2))
(propose-move :step *pack* '((x . 2) (y . 3)) (make-random-source 0))   ; => (:STEP Y 1)

;; the application's own neighbourhood: trade a y for an x
(solve *pack* :backend (make-instance 'walker) :seed 1 :budget 30
              :moves (list :step
                           (lambda (problem values random)
                             (declare (ignore problem values random))
                             '(:moves (:step x 1) (:step y -1)))))
;; => ((X . 4) (Y . 0)), objective 12
```

`:moves` needs a backend that declares `:moves`; another is refused with `optimize-unsupported`, missing `(:moves)`. The draws of the built-in sources are pinned by the contract, so a seed means the same on every implementation. A built-in source reads its name, then the problem and the random source, then the point (every variable), all before it draws: an error leaves the random source as it was. The number of a move is a finite real.

### Good enough, with a bound

A bound the caller knows (from an exact relaxation, from `implied-bounds`) goes in as `:bound`; the answer carries it and `solution-gap` measures against it. The bound of a run only tightens. `optimize-protocol/acceptance` makes "good enough" the stop condition, as criteria and facts, not as a tolerance:

```lisp
(let ((run (make-run *pack* :backend (make-instance 'walker) :seed 7 :bound 15)))
  (advance-until-accepted run :criteria *bounded-criteria*
                              :facts '((:at-most :relative-gap 0 1/10))))
;; => :FEASIBLE ((X . 4) (Y . 1)), objective 14, bound 15
;;    its judgement, accepted
;;    :ACCEPTED

;; without a bound the bounded criteria take no unproven answer, and say why
(let ((run (make-run *pack* :backend (make-instance 'walker) :seed 7)))
  (judgement-explanation
   (nth-value 1 (advance-until-accepted run :criteria *bounded-criteria* :budget 50))))
;; not accepted: status :feasible, accuracy 0
;;   held (:answered)
;;   held (not (:contradicted))
;;   held (not (:unsure))
;;   held (not (:coarse))
;;   failed (:bounded)
;;     no (:measured :gap 0 ?lo ?hi)
;;     no (:status :optimal)
```

- **A bound is a claim about the optimum**, so an exact incumbent that is strictly better than the bound of its run refutes it. The incumbent is recorded, the run loses the bound, and `optimize-refuted-bound` (`-bound`, `-objective`, `-run`) is signalled before the observers are told, with the restarts `continue` (go on without a bound) and `use-value` (another bound). Left by the error, the run stays usable, with no bound: the bounded criteria do not take its answers.

  ```lisp
  (let ((run (make-run *pack* :backend (make-instance 'walker) :seed 7 :bound 5)))
    (handler-case (advance run :budget 50)
      (optimize-refuted-bound (c)
        (list (optimize-refuted-bound-bound c)
              (optimize-refuted-bound-objective c))))   ; => (5 6)
    (run-bound run)                                      ; => NIL
    (advance run :budget 50))   ; => :FEASIBLE ((X . 5) (Y . 0)), objective 15, no bound; :BUDGET

  (let ((run (make-run *pack* :backend (make-instance 'walker) :seed 7 :bound 5)))
    (handler-bind ((optimize-refuted-bound (lambda (c) (use-value 15 c))))
      (advance run :budget 50)))   ; => :FEASIBLE ((X . 5) (Y . 0)), objective 15, bound 15
  ```

  An inexact incumbent is not compared, and neither is a proven one-shot answer. `solution-with-bound` compares the solution it is given in the same way (since 0.7.1). `make-solution … :bound` compares nothing: there the bound is the caller's word.
- `(run-bound run)` is the bound of the answer as it stands: `NIL` for a problem whose answers have none (no objective, `(:lex …)`, a soft row).
- `(acceptance-test &key criteria accuracy facts)` is a function of a solution for any `until`: true when `judge` with the same keys accepts it. What `judge` would refuse whatever the solution (an accuracy that is not a non-negative real, facts that are not a list or that logic-protocol refuses, an estimate that is not positive) is signalled when the test is made.
- `(advance-until-accepted run &key criteria accuracy facts budget timeout)` advances with that test and returns the answer, its judgement and the reason; the judgement is of the answer as it stands, so it may say not accepted. The test is made before the run is advanced.
- **The default accepts the first feasible answer.** Both functions default to `*default-criteria*`, which ask for an answer, not for a good one: the run stops at its first incumbent, however far from the optimum. When the purpose is about the distance to a proven bound, pass the stricter `:criteria *bounded-criteria*`.
- `*bounded-criteria*` is `*default-criteria*` and `(:bounded)`, with two rules: the gap was measured, `(rule (:bounded) :- (:measured :gap 0 ?lo ?hi))`, or the answer is proven, `(rule (:bounded) :- (:status :optimal))` (since 0.7.1). By the second a proven optimum of a problem with a `:lex` objective, a soft row or no objective, which has no bound and so no gap, is accepted. Under the default criteria a limit on a gap that was not measured contradicts nothing.
- `(solution-proven-p s)` is true for `:optimal`, `:infeasible` and `:unbounded`. `(solution-with-bound s bound)` is an unproven answer with another bound; a proven solution is returned as it is (the bound of a proven optimum is its objective). An exact unproven solution with values that is strictly better than the bound refutes it: `optimize-refuted-bound` is signalled as in a run, its `-run` is `NIL`, and the restarts are `use-value` (another bound, compared in its turn) and `continue` (the solution with no bound).
- Of a black-box objective `answer-facts` gives `(:measured :objective 0 lo hi)` and `(:no-estimate :objective 0)`; state `(:expected :objective 0 e)` to have it judged for coarseness.

### The backend's side

A backend that declares `:anytime` returns from `backend-run` an instance of its own subclass of `anytime-run`, and continues it in `run-advance`. All of `walker`:

```lisp
(defclass walker () ())

(defmethod backend-capabilities ((backend walker))
  '(:linear :integer :black-box :anytime :moves))

(defclass walk (anytime-run)
  ((point :initarg :point :accessor walk-point)
   (random :initarg :random :reader walk-random)
   (moves :initarg :moves :reader walk-moves)
   (taken :initform 0 :accessor walk-taken)))

(defmethod run-steps ((run walk)) (walk-taken run))

(defmethod backend-run ((backend walker) problem &key seed hint moves)
  (make-instance 'walk
                 :random (make-random-source seed) :moves moves
                 :point (loop for variable in (problem-variables problem)
                              for name = (variable-name variable)
                              collect (cons name (or (cdr (assoc name hint))
                                                     (variable-lower variable)
                                                     0)))))

(defmethod run-advance ((run walk) &key budget)
  (let ((problem (run-problem run)) (allowed budget) (taken 0))
    (loop
      ;; 1. the budget of this advance
      (when (and allowed (>= taken allowed))
        (let ((more (signal-budget-exceeded budget)))
          (if more (incf allowed more) (return :budget))))
      ;; 2. the deadline
      (when (run-deadline-passed-p run)
        (return :budget))
      ;; 3. the step: the state is complete before the report
      (incf taken)
      (let* ((random (walk-random run))
             (point (walk-point run))
             (next (if (zerop (walk-taken run))
                       point
                       (let* ((sources (walk-moves run))
                              (source (nth (random-integer random (length sources)) sources))
                              (move (propose-move source problem point random)))
                         (if move (apply-move problem point move) point)))))
        (incf (walk-taken run))
        (when (and (problem-satisfied-p problem next) (problem-integral-p problem next))
          (setf (walk-point run) next)
          (when (report-incumbent run next)
            (return :budget)))))))
```

- **What it is given.** The seed as an integer, the hint normalised (declaration order, rationals, only what was named), the sources of moves (the caller's, or `(default-moves problem)`). The protocol fills in its own part of the run; `run-problem` and the other readers work inside `run-advance`.
- **The step discipline.** One step counts one unit of budget; `run-steps` is the backend's count over all advances. In each step, in this order: when the steps of this advance are used up, `signal-budget-exceeded` (more steps through `store-value`, or return `:budget`); then `(run-deadline-passed-p run)`, returning `:budget` when it is true; then the step. Return `:finished` when there is nothing more to do. The whole state of the search lives in the run and is complete before a report, so the run can be stopped after any step and continued.
- **What it gives.** A fresh instance, of a class `run-advance` has a method for: a bare `anytime-run` is a `type-error`, and a run that `make-run` took before is an `optimize-error`.
- **Incumbents.** `(report-incumbent run values &key bound exact-p accuracy objective)` is how a point becomes an answer. The protocol checks it exactly (a point that is not one is an `optimize-error`, and nothing is recorded), ignores one that is not strictly better, else records it, calls `on-improve` and asks `until`. Its value is true when the backend must stop now. `:bound` is a proven bound of the backend's own; when it tightens the bound of an incumbent that stays, `until` is asked of the answer with the new bound. `:objective` is the objective at the point when the backend already has it (a black box is then called once per point, by the backend): its word, a finite real, not evaluated again. A float among the values makes the incumbent inexact, whatever `:exact-p` says. `(report-nearest run values)` says where a search without an incumbent is. Both are for the run that is being advanced, from inside its `run-advance`: anywhere else they are an `optimize-error` and record nothing.
- **Capabilities:** `:anytime` (it has runs), `:black-box`, `:moves`, `:heuristic` (its answers are not proofs; the heuristic suite is its conformance, so `walker`, which would not pass it, does not declare it). An `:anytime` backend must itself declare everything the problem requires, `:strengths` and `:lex` included, in a session as in a run: a session on it solves through a run (`update`'s `:budget` is the budget of the advance, and none is `optimize-unlimited-run`), and no `backend-solve` is asked of it. It does not declare `:exact`, so `implied-bounds`, `entails-p` and `project` refuse it; and it proves nothing, so `infeasible-core` refuses a backend that declares `:anytime` or `:heuristic` with `optimize-unsupported`, missing `(:core)`, unless it declares `:core`.

### The heuristic suite

```lisp
(optimize-protocol/conformance:run-conformance backend)   ; :heuristic for a backend that declares it
(optimize-protocol/conformance:run-conformance backend :suite :heuristic
                                                       :relative-gap 1/10 :budget 2000)
```

For a backend that declares `:heuristic`: honest statuses (`:optimal` only with a proof), incumbents that are points, the same answer for the same seed, hints that are used, the laws of a run (state kept between advances, the reasons, the budget), and answers to the suite's fixed problems whose relative gap to the exact optimum, the gap over `max(1, |objective of the answer|)`, is at most `*heuristic-relative-gap*` (1/10) after `*heuristic-budget*` (2000) steps. Also: a run stopped at each of its incumbents (by `until`, by `stop-run`) and continued is the run that was not stopped; a run leaves nothing in its backend object (a seed gives the same run before and after the runs of another seed); a partial hint and a hint that is no point are both where the run starts. Its problems are linear and integer: a backend that does not declare `:linear` and `:integer` is refused before any test, with one `optimize-unsupported` (restart `use-backend`). The protocol's own tests run it on a reference hill climber, and on nine wrong climbers that it must refuse.

## 0.13.0: how an answer moves: `solve-range`

The same problem again and again with one right-hand side changed (the width of a window while its edge is dragged) needs no solve for as long as it is known how the answer moves with that side.

```lisp
(defvar *line*
  (make-problem :variables '((left :lower 0) (width :lower 0))
                :constraints '((:constraint wanted (= width 30))
                               (:constraint fits (= (+ left width) 100)))))

(solve-range *line* 'fits)              ; optimize-backend-cassowary 0.2.0
;; => a solution, ((LEFT . 70) (WIDTH . 30)),
;;    (:LOW -70 :HIGH NIL :SLOPES ((LEFT . 1) (WIDTH . 0)))
```

- **The first value** is what `solve` answers with the same `:backend` and `:budget`.
- **The range.** For every `t` between `:low` and `:high`, both excluded (`NIL`: no end), `solve` of the problem with the right-hand side of `fits` plus `t` answers `:optimal` with value + `t` × slope for every variable. It is the very answer the backend would give, also where several are optimal: nothing is approximated, and a caller that used `solve` before gets the same numbers.
- **`NIL` is "not known"**: the backend does not declare `:ranges`, the answer is not `:optimal`, the problem went by stages, or the problem sits exactly at a point where the way to the answer changes.
- **The row** is a constraint or a bound, by its id; its right-hand side is the one `problem-rows` and `problem-soft-rows` read. Any other id is an `optimize-syntax-error`.
- **Backends** get it through the default method of `backend-solve-range`, which knows no range. One with a method of its own declares `:ranges`; the conformance suite solves its problems again inside every range it gives. A subclass that changes `backend-solve` must change this method too.

## Systems

- `optimize-protocol`: the above, without the acceptance criteria and the bridge. No dependencies.
- `optimize-protocol/acceptance` (since 0.4.0): `answer-facts`, criteria, `judge`, `accept`. Depends on `optimize-protocol` and `logic-protocol` 0.9.0. Loads no backend since 0.10.0: depend on `logic-backend-datalog` yourself.
- `optimize-protocol/logic` (since 0.10.0, nickname `stack-optimize-logic`; it was `logic-protocol/optimize` in logic-protocol 0.9.0): optimization problems from facts. A program's `:variable`, `:row` and `:term` facts as a session, fact deltas into it, an infeasible core explained back to rules and facts. Depends on `optimize-protocol` and `logic-protocol` 0.9.0; loads no backend. Its tests run in [optimize-backend-cassowary](https://github.com/egao1980/optimize-backend-cassowary) (`optimize-backend-cassowary/logic/tests`), which has the backends they need.
- `optimize-protocol/conformance`: the Rove suite every backend runs on itself, `(optimize-protocol/conformance:run-conformance backend)`, with `reference-backend`, an exponential oracle, and the generators `random-problem`, `random-soft-problem`, `random-session-script`, `run-session-script`, since 0.5.0 `random-integer-problem` and `random-zero-one-problem`, and, since 0.3.0, `(random-quadratic-problem seed &key variables constraints squares)` (convex quadratic problems, the quadratic part often singular) and `(random-squared-problem seed &key variables constraints soft)` (soft rows with a `:violation`). The reference backend declares `(:linear :quadratic :integer :exact :duals :certificate)`: it answers integer problems by enumerating the assignments inside the bounds, which every integer variable must have, and a convex quadratic problem by enumerating the sets of rows taken as equalities and solving the KKT system exactly, and reaches `:strengths`, `:lex` and sessions through the stages and the re-solving session. The quadratic and the integer tests are skipped for a backend that does not declare `:quadratic` or `:integer`; that it is refused is tested instead. Since 0.7.0 `:suite :heuristic`, [the heuristic suite](#the-heuristic-suite), for a backend that declares `:heuristic`.
- `optimize-protocol/sat` (since 0.5.0): the bridge. Depends on `optimize-protocol`, `sat-protocol` 0.6.1 and `sat-backend-cdcl` 0.5.0. Its tests are `optimize-protocol/sat/tests`.
- `optimize-protocol/tests`: the protocol's own tests, the conformance suite on `reference-backend`, the accepted suite on stand-ins for inexact backends, the heuristic suite on a hill climber and on wrong ones, and the tests of the bridge.

## Changelog

### 0.14.0

- `session-infeasible-core` and `optimize-protocol/logic:explain-core` take `:budget`, with the meaning it has in `infeasible-core` ([#42](https://github.com/egao1980/optimize-protocol/issues/42)).

### 0.13.0

- `solve-range`, `backend-solve-range` and the capability `:ranges`: how an answer moves with one right-hand side ([#40](https://github.com/egao1980/optimize-protocol/issues/40)). Backends work as before.

### 0.12.0

- `session-solution`: a session's answer as a solution ([#21](https://github.com/egao1980/optimize-protocol/issues/21)).
- `session-solve` may return the solution as a third value. Backends that return two values work as before.

### 0.11.0

`optimize-protocol/logic` ([logic-protocol#36](https://github.com/egao1980/logic-protocol/issues/36)):

- A fact session remembers the facts a restart left out, and every `apply-delta` / `update-facts` tries them again. A repaired row has its terms back. Before, only `synchronize` brought them back, and the row was silently empty.
- A left-out fact that is still refused for the same reason stays out without a second condition. A new reason, or another fact of the same pair in a conflict, is signalled.
- `(fact-session-left-out fs)`: those facts. NIL means that the session has all facts of the program it was told about.
- The restart `keep-reflected`, and the function of that name: in a conflict with a variable or a row the session has, keep that one and leave out the new ones. `continue` still leaves out all of them.
- `synchronize` starts over: what still offends is signalled again.

### 0.10.0

No loop between logic-protocol, this protocol and logic-backend-datalog ([#34](https://github.com/egao1980/optimize-protocol/issues/34)):

- Added: `optimize-protocol/logic`, moved from logic-protocol. The package is `optimize-protocol/logic`; its symbols are the same.
- Changed: `optimize-protocol/acceptance` no longer loads logic-backend-datalog and runs on `logic-protocol:*logic-backend*`. A system that judges depends on a logic backend itself. `optimize-protocol/conformance` does so.

### 0.9.0

Added ([#32](https://github.com/egao1980/optimize-protocol/issues/32)):

- `with-solution`: a problem, its solve and the bindings of its answer in one form ([The short form](#the-short-form-with-solution));
- the condition `optimize-no-values` (`optimize-no-values-solution`) with the restart `use-value`, signalled by `with-solution` for an answer without values.

Nothing else changes.

### 0.8.0

Added ([#30](https://github.com/egao1980/optimize-protocol/issues/30)):

- `infeasible-core` takes `:budget`. The default method of `backend-infeasible-core` hands it to each solve as it is (`optimize-budget-exceeded` with `store-value` comes from those solves) and drops a row only when the rest answers `:infeasible`; when the first solve does not prove the problem infeasible the values are `NIL`, `NIL`. Without `:budget` nothing changes. The generic function still names `:minimal` only, so a backend's own method written for 0.7 stays valid: it is given `:budget` and is limited by it only if it names the key. Why: with `:minimal t` the core of an integer problem did not return (a restriction without its bound rows is an unbounded integer search), and a caller that budgets every other question could not bound this one.

### 0.7.1

Changed ([#27](https://github.com/egao1980/optimize-protocol/issues/27)):

- `*bounded-criteria*` has a second rule, `(rule (:bounded) :- (:status :optimal))`: a proven `:optimal` answer without a gap (a `:lex` objective, a soft row, no objective) is accepted. The explanation of an answer that is not bounded has one more line, `no (:status :optimal)`;
- `solution-with-bound` signals `optimize-refuted-bound`, with `use-value` and `continue`, for an exact unproven solution with values that is strictly better than the bound; 0.7.0 returned it with the false bound. A proven solution is returned as it is, as before. `optimize-refuted-bound-run` is `NIL` there.

Documented: `acceptance-test` and `advance-until-accepted` default to `*default-criteria*`, which accept the first feasible answer; `*bounded-criteria*` is the stricter value. No name is new.

### 0.7.0

Added:

- runs: `make-run`, `advance`, `run-solution`, `run-reason`, `run-steps`, `run-improvements`, `run-problem`, `run-backend`, `run-seed`, `run-bound`, `run-nearest`, `stop-run`, `*run-clock*`; the keys `timeout seed hint bound moves on-improve until` of `solve`;
- the backend's side: the class `anytime-run`, the generic functions `backend-run` and `run-advance`, `report-incumbent`, `report-nearest`, `run-deadline-passed-p`; a one-shot run for every backend without `:anytime`;
- black-box objectives `(:function f (name…))`, `problem-objective-value`, `problem-objective-function`;
- the seeded generator: `make-random-source`, `random-integer`, `random-fraction`, `copy-random-source`;
- moves as data: `apply-move`, `propose-move`, `default-moves`, the sources `:flip`, `:step`, `:swap`, `:nudge`;
- `solution-proven-p`, `solution-with-bound`;
- the conditions `optimize-black-box-error`, `optimize-unlimited-run` and `optimize-refuted-bound` (`-bound`, `-objective`, `-run`); the capabilities `:black-box`, `:anytime`, `:moves`, `:heuristic`;
- in `optimize-protocol/acceptance`: `acceptance-test`, `advance-until-accepted`, `*bounded-criteria*`, and the facts of a black-box objective;
- in `optimize-protocol/conformance`: the heuristic suite, `*heuristic-relative-gap*`, `*heuristic-budget*`.

0.6.0 callers keep working: nothing is renamed, and `solve` without the new keys on a 0.6.0 backend makes the same calls and returns the same value. A 0.6.0 backend is refused a black-box problem by name, before it runs.

### 0.6.0

Added:

- `problem-region`: the region of a problem as a problem;
- `implied-bounds`, `entails-p` and `project`, for any backend that declares `:linear` and `:exact`; `check-entailment` and the evidence of `entails-p`;
- the generic functions `backend-implied-bounds`, `backend-entails-p` and `backend-project` with default methods for any backend, and the capabilities `:bounds` and `:project`;
- in `optimize-protocol/conformance`: the region part of the exact suite.

0.5.0 callers keep working: nothing is renamed and no answer changes. No condition is new.

### 0.5.0

Added:

- `:kind :boolean`; `problem-integer-variables`, `problem-integral-p`; a Boolean keeps its range in `restrict-problem`;
- the status `:feasible`; `:bound` in `make-solution`, `solution-bound`, `solution-gap`;
- the certificate claim `(:feasible :values …)` and the reason `:not-integral`; `check-certificate` checks problems with integer variables, which were `:unsupported`;
- strengths, `:lex` and sessions with integer variables; `(:add-variable name kind)` in the change stream for a variable that is not `:real`;
- in `optimize-protocol/acceptance`: the kinds `:integrality`, `:bound`, `:gap`, `:relative-gap`, and a default rule that counts `:feasible` as answered;
- a solution built by stages states the coarsest accuracy of its stage answers, where it stated none ([#15](https://github.com/egao1980/optimize-protocol/issues/15));
- in `optimize-protocol/acceptance`: coarseness relative to an expected estimate ([#16](https://github.com/egao1980/optimize-protocol/issues/16)): the facts `:expected`, `:coarseness` and `:no-estimate`, estimates stated by the caller, `+default-coarseness-limit+` with the fact `(:coarseness-limit 1)` and two rules in `*default-criteria*`, and the line of the explanation for quantities without an estimate;
- the system `optimize-protocol/sat`: `sat-bridge-backend`, `optimize-not-zero-one`, `problem-pseudo-boolean` and its readers, `pseudo-boolean-problem`;
- in `optimize-protocol/conformance`: `:integer` on the reference backend, the integer parts of both suites, `random-integer-problem` and `random-zero-one-problem`.

0.4.0 callers keep working: nothing is renamed. `answer-facts` of an `:optimal` answer with a single objective and no soft row now has three more facts, the bound and the two gaps, and an answer with values has the estimate facts of each value, row and objective. The default criteria now refuse an answer with an interval whose half-width exceeds the expected size of its quantity; criteria of the caller's own judge as before.

### 0.4.0

Added:

- `:accuracy` in `make-solution` and `solution-accuracy`;
- the system `optimize-protocol/acceptance`: `answer-facts` and `+default-accuracy+`; `criteria`, `make-criteria`, `criteria-rules`, `criteria-facts`, `criteria-goal`, `extend-criteria`, `*default-criteria*`; `judge`, `judgement` and its readers, `judgement-query`, `judgement-explanation`, `explain-judgement`; `accept` and the condition `optimize-not-accepted` (`optimize-not-accepted-judgement`) with the restarts `continue`, `use-value` and `use-backend`;
- in `optimize-protocol/conformance`: the accepted suite and `:suite` in `run-conformance`.

0.3.0 callers are unaffected: `make-solution` without `:accuracy` answers as it did, and `optimize-protocol` still has no dependencies.

### 0.3.0

Added:

- quadratic objectives: `(square q)` and products up to degree 2, the degree rule, `quadratic-form`; a fourth element in the stages of `problem-objective-stages` and a fourth value of `problem-objective-terms` for an objective with quadratic terms;
- `:violation` in `make-problem`, `read-problem` and `problem-form`, per problem or per level; `problem-violation`; squared totals in `problem-violation-totals`;
- `problem-convex-p`, with an exact convexity check when the problem is made;
- the requirements and capabilities `:quadratic` and `:nonconvex`;
- the condition `optimize-non-convex` (`optimize-non-convex-objective`, `optimize-non-convex-direction`) with the restarts `use-backend` and, in `solve`, `use-value`;
- stages for squared levels and for quadratic objectives inside `:lex`, held by linear rows;
- the objective with its quadratic part in `make-solution`, and the KKT checks in `check-certificate`;
- sessions that keep the violation;
- in `optimize-protocol/conformance`: `:quadratic` on the reference backend, the quadratic part of the suite, `random-quadratic-problem` and `random-squared-problem`.

0.2.0 callers are unaffected: a problem that 0.2.0 accepts has the forms, rows, stages, requirements, answers and certificates it had. The only forms that read differently are ones 0.2.0 refused: an expression whose quadratic terms cancel, such as `(* x (- y y))`, is now the linear expression it equals.

### 0.2.0

Strengths and levels, `:lex` objectives, sessions.

### 0.1.0

The problem model, `solve`, statuses, duals, `infeasible-core`, certificates and `check-certificate`, conditions, the conformance suite and the reference backend.

## License

MIT, see [LICENSE](LICENSE).
