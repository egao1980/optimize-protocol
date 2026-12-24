# optimize-protocol

Linear optimisation for [cl-stack](https://github.com/egao1980/cl-stack): problems as data, `solve`, statuses as values, duals, infeasibility cores and certificates anyone can check, behind a CLOS solver protocol (nickname `stack-optimize`). Exact rational arithmetic. No dependencies.

**Status:** 0.1.0 (slice OP0, Track L): linear problems over real variables. Brief and the full contract: [cl-stack/docs/capabilities/optimize.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/optimize.md). First backend: [`optimize-backend-simplex`](https://github.com/egao1980/optimize-backend-simplex). Strengths, sessions, quadratic objectives and integer variables are later slices.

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

## Systems

- `optimize-protocol`: the above.
- `optimize-protocol/conformance`: the Rove suite every backend runs on itself, `(optimize-protocol/conformance:run-conformance backend)`, with `reference-backend`, an exponential oracle that enumerates basic solutions, and `random-problem`.
- `optimize-protocol/tests`: the protocol's own tests plus the conformance suite on `reference-backend`.

## License

MIT, see [LICENSE](LICENSE).
