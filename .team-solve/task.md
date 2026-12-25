---
system: optimize-protocol
test-system: optimize-protocol/tests
brief: ../lane-cl-stack-optimize-op8-3d7b/docs/capabilities/optimize.md
---

# optimize-protocol 0.7.0 (OP8): heuristic optimization: runs, black-box objectives, seeds, hints, moves

Implement the section **"OP8 contract: optimize-protocol 0.7.0, optimize-backend-local-search 0.1.0"**
of the brief, the part about `optimize-protocol`. That section is the contract and every line of it is
a locked decision. The subsection about `optimize-backend-local-search 0.1.0` is another repository and
another run: nothing of it is built here. Queue item: cl-stack#1156.

The tests are the spec where the text is silent:

- `tests/proven.lisp`: `solution-proven-p`, `solution-with-bound`.
- `tests/black-box.lisp`: the grammar of `(:function f (name…))`, what is not one, `:black-box` in the
  requirements, the normal forms (`problem-objective-terms`, `-stages`, `-function`), refusal by a
  backend without the capability, `problem-objective-value` for every kind of objective, the errors,
  certificates of a black-box problem.
- `tests/random.lisp`: SplitMix64 to the number: words, `random-integer` below and beyond one word,
  `random-fraction`, copies.
- `tests/moves.lisp`: `apply-move` tables, what is not a move, the built-in sources with the proposals
  of fixed seeds worked by hand, sources that are functions and objects, `default-moves`.
- `tests/runs.lisp`: `make-run` reads its arguments, the one-shot run (a scripted backend that counts
  its calls), observers, `until`, `stop-run`, budget and timeout, the bound of a run, stages inside a
  one-shot run, and `solve` as one advance (one `backend-solve`, the backend's own object).
- `tests/climber.lisp`: the stand-ins, written with the public interface only: `climber`, a seeded hill
  climber with restarts that declares `:anytime`; six wrong ones; `puppet`, a backend whose run does
  what a script says. They are the example of the backend's side of a run. Do not change them.
- `tests/anytime.lisp`: runs of an `:anytime` backend: what `backend-run` is given, strict
  requirements, `report-incumbent` (the exact check, strictly better, the bound that only tightens),
  `on-improve` then `until`, `run-nearest`, the budget and `store-value`, `optimize-unlimited-run`, the
  clock (`*run-clock*` bound to a counter, never a sleep), a finished run, the resume, seed and
  larger-budget laws, hints, `solve` on an anytime backend.
- `tests/anytime-acceptance.lisp`: `*bounded-criteria*`, the facts of a black-box answer,
  `acceptance-test`, `advance-until-accepted`.
- `tests/conformance/heuristic.lisp`: the suite `:heuristic` every heuristic backend runs. It is
  written and registered in `run-conformance` (which is real code already); it needs no change.

`asdf:test-system "optimize-protocol"` is the one verdict: own tests, both suites on the reference
backend, the accepted suite on five stand-ins (three must fail), the heuristic suite on the climber
(must pass) and on six wrong stand-ins (each must fail), the bridge tests. At the contract commit
**525 tests fail: all 445 new own tests and all 80 tests of the heuristic suite on the climber**, each
on the stub's error `… is not implemented in the contract commit` or on its own assertion. Everything
else passes: the 1671 own tests of 0.6.0, the exact suite (666) and the accepted suite (237) on the
reference backend, the accepted suite on its stand-ins, the bridge (205). No test of 0.6.0 was changed.

## What to build

The files are there with stubs: the exports are in `src/package.lisp` and
`src/acceptance/package.lisp`, the lambda lists are final, the docstrings say what each returns. The
classes, the conditions and the generic functions are real. Replace the bodies that signal
`not-implemented`, and remove that helper when nothing uses it.

1. **`src/random.lisp`**: `make-random-source`, `copy-random-source`, `random-integer`,
   `random-fraction`. Integer arithmetic modulo 2^64; no floats, no `cl:random`.
2. **`src/moves.lisp`**: `apply-move`, the methods of `propose-move` (the four keywords, a function,
   the refusal of any other symbol), `default-moves`.
3. **`src/problem.lisp`, `src/solution.lisp`, `src/certificate.lisp`**: the black-box objective in the
   reader and in `problem-form`, `problem-requirements`, `problem-objective-terms` and `-stages`,
   `problem-objective-function`; `problem-objective-value` as the one evaluator, which
   `make-solution` uses; `solution-proven-p`, `solution-with-bound`; the certificate of a black-box
   answer and the `:unsupported` verdicts.
4. **`src/run.lisp`**: `make-run`, `advance`, the readers of a run, `report-incumbent`,
   `report-nearest`, `run-nearest`, `run-deadline-passed-p`, `stop-run`, the one-shot run and its
   `run-advance` and `run-steps`. The backend is chosen and checked by the code `solve` has, extended,
   not by a second copy.
5. **`src/solve.lisp`**: `solve` through a run when a new key is given or the backend declares
   `:anytime`; with none, on any other backend, the path of 0.6.0 untouched.
6. **`src/acceptance/`**: the facts of a black-box objective in `answer-facts`; `*bounded-criteria*`,
   `acceptance-test`, `advance-until-accepted` in `anytime.lisp`.
7. **README**: a 0.7.0 section (a run in five lines, the reasons, an observer that stops, a black-box
   objective, a seed, a hint, moves, good enough with a bound, the backend's side with the step
   discipline, the heuristic suite) and a changelog entry.
8. Versions: every system in `optimize-protocol.asd` says 0.7.0 already. Keep them.

## Rules of this slice

- **Exact arithmetic only.** Rationals; a float is read with `rational`. No tolerance, no epsilon, no
  float comparison anywhere.
- **No new dependency** in `optimize-protocol`: it has none. `/acceptance` uses only what
  `logic-protocol` 0.9.0 and `logic-backend-datalog` export.
- **No sleeps and no wall clock in a law.** Time is `*run-clock*`, read exactly as the brief says: once
  when an advance with a timeout that is not 0 starts, once per `run-deadline-passed-p` while a
  deadline is set, never otherwise. Tests count the readings.
- **Order matters and is pinned**: in `advance` (finished, `until` on the incumbent, timeout 0, the
  unlimited check, the search), in `report-incumbent` (check, bound, strictly better, record,
  `on-improve`, `until`), in `make-run` (arguments, hint, backend), in each built-in source (its draws).
- **Identity is pinned**: the answer of a one-shot run and of a plain `solve` is the backend's object
  (`eq`); `run-solution` is the same object until the incumbent or the bound changes; a function object
  in an objective is kept (`eq`).
- **Values are kept as `make-solution` keeps them.** An incumbent's values are not normalised beyond
  that; a hint is (declaration order, rationals).
- **One evaluator, one backend check, one budget signal.** `problem-objective-value` for every
  objective; the check of `solve` for runs; `signal-budget-exceeded` in `run-advance`.
- **Conditions** per CLHS 9. The two new classes are in `src/conditions.lisp`. Restarts: `stop-run`
  around `on-improve`, `store-value` on `optimize-unlimited-run`, `use-backend` as before.
  `optimize-budget-exceeded` is not an error.
- **Rules and logic go through the logic family**: "good enough" is criteria (Datalog rules and a
  Boolean goal); no hand-written acceptance table.
- **Public interface only, between systems.** `/acceptance`, `/conformance` and the test systems use
  only what `optimize-protocol` exports. If an export is missing, stop and say so in `notes.md`.
- Keep 0.6.0 callers working: nothing exported is renamed, no lambda list loses a parameter, no answer
  of `solve`, the sessions, the region operations, acceptance or the bridge changes.
- Do not edit `tests/` (the stand-ins and the suites under `tests/conformance/` included; the reference
  backend's own files may change only if a suite cannot pass otherwise, and then say why in
  `notes.md`), this file or the brief. A test you believe is wrong: say so in `notes.md`.
- A throwaway prototype was used to check that every expected value can be reached. It is not in the
  repository and must not be looked for; `.team-solve/` holds nothing to build from but this file.

## Machine and tools (Windows)

The lane's rules are in `C:\Users\egao1\.cache\cl-workspace\team-solve\optimize-op8-3d7b\lane-rules.md`:
read them first. In short:

- Lisp source (`.lisp`, `.asd`) is read and edited **only** through the `lisp-code` MCP server
  (`source-read`, `source-outline`, `source-find-*`, `edit`); no generic Read, grep, sed, `git diff` or
  PowerShell on those files. Paths for it are relative to `D:/work/cl-workspace/`.
- One named `lisp-image` connection per agent (name it after your step, e.g. `op8-solve`); pass
  `connection` on every call. `repl-spawn` with `command: "ros +Q run --"` and `directory` this repo,
  then set the source registry in the image: this checkout plus the version directories under
  `C:/Users/egao1/.local/share/cl-repository/systems/` of logic-protocol 0.9.0, atomic-protocol 0.2.0,
  logic-backend-datalog 0.8.1, sat-protocol 0.7.1, sat-backend-cdcl 0.5.1, process-protocol 0.14.0 and
  rove 0.15.1 (leave the store's `optimize-protocol` out). Forward slashes in paths. Load, reproduce
  one case, edit, `repl-compile` the changed forms, rerun that case. No temporary scripts, no new
  process per change. A call that runs past about 50 seconds becomes a job: `job-wait` for it, do not
  start it again. `repl-disconnect` with kill before you return and check the process is gone.
- The new own tests take about a minute on a correct implementation, the heuristic suite on the climber
  a few seconds; the whole verdict (`optimize-protocol/tests:run-with-reference-backend`) six or seven
  minutes, most of it the suites of 0.6.0. Run one test while you work (`rove:run-test`) and the whole
  verdict at the end.
- The helpers of the test files share one package: a new helper there must not take the name of an old
  one (it would redefine it silently).
- The ledger files `plan.md`, `notes.md` and `review.md` are in
  `C:\Users\egao1\.cache\cl-workspace\team-solve\optimize-op8-3d7b\protocol\`, not in the repository.
- Shell commands go through `pwsh scripts/run_cmd.ps1 -- …` from `D:\work\cl-workspace`. `cl-repo` is
  `cl-repo.cmd`; never an extensionless launcher.
- Commits (the coordinator makes them; if you commit) end with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>` and carry no session ids.
