---
system: optimize-protocol
test-system: optimize-protocol/tests
brief: ../lane-cl-stack-optimize-op7-9a1f/docs/capabilities/optimize.md
---

# optimize-protocol 0.6.0 (OP7): the region of a problem: `implied-bounds`, `entails-p`, `project`

Implement the section **"OP7 contract: optimize-protocol 0.6.0, optimize-backend-simplex 0.3.0"** of
the brief, the part about `optimize-protocol`. That section is the contract and every line of it is a
locked decision. The subsection about `optimize-backend-simplex 0.3.0` is another repository and
another run: nothing of it is built here. Queue item: cl-stack#1143.

The tests are the spec where the text is silent:

- `tests/region.lisp`: `problem-region`, and what the three operations share (the backend is chosen
  and checked as `solve` does, `:exact` is required and `:integer` is not, soft rows and objectives
  are ignored, the budget). The helpers of the other files are here: the oracle (`real-twin`,
  `optimum`, `feasible-at-p`: public `solve` on the reference backend, no elimination), the stand-in
  backends, the fixed problems with their arithmetic.
- `tests/bounds.lisp`: `implied-bounds`, hand tables and generated problems against the oracle.
- `tests/entailment.lisp`: `entails-p`: answers, the exact evidence of the default method where it is
  unique, counterexamples, what is refused.
- `tests/check-entailment.lisp`: the checker: evidence written by hand that is accepted, and every
  reason, in the order of the brief's table.
- `tests/project.lisp`: `project`: canonical forms worked by hand, a reader of the canonical form
  (`canonical-violations`), the projection checked by solving (every row holds and is reached, every
  row is needed, a grid of points), problems said in several ways with one projection, the budget of
  the elimination, the backend side.
- `tests/conformance/region.lisp`: the part of the exact conformance suite every exact backend runs.

`asdf:test-system "optimize-protocol"` is the one verdict: own tests, both suites on the reference
backend, the accepted suite on five stand-ins (three must fail), the bridge tests. At the contract
commit **590 tests fail: all 499 new own tests and 91 of the 92 new conformance tests** (the other one
skips on an exact backend), each on the stub's error `… is not implemented in the contract commit`
(one own test catches errors and fails on its assertion instead). Everything else passes: the 1146 own
and 574 conformance tests of 0.5.0, the accepted suite, the bridge. No test of 0.5.0 was changed.

## What to build

1. **`src/region.lisp`** (in `optimize-protocol`, after `session`). The file is there with stubs: the
   exports are in `src/package.lisp`, the lambda lists are final, the docstrings say what each returns.
   Replace the bodies:
   - `problem-region`.
   - `implied-bounds`, `entails-p`, `project`: read the arguments, then choose and check the backend
     as `solve` does (`:linear` and `:exact`; `optimize-no-backend`, `optimize-unsupported`, the
     restart `use-backend`, the check again), then call the backend generic function with the region.
   - Default methods of `backend-implied-bounds`, `backend-entails-p`, `backend-project` for any
     backend, on `backend-solve`; the default projection asks its questions through
     `backend-implied-bounds` only.
   - `check-entailment`: rational sums over `problem-rows`, no backend.
   - The elimination for `project`: exact rationals, the canonical form of the brief, the row count
     and `signal-budget-exceeded`.
2. **The reference backend** (`tests/conformance/`): it must pass `tests/conformance/region.lisp`
   through the default methods. It needs no method of its own; give it none.
3. **README**: a 0.6.0 section (the region, the three operations with one example each, the evidence
   table, the canonical form, the budget, what holds with integer variables) and a changelog entry.
4. Versions: every system in `optimize-protocol.asd` says 0.6.0 already. Keep them.

## Rules of this slice

- **Exact arithmetic only.** Rationals; floats in a problem are read with `rational`. No tolerance,
  no epsilon, no float comparison anywhere.
- **No new dependency** in `optimize-protocol`: it has none.
- **One elimination, in the protocol.** No backend gets a private one; the reference backend gets no
  region method at all.
- **Reuse what the protocol has**: `linear-form` and the relation reader for expressions and
  constraints, `problem-rows` for rows, the way `solve` chooses and checks a backend, the certificate
  checks' sign convention, `signal-budget-exceeded`. Do not write a second reader, a second backend
  check or a second budget signal.
- **The canonical form is exact.** Tests compare `problem-form` with `equal`: the order of variables,
  of constraints, of terms, the `(* 1 x)`, the keys of a variable form and their order all matter.
- **Budget**: `budget` goes to each `backend-solve` as it is; the elimination's own count is one count
  over the operation. Do not try to share one allowance between solves (optimize-protocol#9).
- **Conditions** per CLHS 9. No new condition class. `optimize-budget-exceeded` is not an error.
- **Public interface only, between systems.** `optimize-protocol/conformance` and the test systems use
  only what `optimize-protocol` exports. If an export is missing, stop and say so in `notes.md`.
- Keep 0.5.0 callers working: nothing exported is renamed, no lambda list changes, no answer of
  `solve`, the sessions, acceptance or the bridge changes.
- Do not edit `tests/` (the conformance suites under `tests/conformance/` included: the reference
  backend's own files may change only if the suite cannot pass otherwise, and then say why in
  `notes.md`), this file or the brief. A test you believe is wrong: say so in `notes.md`.
- A throwaway prototype was used to check that every expected value can be reached. It is not in the
  repository and must not be looked for; `.team-solve/` holds nothing to build from but this file.

## Machine and tools (Windows)

- Lisp source (`.lisp`, `.asd`) is read and edited **only** through the `lisp-code` MCP server
  (`source-read`, `source-outline`, `source-find-*`, `edit`); no generic Read, grep, sed, `git diff` or
  PowerShell on those files. Paths for it are relative to `D:/work/cl-workspace/`.
- One named `lisp-image` connection per agent (name it after your step, e.g. `op7-solve`); pass
  `connection` on every call. `repl-spawn` with `command: "ros +Q run --"` and `directory` this repo,
  then set the source registry in the image: this checkout plus the newest version directory of each
  system under `C:/Users/egao1/.local/share/cl-repository/systems/` (logic-protocol 0.9.0,
  logic-backend-datalog 0.8.1, sat-protocol 0.7.1, sat-backend-cdcl 0.5.1, rove 0.15.1, rove-fixtures
  and what they need; leave the store's `optimize-protocol` out). Forward slashes in paths. Load,
  reproduce one case, edit, `repl-compile` the changed forms, rerun that case. No temporary scripts, no
  new process per change. A call that runs past about 50 seconds becomes a job: `job-wait` for it, do not
  start it again. `repl-disconnect` with kill before you return and check the process is gone.
- The new own tests take under a minute on a correct implementation, the new conformance tests about
  half a minute; the whole verdict (`optimize-protocol/tests:run-with-reference-backend`) a few
  minutes. Run one test while you work (`rove:run-test`) and the whole verdict at the end.
- The ledger files `plan.md`, `notes.md` and `review.md` are in
  `C:\Users\egao1\.cache\cl-workspace\team-solve\optimize-op7-9a1f\protocol\`, not in the repository.
- Shell commands go through `pwsh scripts/run_cmd.ps1 -- …` from `D:\work\cl-workspace`. `cl-repo` is
  `cl-repo.cmd`; never an extensionless launcher.
- Commits (the coordinator makes them; if you commit) end with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>` and carry no session ids.
