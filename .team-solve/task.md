---
system: optimize-protocol
test-system: optimize-protocol/tests
brief: ../lane-cl-stack-optimize-op3-4e9a/docs/capabilities/optimize.md
---

# optimize-protocol 0.5.0: integer and Boolean variables, `:feasible`, the SAT bridge (cl-stack#1133)

Implement the section **"OP3 contract: optimize-protocol 0.5.0, optimize-backend-simplex 0.2.0"** of the
brief, for this repository: everything in it except the subsection "The backend:
optimize-backend-simplex 0.2.0" (another repository, another run) and the HiGHS row of the table. That
section is the contract and every line of it is a locked decision. The tests are the spec where the text
is silent:

- `tests/integer.lisp`: `:kind :boolean`, bound rows, requirements, `problem-integer-variables`,
  `problem-integral-p`, `restrict-problem` with Booleans.
- `tests/feasible.lisp`: `make-solution … :feasible`, `:bound`, `solution-bound`, `solution-gap`, and the
  certificates `make-solution` builds for integer problems.
- `tests/integer-certificate.lisp`: `check-certificate` with the claim `(:feasible :values …)` and the
  reason `:not-integral`.
- `tests/integer-stages.lisp`: stages and sessions with integer variables, a `:feasible` stage, `update`
  with `:feasible`, the kind in the change stream.
- `tests/integer-acceptance.lisp`: the kinds `:integrality`, `:bound`, `:gap`, `:relative-gap`, the
  default rule for `:feasible`, the explanation.
- `tests/integer-backend.lisp`, `tests/main.lisp`: the reference backend with integers, float stand-ins
  that declare `:integer`, and the test-op's verdict.
- `tests/conformance/integer.lisp`, `tests/conformance/accepted-integer.lisp`: the integer parts of the
  exact and the accepted suite.
- `tests/sat/`: the bridge (system `optimize-protocol/sat/tests`, package `optimize-protocol/sat/tests`).

`asdf:test-system "optimize-protocol"` is the one verdict: own tests, both suites on the reference backend,
the accepted suite on five stand-ins (three must fail), the bridge tests.

## What to build

1. **`optimize-protocol`** (`src/`). No new dependency in this system.
   - `src/problem.lisp`: `parse-variable` takes `:kind :boolean` and meets its bounds with `[0, 1]`; the
     `:integer` requirement for `:integer` or `:boolean`; `problem-integer-variables` and
     `problem-integral-p` (stubs there now: they signal "not built yet").
   - `src/solution.lisp`: the status `:feasible`, the `bound` slot, `make-solution … :bound` (accepted and
     ignored now), `solution-bound`, `solution-gap` (stubs now), the certificate rules.
   - `src/certificate.lisp`: the claim `:feasible`, the reason `:not-integral`, integer problems are no
     longer `:unsupported`.
   - `src/stages.lisp`: a stage that answers `:feasible` ends the solve.
   - `src/session.lisp`: `update` with `:feasible`; `(:add-variable name kind)` for a variable that is not
     `:real`.
2. **`optimize-protocol/acceptance`** (`src/acceptance/`): the four kinds in `answer-facts`, facts for a
   `:feasible` answer, the bound fact for any status, and one rule in `*default-criteria*`.
3. **`optimize-protocol/sat`** (`src/sat/`): replace the stub file `src/sat/bridge.lisp` (every function
   signals "not built yet", the backend has no methods) with the real thing; split it into files as you
   see fit and list them in the `.asd`. The package and its exports (`src/sat/package.lisp`), the class
   `sat-bridge-backend` with its two initargs and readers, the type `pseudo-boolean` and the condition
   `optimize-not-zero-one` are the contract: keep the names.
4. README: a section for 0.5.0 (the grammar, `:feasible` and the bound, the certificate claim, the
   acceptance kinds with one explanation text, the bridge with one example each way). Changelog entry if
   the README has one.
5. Versions: every system in `optimize-protocol.asd` already says 0.5.0. Keep them in step.

The reference backend's integer part (`tests/conformance/reference.lisp`) and the generators
`random-integer-problem` and `random-zero-one-problem` are written already: they are tests' tools and
read-only, as `tests/` is.

## Rules of this slice

- **Public interface only, between systems.** `optimize-protocol/acceptance` and `optimize-protocol/sat`
  are other systems than `optimize-protocol`: they use only what it exports. The types `problem` and
  `solution` are not exported (optimize-protocol#14): do not name them from another system. The bridge
  uses only what `sat-protocol` and `sat-backend-cdcl` export; acceptance only what `logic-protocol` and
  `logic-backend-datalog` export. No `pkg::name`, no `find-symbol`, no private slots. If an export is
  missing, stop and say so in `notes.md`; do not work around it.
- **Rules and logic go through the logic family.** Acceptance is decided by logic-protocol on
  `logic-backend-datalog`, as in 0.4.0: the new rule is a rule, the new kinds are facts. Lisp measures
  (exact interval arithmetic) and prints. No `cond` chain or table of tolerances that decides acceptance
  in Lisp. There is no gap tolerance option anywhere.
- **Own stack first, and no private mini-implementations** of what sat-protocol has. The bridge builds
  formulas with sat-protocol's constructors (`sat-var`, `sat-not`, `sat-and*`, `sat-pb-at-most`, …) and
  asks `solve`, `minimize` and `unsat-core`. It writes no CNF encoding of its own, no minimisation loop
  over `solve`, no core extraction by deletion.
- What was observed of sat-protocol 0.7.1 with sat-backend-cdcl 0.5.1, all through exports: `minimize`
  returns `model cost optimal-p` (`NIL NIL` for UNSAT; a list of costs for `(:lex …)`); under `:budget`
  with an incumbent it returns it with `optimal-p` NIL and signals nothing; with no model yet it signals
  `sat-budget-exceeded` (an error) with the restarts `continue` (doubles the budget) and `use-value`,
  and no `store-value`; `unsat-core (sat-true) :named ((id . formula) …) :minimal t` returns the names
  and T, or `NIL NIL`; a formula is read with `formula-operator` (`:var :not :and :or :at-most :true
  :false`, also `:iff :implies`; `:at-most` is the operator of cardinality and pseudo-Boolean nodes alike,
  with `formula-weights` and `formula-bound`), `formula-operands`, `formula-weights`, `formula-bound`, `literal-p`,
  `literal-name`, `literal-positive-p`; `sat-pb-at-most` and `sat-at-most-k` fold trivial nodes to
  constants or clauses.
- **Conditions and restarts** per CLHS 9. `optimize-not-zero-one` is an `optimize-unsupported`; the
  restart `use-backend` is established with `restart-case` around the `error` call in `backend-solve`.
  The budget goes through `signal-budget-exceeded` and `store-value`, as in every backend.
  `session-change` does not signal.
- No float arithmetic: floats are read with `rational`.
- Keep 0.4.0 callers working: nothing exported is renamed. The 0.4.0 tests that pinned what 0.5.0 accepts
  were changed in the contract commit (its message lists them); every other existing test stays green.
- Do not edit `tests/`, this file or the brief. A test you believe is wrong: say so in `notes.md`.

## Machine and tools (Windows)

- Lisp source (`.lisp`, `.asd`) is read and edited **only** through the `lisp-code` MCP server
  (`source-read`, `source-outline`, `source-find-*`, `edit`); no generic Read, grep, sed or PowerShell on
  those files. Paths for it are relative to `D:/work/cl-workspace/`.
- One named `lisp-image` connection per agent (name it after your step, e.g. `op3-solve`). `repl-spawn`
  with `command: "ros +Q run --"` and `directory` this repo, then set the source registry in the image:
  this checkout plus the newest version directory of each system under
  `C:/Users/egao1/.local/share/cl-repository/systems/` (sat-protocol 0.7.1, sat-backend-cdcl 0.5.1,
  logic-protocol 0.8.1, logic-backend-datalog 0.8.1, rove 0.15.1, rove-fixtures and what they need).
  Load, reproduce one case, edit, `repl-compile` the changed forms, rerun that case. No temporary
  scripts, no new process per change. A call that runs past about 50 seconds becomes a job: `job-wait`
  for it, do not start it again. `repl-disconnect` with kill before you return and check the process is
  gone.
- The suites take minutes on the reference backend (its relaxation is a vertex enumeration). Run one
  suite or one test while you work (`rove:run-suite` on a package, `rove:run-test` on a test) and the
  whole verdict at the end.
- Shell commands go through `pwsh scripts/run_cmd.ps1 -- …` from `D:\work\cl-workspace`. `cl-repo` is
  `cl-repo.cmd`; never an extensionless launcher.
- Commits (the coordinator makes them; if you commit) end with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>` and carry no session ids.
