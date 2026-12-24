---
system: optimize-protocol
test-system: optimize-protocol/tests
brief: ../lane-cl-stack-optimize-accept-9d3b/docs/capabilities/optimize.md
---

# optimize-protocol 0.4.0: acceptance criteria (optimize-protocol#6)

Implement the section **"Acceptance contract: optimize-protocol 0.4.0"** of the brief. That section is
the contract and every line of it is a locked decision. The tests under `tests/` are the spec:

- `tests/accuracy.lisp`: `make-solution … :accuracy` and `solution-accuracy` (system `optimize-protocol`).
- `tests/acceptance.lisp`: `answer-facts`, criteria, `judge`, the explanation, `accept` and its restarts
  (system `optimize-protocol/acceptance`).
- `tests/noisy-backend.lisp`, `tests/main.lisp`: stand-ins for a float backend, and the test-op's verdict:
  the accepted suite passes on the honest one and fails on the wrong and the coarse one.
- `tests/conformance/accepted.lisp` and `run-conformance … :suite` in `tests/conformance/suite.lisp`:
  the accepted suite. These are tests and already written: read-only.

## What to build

1. **`optimize-protocol`** (`src/solution.lisp`): `make-solution` keeps `:accuracy`; `solution-accuracy`.
   The contract commit left a stub (`solution-accuracy` signals, `accuracy` is ignored). No new dependency
   in this system.
2. **`optimize-protocol/acceptance`** (`src/acceptance/`): replace the stub file
   `src/acceptance/acceptance.lisp` (every function there signals "not built yet") with the real thing;
   split it into files as you see fit and list them in the `.asd`. The package and its exports
   (`src/acceptance/package.lisp`) are the contract: keep the names.
3. README: a section for 0.4.0 (the API, one example with its explanation text). Changelog entry if the
   README has one.

## Rules of this slice

- **The decision is made by logic-protocol**, on `logic-backend-datalog`: rules as data, the goal compiled
  to rules, `holds-p` / `query` / `explain` for the verdict, the results and the explanation. Lisp
  measures (exact interval arithmetic over rationals) and prints. No `cond` chain or table of epsilons
  that decides acceptance in Lisp.
- **Public interface only.** `optimize-protocol/acceptance` is another system than `optimize-protocol`:
  it uses only what `optimize-protocol` exports (`problem-rows`, `problem-soft-rows`,
  `problem-objective-stages`, `solution-values`, `solution-accuracy`, …), and only what `logic-protocol`
  and `logic-backend-datalog` export. No `pkg::name`, no `find-symbol`. If an export is missing, stop and
  say so in `notes.md`; do not work around it.
- The judge makes its own backend (`logic-backend-datalog:make-datalog-backend`); it does not read or set
  `logic-protocol:*logic-backend*`.
- Relations are keywords. logic-protocol stratifies per relation, so each node of a compiled goal needs
  its own relation (`:criterion-N`).
- No float arithmetic anywhere: floats are read with `rational`.
- Conditions and restarts per CLHS 9: `optimize-not-accepted` is an `optimize-error`; the restarts
  `continue`, `use-value` and the protocol's `use-backend` are established with `restart-case` around the
  `error` call, so that they are associated with the condition.
- Keep 0.3.0 callers working: nothing exported changes its meaning; the existing 868 own tests and 457
  conformance tests stay green.
- Do not edit `tests/`, this file or the brief.

## Machine and tools (Windows)

- Lisp source (`.lisp`, `.asd`) is read and edited **only** through the `lisp-code` MCP server
  (`source-read`, `source-outline`, `source-find-*`, `edit`); no generic Read, grep, sed or PowerShell on
  those files. Paths for it are relative to `D:/work/cl-workspace/`.
- One named `lisp-image` connection per agent (name it after your step, e.g. `accept-solve`). `repl-spawn`
  with `command: "ros +Q run --"` and `directory` this repo, then set the source registry in the image:
  this checkout plus the newest version directory of each system under
  `C:/Users/egao1/.local/share/cl-repository/systems/` (logic-protocol 0.8.1, logic-backend-datalog 0.8.1,
  atomic-protocol, rove 0.15.1, rove-fixtures and what they need). Load, reproduce one case, edit,
  `repl-compile` the changed forms, rerun that case. No temporary scripts, no new process per change.
  `repl-disconnect` with kill before you return and check the process is gone.
- Shell commands go through `pwsh scripts/run_cmd.ps1 -- …` from `D:\work\cl-workspace`. `cl-repo` is
  `cl-repo.cmd`; never an extensionless launcher.
- Commits (the coordinator makes them; if you commit) end with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>` and carry no session ids.
