---
system: optimize-protocol
test-system: optimize-protocol/tests
brief: ../lane-cl-stack-optimize-op3-4e9a/docs/capabilities/optimize.md
---

# optimize-protocol 0.5.0, second part: the accuracy of staged answers (#15) and coarseness relative to an estimate (#16)

Implement the subsection **"Accuracy of staged answers and coarseness relative to an estimate
(optimize-protocol#15, #16)"** of the brief's section "OP3 contract: optimize-protocol 0.5.0,
optimize-backend-simplex 0.2.0". That subsection is the contract and every line of it is a locked
decision. 0.5.0 is not published yet: both issues go into it. The first part of 0.5.0 (integer and
Boolean variables, `:feasible`, the SAT bridge) is built and stays as it is.

The tests are the spec where the text is silent:

- `tests/staged-accuracy.lisp` (#15): a stand-in backend that states an accuracy per call, through the
  public backend protocol; a problem with a soft row and one with `:lex`; the coarsest accuracy; NIL when
  an inexact stage states none; exact stays 0; every status a staged solve returns; `answer-facts` and
  `judge` on the staged answer.
- `tests/coarseness.lisp` (#16): the derived estimates per kind, the coarseness worked by hand, the
  default limit and its constant, the two rules as data, stricter and looser limits, stated estimates
  (through `judge :facts`, through the facts of criteria, through `accept`), a refused estimate, the
  reproduction of #16 with its explanation, honestly large values, exact answers, the quantities
  without an estimate and their line in the explanation.
- `tests/acceptance.lisp`, `tests/integer-acceptance.lisp`: nine existing tests whose expectation this
  slice changes were changed in the contract commit (its message lists each one, old and new).

`asdf:test-system "optimize-protocol"` is the one verdict: own tests, both suites on the reference
backend, the accepted suite on five stand-ins (three must fail), the bridge tests. At the contract
commit 94 own tests fail (85 new ones and the 9 changed); everything else passes.

## What to build

1. **`optimize-protocol`** (`src/stages.lisp`), #15: `solve-by-stages` carries the accuracy. The solution
   it returns states the coarsest `solution-accuracy` over the stage answers it was built from (the
   answer that ended the solve included); NIL as soon as one inexact stage answer stated none; 0 when
   every answer was exact. For every status it returns. `make-solution` and `solution-accuracy` do not
   change. No new dependency in this system.
2. **`optimize-protocol/acceptance`** (`src/acceptance/`), #16:
   - `answer-facts`: per measured quantity of the kinds `:value`, `:row` and `:objective`, either
     `(:expected KIND SUBJECT E)` with `(:coarseness KIND SUBJECT R)`, or `(:no-estimate KIND SUBJECT)`.
     The three derivations of the brief, from the problem's public readers (`problem-rows`,
     `problem-soft-rows`, `problem-objective-stages`). The objective's range over the box uses the
     interval arithmetic that measures the objective: do not write a second one.
   - `judge` (and so `accept`): the estimates stated among the criteria's facts and `:facts` replace the
     derived ones, each with its coarseness; an estimate that is not a positive real is an
     `optimize-syntax-error` with the fact as its form.
   - `*default-criteria*`: the fact `(:coarseness-limit 1)` and the two rules `:wide` and
     `(:coarse) :- (:wide ?k ?s)`, written as in the brief. The goal is unchanged.
   - `+default-coarseness-limit+` is exported and defined already (the stub of this contract, in
     `src/acceptance/criteria.lisp`); `*default-criteria*` should state its fact from it.
   - The explanation: the last line `  no estimate, not judged for coarseness: KIND SUBJECT, …`, with
     the order the brief gives. The lines under a failed `(not (:coarse))` are logic-protocol's proof, as
     for every failed `(not ATOM)`: nothing is written by hand there.
3. **README**: in the 0.5.0 section, the accuracy of a staged solution, the estimate facts, the default
   limit with one explanation text (the reproduction of #16) and the line for quantities without an
   estimate; in the changelog, add these two issues to the 0.5.0 entry. Update any explanation text or
   fact set the README shows that this slice changes.
4. Versions: every system in `optimize-protocol.asd` says 0.5.0. Keep them.

## Rules of this slice

- **The verdict is logic-protocol's.** Coarseness is decided by the two rules, as data, on
  `logic-backend-datalog`, as every criterion since 0.4.0. Lisp measures, derives the estimates,
  computes the ratio `R` and prints. No `cond` chain, table or comparison in Lisp that decides whether
  an answer is coarse or accepted; no ratio limit anywhere but the fact. (Arithmetic is in Lisp because
  logic-protocol has none in rule bodies, logic-protocol#34.)
- **Public interface only, between systems.** `optimize-protocol/acceptance` is another system than
  `optimize-protocol`: it uses only what `optimize-protocol` exports, and only what `logic-protocol` and
  `logic-backend-datalog` export. The types `problem` and `solution` are not exported
  (optimize-protocol#14): do not name them from another system. No `pkg::name`, no `find-symbol`, no
  private slots. If an export is missing, stop and say so in `notes.md`; do not work around it.
- **Conditions** per CLHS 9. The refused estimate is the existing `optimize-syntax-error` (form: the
  fact; a reason string). `judge` still never signals for an answer that is not accepted.
- No float arithmetic: floats are read with `rational`.
- Keep 0.4.0 callers working: nothing exported is renamed, no lambda list changes, no relation or kind
  changes meaning. The accepted conformance suite keeps `(:accuracy-limit 1/1000)` and must give the
  same verdicts on the reference backend and on the five stand-ins.
- Do not edit `tests/` (the conformance suites under `tests/conformance/` included), this file or the
  brief. A test you believe is wrong: say so in `notes.md`.

## Machine and tools (Windows)

- Lisp source (`.lisp`, `.asd`) is read and edited **only** through the `lisp-code` MCP server
  (`source-read`, `source-outline`, `source-find-*`, `edit`); no generic Read, grep, sed, `git diff` or
  PowerShell on those files. Paths for it are relative to `D:/work/cl-workspace/`.
- One named `lisp-image` connection per agent (name it after your step, e.g. `op3b-solve`); pass
  `connection` on every call. `repl-spawn` with `command: "ros +Q run --"` and `directory` this repo,
  then set the source registry in the image: this checkout plus the newest version directory of each
  system under `C:/Users/egao1/.local/share/cl-repository/systems/` (logic-protocol 0.8.1,
  logic-backend-datalog 0.8.1, sat-protocol 0.7.1, sat-backend-cdcl 0.5.1, rove 0.15.1, rove-fixtures
  and what they need; leave the store's `optimize-protocol` out). Forward slashes in paths. Load,
  reproduce one case, edit, `repl-compile` the changed forms, rerun that case. No temporary scripts, no
  new process per change. A call that runs past about 50 seconds becomes a job: `job-wait` for it, do not
  start it again. `repl-disconnect` with kill before you return and check the process is gone.
- The own tests take a few seconds (`rove:run-suite '#:optimize-protocol/tests`); the whole verdict
  (`optimize-protocol/tests:run-with-reference-backend`) a little over a minute. Run one test while you
  work (`rove:run-test`) and the whole verdict at the end.
- Shell commands go through `pwsh scripts/run_cmd.ps1 -- …` from `D:\work\cl-workspace`. `cl-repo` is
  `cl-repo.cmd`; never an extensionless launcher.
- Commits (the coordinator makes them; if you commit) end with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>` and carry no session ids.
