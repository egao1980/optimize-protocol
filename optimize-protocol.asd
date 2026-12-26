(defsystem "optimize-protocol"
  :version "0.9.0"
  :description "Linear and convex quadratic optimisation problems as data, solve, statuses, duals, infeasibility cores and checkable certificates behind a CLOS solver protocol (stack-optimize)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ()
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "conditions")
               (:file "random")
               (:file "expression")
               (:file "convex")
               (:file "problem")
               (:file "solution")
               (:file "moves")
               (:file "certificate")
               (:file "solve")
               (:file "stages")
               (:file "run")
               (:file "session")
               (:file "region"))
  :in-order-to ((test-op (test-op "optimize-protocol/tests"))))

(defsystem "optimize-protocol/acceptance"
  :version "0.9.0"
  :description "Acceptance criteria for an answer: interval facts of its values, rows and objectives, criteria as Datalog rules and a Boolean goal, a judgement with its explanation"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol"
               (:version "logic-protocol" "0.9.0")
               (:version "logic-backend-datalog" "0.8.1"))
  :serial t
  :pathname "src/acceptance"
  :components ((:file "package")
               (:file "interval")
               (:file "facts")
               (:file "criteria")
               (:file "judge")
               (:file "accept")
               (:file "anytime")))

(defsystem "optimize-protocol/conformance"
  :version "0.9.0"
  :description "The conformance suite every optimize-protocol backend runs on itself, and the brute-force reference backend (the oracle)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol" "optimize-protocol/acceptance" (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests/conformance"
  :components ((:file "package")
               (:file "reference")
               (:file "generate")
               (:file "suite")
               (:file "strengths")
               (:file "sessions")
               (:file "quadratic")
               (:file "accepted")
               (:file "integer")
               (:file "accepted-integer")
               (:file "region")
               (:file "heuristic")
               (:file "heuristic-laws")))

(defsystem "optimize-protocol/sat"
  :version "0.9.0"
  :description "The bridge to sat-protocol: a 0-1 problem answered by a pseudo-Boolean MINIMIZE, with cores, and a pseudo-Boolean MINIMIZE as a 0-1 problem"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol"
               (:version "sat-protocol" "0.6.1")
               (:version "sat-backend-cdcl" "0.5.0"))
  :serial t
  :pathname "src/sat"
  :components ((:file "package")
               (:file "bridge")
               (:file "to-sat")
               (:file "from-sat")
               (:file "backend")))

(defsystem "optimize-protocol/sat/tests"
  :version "0.9.0"
  :description "The tests of optimize-protocol/sat, against the reference backend"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol"
               "optimize-protocol/sat"
               "optimize-protocol/conformance"
               (:version "sat-protocol" "0.6.1")
               (:version "sat-backend-cdcl" "0.5.0")
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests/sat"
  :components ((:file "package")
               (:file "bridge")))

(defsystem "optimize-protocol/tests"
  :version "0.9.0"
  :description "optimize-protocol's own tests, the conformance suite on the reference backend, and the tests of the SAT bridge"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol"
               "optimize-protocol/acceptance"
               "optimize-protocol/conformance"
               "optimize-protocol/sat/tests"
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests"
  :components ((:file "package")
               (:file "grammar")
               (:file "problem")
               (:file "solution")
               (:file "certificate")
               (:file "solve")
               (:file "strengths")
               (:file "stages")
               (:file "sessions")
               (:file "session-backend")
               (:file "quadratic")
               (:file "violation")
               (:file "non-convex")
               (:file "squared-stages")
               (:file "kkt")
               (:file "quadratic-sessions")
               (:file "accuracy")
               (:file "acceptance")
               (:file "noisy-backend")
               (:file "integer")
               (:file "feasible")
               (:file "integer-certificate")
               (:file "integer-stages")
               (:file "integer-acceptance")
               (:file "integer-backend")
               (:file "staged-accuracy")
               (:file "coarseness")
               (:file "region")
               (:file "bounds")
               (:file "entailment")
               (:file "check-entailment")
               (:file "project")
               (:file "region-cost")
               (:file "proven")
               (:file "black-box")
               (:file "random")
               (:file "moves")
               (:file "runs")
               (:file "climber")
               (:file "anytime")
               (:file "anytime-acceptance")
               (:file "review-bounds")
               (:file "review-runs")
               (:file "review-numbers")
               (:file "review-sessions")
               (:file "review-acceptance")
               (:file "review-climbers")
               (:file "bounded-refuted")
               (:file "with-solution")
               (:file "main"))
  :perform (test-op (o c)
                    (unless (symbol-call :optimize-protocol/tests
                                         :run-with-reference-backend)
                      (error "tests failed for ~A" (component-name c)))))
