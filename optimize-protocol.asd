(defsystem "optimize-protocol"
  :version "0.4.0"
  :description "Linear and convex quadratic optimisation problems as data, solve, statuses, duals, infeasibility cores and checkable certificates behind a CLOS solver protocol (stack-optimize)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ()
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "conditions")
               (:file "expression")
               (:file "convex")
               (:file "problem")
               (:file "solution")
               (:file "certificate")
               (:file "solve")
               (:file "stages")
               (:file "session"))
  :in-order-to ((test-op (test-op "optimize-protocol/tests"))))

(defsystem "optimize-protocol/acceptance"
  :version "0.4.0"
  :description "Acceptance criteria for an answer: interval facts of its values, rows and objectives, criteria as Datalog rules and a Boolean goal, a judgement with its explanation"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol"
               (:version "logic-protocol" "0.8.1")
               (:version "logic-backend-datalog" "0.8.1"))
  :serial t
  :pathname "src/acceptance"
  :components ((:file "package")
               (:file "interval")
               (:file "facts")
               (:file "criteria")
               (:file "judge")
               (:file "accept")))

(defsystem "optimize-protocol/conformance"
  :version "0.4.0"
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
               (:file "accepted")))

(defsystem "optimize-protocol/tests"
  :version "0.4.0"
  :description "optimize-protocol's own tests, and the conformance suite on the reference backend"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("optimize-protocol"
               "optimize-protocol/acceptance"
               "optimize-protocol/conformance"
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
               (:file "main"))
  :perform (test-op (o c)
                    (unless (symbol-call :optimize-protocol/tests
                                         :run-with-reference-backend)
                      (error "tests failed for ~A" (component-name c)))))
