(defpackage #:optimize-protocol
  (:nicknames #:stack-optimize)
  (:use #:cl)
  (:export
   ;; the problem
   #:make-problem
   #:problem-variables
   #:problem-constraints
   #:problem-objective
   #:problem-form
   #:read-problem
   #:variable-name
   #:variable-lower
   #:variable-upper
   #:variable-kind
   ;; normal forms
   #:linear-form
   #:problem-rows
   #:problem-objective-terms
   #:problem-requirements
   #:restrict-problem
   ;; solving
   #:*optimize-backend*
   #:default-backend
   #:solve
   #:infeasible-core
   #:check-certificate
   ;; solutions
   #:solution-problem
   #:solution-status
   #:solution-values
   #:solution-value
   #:solution-objective
   #:solution-duals
   #:solution-certificate
   #:solution-exact-p
   ;; for backends
   #:backend-solve
   #:backend-capabilities
   #:backend-infeasible-core
   #:make-solution
   #:signal-budget-exceeded
   #:use-backend
   ;; conditions
   #:optimize-error
   #:optimize-syntax-error
   #:optimize-syntax-error-form
   #:optimize-syntax-error-reason
   #:optimize-no-backend
   #:optimize-unsupported
   #:optimize-unsupported-backend
   #:optimize-unsupported-missing
   #:optimize-budget-exceeded
   #:optimize-budget-exceeded-budget))
