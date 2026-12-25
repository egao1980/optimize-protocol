(defpackage #:optimize-protocol
  (:nicknames #:stack-optimize)
  (:use #:cl)
  (:export
   ;; the problem
   #:make-problem
   #:problem-variables
   #:problem-constraints
   #:problem-objective
   #:problem-levels
   #:problem-violation
   #:problem-form
   #:read-problem
   #:variable-name
   #:variable-lower
   #:variable-upper
   #:variable-kind
   ;; normal forms
   #:linear-form
   #:quadratic-form
   #:problem-rows
   #:problem-soft-rows
   #:problem-objective-terms
   #:problem-objective-stages
   #:problem-requirements
   #:problem-convex-p
   #:restrict-problem
   #:problem-satisfied-p
   #:problem-violations
   #:problem-violation-totals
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
   #:solution-violations
   #:solution-duals
   #:solution-certificate
   #:solution-exact-p
   ;; sessions
   #:make-session
   #:session-backend
   #:session-problem
   #:add-constraint
   #:remove-constraint
   #:add-variable
   #:remove-variable
   #:add-edit-variable
   #:remove-edit-variable
   #:session-edit-variables
   #:suggest-value
   #:update
   #:session-status
   #:session-values
   #:session-value
   #:session-infeasible-core
   ;; for backends
   #:backend-solve
   #:backend-capabilities
   #:backend-infeasible-core
   #:make-solution
   #:signal-budget-exceeded
   #:use-backend
   #:session
   #:backend-session
   #:session-change
   #:session-solve
   ;; conditions
   #:optimize-error
   #:optimize-syntax-error
   #:optimize-syntax-error-form
   #:optimize-syntax-error-reason
   #:optimize-no-backend
   #:optimize-unsupported
   #:optimize-unsupported-backend
   #:optimize-unsupported-missing
   #:optimize-non-convex
   #:optimize-non-convex-objective
   #:optimize-non-convex-direction
   #:optimize-budget-exceeded
   #:optimize-budget-exceeded-budget
   #:optimize-session-error
   #:optimize-session-error-session
   #:optimize-session-error-reason
   #:optimize-session-error-datum
   #:solution-accuracy
   #:problem-integer-variables
   #:problem-integral-p
   #:solution-bound
   #:solution-gap
   ;; the region of a problem (0.6.0)
   #:problem-region
   #:implied-bounds
   #:entails-p
   #:check-entailment
   #:project
   #:backend-implied-bounds
   #:backend-entails-p
   #:backend-project))
