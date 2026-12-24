(defpackage #:optimize-protocol/conformance
  (:use #:cl #:rove #:optimize-protocol)
  (:export #:reference-backend
           #:run-conformance
           #:random-problem
           #:random-soft-problem
           #:random-session-script
           #:run-session-script
           #:random-quadratic-problem
           #:random-squared-problem
           #:*backend*))
