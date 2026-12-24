(defpackage #:optimize-protocol/conformance
  (:use #:cl #:rove #:optimize-protocol)
  (:export #:reference-backend
           #:run-conformance
           #:random-problem
           #:*backend*))
