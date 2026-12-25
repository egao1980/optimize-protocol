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
           #:random-integer-problem
           #:random-zero-one-problem
           #:*backend*
           ;; the heuristic suite (0.7.0)
           #:*heuristic-relative-gap*
           #:*heuristic-budget*))

(defpackage #:optimize-protocol/conformance/accepted
  (:use #:cl #:rove #:optimize-protocol #:optimize-protocol/acceptance)
  (:import-from #:optimize-protocol/conformance
                #:*backend*
                #:reference-backend
                #:random-problem
                #:random-quadratic-problem
                #:random-integer-problem))

(defpackage #:optimize-protocol/conformance/heuristic
  (:use #:cl #:rove #:optimize-protocol #:optimize-protocol/acceptance)
  (:import-from #:optimize-protocol/conformance
                #:*backend*
                #:*heuristic-relative-gap*
                #:*heuristic-budget*
                #:reference-backend
                #:random-integer-problem
                #:random-zero-one-problem))
