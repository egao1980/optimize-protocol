(defpackage #:optimize-protocol/sat
  (:use #:cl #:optimize-protocol)
  (:local-nicknames (#:sat #:sat-protocol))
  (:export
   ;; the backend
   #:sat-bridge-backend
   #:sat-bridge-backend-sat-backend
   #:sat-bridge-backend-strategy
   ;; a problem that is not 0-1
   #:optimize-not-zero-one
   #:optimize-not-zero-one-variable
   #:optimize-not-zero-one-reason
   ;; the two directions, as data
   #:pseudo-boolean
   #:problem-pseudo-boolean
   #:pseudo-boolean-formula
   #:pseudo-boolean-named
   #:pseudo-boolean-objective
   #:pseudo-boolean-values
   #:pseudo-boolean-cost
   #:pseudo-boolean-problem))
