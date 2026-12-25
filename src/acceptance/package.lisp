(defpackage #:optimize-protocol/acceptance
  (:use #:cl #:optimize-protocol)
  (:export
   ;; the facts of an answer
   #:answer-facts
   #:+default-accuracy+
   ;; criteria
   #:criteria
   #:make-criteria
   #:criteria-rules
   #:criteria-facts
   #:criteria-goal
   #:extend-criteria
   #:*default-criteria*
   ;; judging
   #:judge
   #:judgement
   #:judgement-accepted-p
   #:judgement-solution
   #:judgement-status
   #:judgement-criteria
   #:judgement-facts
   #:judgement-results
   #:judgement-query
   #:judgement-explanation
   #:explain-judgement
   ;; accepting
   #:accept
   #:optimize-not-accepted
   #:optimize-not-accepted-judgement
   #:+default-coarseness-limit+
   ;; acceptance as the stop condition of a run (0.7.0)
   #:acceptance-test
   #:advance-until-accepted
   #:*bounded-criteria*))
