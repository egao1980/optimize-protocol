(in-package #:optimize-protocol/acceptance)

;;; Acceptance as the stop condition of an anytime run (0.7.0): the criteria
;;; that say whether an answer is good enough for its purpose are the
;;; criteria that stop the search. Nothing here decides acceptance: JUDGE
;;; does, by the logic. And the criteria for purposes that are about the
;;; distance to a proven bound.
;;;
;;; Rules of this file: no number is compared here, and there is no
;;; tolerance: good enough is rules, facts and a Boolean goal. Only what
;;; optimize-protocol exports is used (ADVANCE; the run is the caller's).

(defvar *bounded-criteria*
  (extend-criteria
   *default-criteria*
   :rules '((logic-protocol:rule (:bounded) :- (:measured :gap 0 ?lo ?hi)))
   :goal '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse))
           (:bounded)))
  "The default criteria and one more: the answer was measured against a
proven bound. It is *DEFAULT-CRITERIA* extended with the rule
  (rule (:bounded) :- (:measured :gap 0 ?lo ?hi))
and the goal
  (and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse)) (:bounded))
so an answer without a bound, which has no gap fact, is not accepted, and
the explanation says no (:measured :gap 0 ?lo ?hi). With it a purpose states
how far from proven is good enough as a fact: (:at-most :relative-gap 0
1/10), (:at-most :gap 0 5). Under *DEFAULT-CRITERIA* such a limit
contradicts nothing when the gap was not measured.")

(defun acceptance-test (&key (criteria *default-criteria*) accuracy facts)
  "A function of one argument, a solution, for the UNTIL of MAKE-RUN,
ADVANCE and SOLVE: true when (judge solution :criteria CRITERIA :accuracy
ACCURACY :facts FACTS) accepts it. What JUDGE would refuse of CRITERIA,
ACCURACY and FACTS whatever the solution is signalled when the function is
made, before any search: a TYPE-ERROR for an accuracy that is not NIL or a
non-negative real and for facts that are not a list, OPTIMIZE-SYNTAX-ERROR
for an estimate that is not a positive real, logic-protocol's own condition
for a rule or a fact it refuses."
  (check-purpose criteria accuracy facts)
  (lambda (solution)
    (judgement-accepted-p
     (judge solution :criteria criteria :accuracy accuracy :facts facts))))

(defun advance-until-accepted (run &key (criteria *default-criteria*) accuracy facts
                                     budget timeout)
  "ADVANCE RUN with (acceptance-test :criteria CRITERIA :accuracy ACCURACY
:facts FACTS) as its UNTIL, and BUDGET and TIMEOUT as given. Three values:
the answer as it stands, its judgement by the same criteria, accuracy and
facts (also when the advance ended for another reason, so it may say not
accepted), and the reason of the advance. The test is made first: what
ACCEPTANCE-TEST refuses is signalled before RUN is advanced, and RUN is as
it was."
  (let ((until (acceptance-test :criteria criteria :accuracy accuracy :facts facts)))
    (multiple-value-bind (solution reason)
        (advance run :budget budget :timeout timeout :until until)
      (values solution
              (judge solution :criteria criteria :accuracy accuracy :facts facts)
              reason))))
