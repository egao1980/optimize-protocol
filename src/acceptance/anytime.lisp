(in-package #:optimize-protocol/acceptance)

;;; Acceptance as the stop condition of an anytime run (0.7.0): the criteria
;;; that say whether an answer is good enough for its purpose are the
;;; criteria that stop the search. Nothing here decides acceptance: JUDGE
;;; does, by the logic. And the criteria for purposes that are about the
;;; distance to a proven bound.
;;;
;;; Contract commit: stubs. The lambda lists and the docstrings are final.

(defvar *bounded-criteria* nil
  "The default criteria and one more: the answer was measured against a
proven bound. It is *DEFAULT-CRITERIA* extended with the rule
  (rule (:bounded) :- (:measured :gap 0 ?lo ?hi))
and the goal
  (and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse)) (:bounded))
so an answer without a bound, which has no gap fact, is not accepted, and
the explanation says no (:measured :gap 0 ?lo ?hi). With it a purpose states
how far from proven is good enough as a fact: (:at-most :relative-gap 0
1/10), (:at-most :gap 0 5). Under *DEFAULT-CRITERIA* such a limit
contradicts nothing when the gap was not measured. Contract commit: NIL.")

(defun acceptance-test (&key (criteria *default-criteria*) accuracy facts)
  "A function of one argument, a solution, for the UNTIL of MAKE-RUN,
ADVANCE and SOLVE: true when (judge solution :criteria CRITERIA :accuracy
ACCURACY :facts FACTS) accepts it. The criteria are checked when the
function is made only as MAKE-CRITERIA checked them; what JUDGE signals for
them, it signals when the function is called."
  (declare (ignore criteria accuracy facts))
  (error "~S is not implemented in the contract commit" 'acceptance-test))

(defun advance-until-accepted (run &key (criteria *default-criteria*) accuracy facts
                                     budget timeout)
  "ADVANCE RUN with (acceptance-test :criteria CRITERIA :accuracy ACCURACY
:facts FACTS) as its UNTIL, and BUDGET and TIMEOUT as given. Three values:
the answer as it stands, its judgement by the same criteria, accuracy and
facts (also when the advance ended for another reason, so it may say not
accepted), and the reason of the advance."
  (declare (ignore run criteria accuracy facts budget timeout))
  (error "~S is not implemented in the contract commit" 'advance-until-accepted))
