(in-package #:optimize-protocol/tests)

;;; 0.5.0, optimize-protocol/acceptance: integer and unproven answers. No
;;; relation is new; there are four new kinds. :INTEGRALITY, per integer
;;; variable: how far its value is from an integer, with the limit 0.
;;; :BOUND, :GAP and :RELATIVE-GAP, per objective, when the solution has a
;;; bound: measured, with no limit of their own (the purpose states one).
;;; And one new default rule: a :FEASIBLE answer is an answer.

(defun unproven-answer (&rest keys &key (values '((a . 1) (b . 0) (c . 1))) &allow-other-keys)
  "ITEM-PROBLEM's {a c}, worth 8, not proven: the optimum is 9 and the
relaxation's 32/3."
  (apply #'make-solution (item-problem) :feasible :values values
         (loop for (key value) on keys by #'cddr
               unless (eq key :values) collect key and collect value)))

(defun mixed-problem ()
  "n an integer in [0, 5], y >= 0 real; cap: n + y <= 6; maximise n + y."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 5) (y :lower 0))
                :constraints '((:constraint cap (<= (+ n y) 6)))
                :objective '(:maximize (+ n y))))

(defun fact-of (solution kind subject)
  "The (lo hi) of the :MEASURED fact of KIND and SUBJECT; NIL when none."
  (cdddr (find-if (lambda (fact)
                    (and (eq (first fact) :measured)
                         (eq (second fact) kind)
                         (equal (third fact) subject)))
                  (answer-facts solution))))

;;; The facts

(deftest facts-of-an-unproven-integer-answer
  (ok (same-set-p (answer-facts (unproven-answer :bound 32/3))
                  '((:status :feasible) (:accuracy 0) (:exact)
                    (:measured :value a 1 1) (:measured :value b 0 0) (:measured :value c 1 1)
                    (:at-least :value a 0) (:at-most :value a 1)
                    (:at-least :value b 0) (:at-most :value b 1)
                    (:at-least :value c 0) (:at-most :value c 1)
                    (:measured :row weight 3 3) (:at-most :row weight 5)
                    (:measured :objective 0 8 8)
                    ;; an exact integer: on its limit
                    (:measured :integrality a 0 0) (:at-most :integrality a 0)
                    (:measured :integrality b 0 0) (:at-most :integrality b 0)
                    (:measured :integrality c 0 0) (:at-most :integrality c 0)
                    ;; the bound, the distance to it, and that over max(1, |8|)
                    (:measured :bound 0 32/3 32/3)
                    (:measured :gap 0 8/3 8/3)
                    (:measured :relative-gap 0 1/3 1/3)
                    ;; #16: a Boolean is expected to be of size 1, the row of its
                    ;; right-hand side, the objective 5a + 4b + 3c of the larger
                    ;; end of its range over the box, [0, 12]. Nothing of
                    ;; :integrality, :bound, :gap or :relative-gap.
                    (:expected :value a 1) (:coarseness :value a 0)
                    (:expected :value b 1) (:coarseness :value b 0)
                    (:expected :value c 1) (:coarseness :value c 0)
                    (:expected :row weight 5) (:coarseness :row weight 0)
                    (:expected :objective 0 12) (:coarseness :objective 0 0)))))

(deftest without-a-bound-nothing-is-measured-of-it
  (let ((facts (answer-facts (unproven-answer))))
    (ok (member '(:status :feasible) facts :test #'equal))
    (ok (member '(:measured :integrality b 0 0) facts :test #'equal))
    (ok (notany (lambda (fact) (member (second fact) '(:bound :gap :relative-gap))) facts))))

(deftest a-proven-answer-has-no-gap
  ;; :OPTIMAL: the bound is the objective, the gap facts are exactly [0, 0]
  (let ((solution (make-solution (item-problem) :optimal :values '((a . 1) (b . 1) (c . 0)))))
    (ok (equal (fact-of solution :bound 0) '(9 9)))
    (ok (equal (fact-of solution :gap 0) '(0 0)))
    (ok (equal (fact-of solution :relative-gap 0) '(0 0))))
  ;; an inexact one too, whatever the width of its objective
  (let ((solution (make-solution (plan-problem) :optimal :values '((x . 301/100) (y . 1))
                                                :exact-p nil :accuracy 1/100)))
    (ok (equal (fact-of solution :objective 0) '(109197/10000 111403/10000)))
    ;; the bound is a number of the answer: 1103/100 -+ 1103/10000
    (ok (equal (fact-of solution :bound 0) '(109197/10000 111403/10000)))
    (ok (equal (fact-of solution :gap 0) '(0 0)))
    (ok (equal (fact-of solution :relative-gap 0) '(0 0))))
  ;; a problem of real variables has no integrality facts
  (ok (notany (lambda (fact) (eq (second fact) :integrality))
              (answer-facts (exact-answer)))))

(deftest-parametrize integrality-is-the-distance-from-an-integer
    ((value accuracy lo hi)
     :rows '(;; exact
             (3 0 0 0)
             (12/5 0 2/5 2/5)
             (5/2 0 1/2 1/2)
             (13/5 0 2/5 2/5)
             ;; 12/5 -+ 12/5000: far from 2 and from 3
             (12/5 1/1000 497/1250 503/1250)
             ;; 30001/10000 -+ 30001/10000000: holds 3
             (30001/10000 1/1000 0 31001/10000000)
             ;; 5/2 -+ 1/40: holds the half
             (5/2 1/100 19/40 1/2)
             ;; 3 -+ 3/2: holds 2, 3 and 4, and the halves between
             (3 1/2 0 1/2)
             ;; below one the width is absolute: 2/5 -+ 1/10
             (2/5 1/10 3/10 1/2)
             ;; 1/100 -+ 1/10: holds 0
             (1/100 1/10 0 11/100)))
  (let ((solution (make-solution (mixed-problem) :optimal :values `((n . ,value) (y . 0))
                                                 :exact-p (zerop accuracy)
                                                 :accuracy accuracy)))
    (ok (equal (fact-of solution :integrality 'n) (list lo hi)))
    ;; only the integer variable
    (ok (null (fact-of solution :integrality 'y)))
    (ok (member '(:at-most :integrality n 0) (answer-facts solution) :test #'equal))))

(deftest-parametrize the-gap-of-intervals
    ((values accuracy bound objective bound-interval gap relative)
     :rows '(;; exact: points. 11/2 against 6: 1/2, over 11/2
             (((n . 5) (y . 1/2)) 0 6 (11/2 11/2) (6 6) (1/2 1/2) (1/11 1/11))
             ;; on the bound
             (((n . 5) (y . 1)) 0 6 (6 6) (6 6) (0 0) (0 0))
             ;; an objective below 1 in size: the gap over 1
             (((n . 0) (y . 1/2)) 0 6 (1/2 1/2) (6 6) (11/2 11/2) (11/2 11/2))
             ;; n = 5 -+ 1/20, y = 1/2 -+ 1/100: the objective in [272/50, 278/50];
             ;; the bound 6 -+ 6/100; apart by 5/50 at least, 31/50 at most
             (((n . 5) (y . 1/2)) 1/100 6 (136/25 139/25) (297/50 303/50)
              (19/50 31/50) (19/278 31/272))
             ;; intervals that meet: the gap may be 0
             (((n . 5) (y . 19/20)) 1/100 6 (589/100 601/100) (297/50 303/50)
              (0 17/100) (0 17/589))))
  (let ((solution (make-solution (mixed-problem) :feasible :values values
                                                 :exact-p (zerop accuracy) :accuracy accuracy
                                                 :bound bound)))
    (ok (equal (fact-of solution :objective 0) objective))
    (ok (equal (fact-of solution :bound 0) bound-interval))
    (ok (equal (fact-of solution :gap 0) gap))
    (ok (equal (fact-of solution :relative-gap 0) relative))))

(deftest a-bound-without-values-is-measured-alone
  ;; :BUDGET with the root's bound: the bound, and no gap
  (ok (same-set-p (answer-facts (make-solution (item-problem) :budget :bound 32/3))
                  '((:status :budget) (:accuracy 0) (:exact)
                    (:measured :bound 0 32/3 32/3)))))

;;; The default criteria

(deftest a-feasible-answer-is-an-answer
  (ok (member '(logic-protocol:rule (:answered) :- (:status :feasible))
              (criteria-rules *default-criteria*) :test #'equal))
  (ok (member '(logic-protocol:rule (:answered) :- (:status :optimal))
              (criteria-rules *default-criteria*) :test #'equal))
  ;; the goal is the one of 0.4.0
  (ok (equal (criteria-goal *default-criteria*)
             '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse)))))
  ;; with a bound or without: good enough by default
  (dolist (solution (list (unproven-answer) (unproven-answer :bound 32/3)))
    (let ((judgement (judge solution)))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (eq :feasible (judgement-status judgement)))
      (ok (equal (judgement-results judgement) (default-results)))))
  ;; :BUDGET is still no answer, with a bound or without
  (ok (null (judgement-accepted-p (judge (make-solution (item-problem) :budget :bound 32/3))))))

(deftest a-value-far-from-an-integer-is-contradicted
  ;; the relaxation's optimum, claimed: inside every row, outside the integers
  (let ((judgement (judge (make-solution (item-problem) :optimal
                                         :values '((a . 1) (b . 2/3) (c . 1))))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :contradicted t)))
    (ok (same-set-p (outside-of judgement) '((:integrality b)))))
  ;; 12/5 from a backend that states 1/1000
  (let ((judgement (judge (make-solution (mixed-problem) :feasible
                                         :values '((n . 12/5) (y . 0))
                                         :exact-p nil :accuracy 1/1000))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (same-set-p (outside-of judgement) '((:integrality n))))))

(deftest a-value-near-an-integer-is-good-enough
  ;; 30001/10000 at 1/1000: its interval holds 3, the limit lies inside
  (let ((solution (make-solution (mixed-problem) :optimal :values '((n . 30001/10000) (y . 1))
                                                 :exact-p nil :accuracy 1/1000)))
    (let ((judgement (judge solution)))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (member '(:integrality n) (crossing-of judgement) :test #'equal)))
    ;; unless the purpose is strict about integrality
    (let ((judgement (judge solution :facts '((:strict :integrality)))))
      (ok (null (judgement-accepted-p judgement)))
      (ok (equal (judgement-results judgement) (default-results :unsure t)))))
  ;; an exact integer is on its limit: strict or not
  (ok (eq t (judgement-accepted-p (judge (unproven-answer) :facts '((:strict :integrality)))))))

;;; The purpose: how far from proven is good enough

(deftest-parametrize the-purpose-as-a-limit-on-the-gap
    ((facts accepted)
     :rows '(;; the gap is 8/3, the relative gap 1/3
             (((:at-most :gap 0 3)) t)
             (((:at-most :gap 0 8/3)) t)
             (((:at-most :gap 0 1)) nil)
             (((:at-most :relative-gap 0 1/2)) t)
             (((:at-most :relative-gap 0 1/10)) nil)
             ;; a limit on the bound itself
             (((:at-most :bound 0 11)) t)
             (((:at-most :bound 0 10)) nil)))
  (let ((judgement (judge (unproven-answer :bound 32/3) :facts facts)))
    (ok (eq (judgement-accepted-p judgement) accepted))
    (ok (equal (judgement-results judgement) (default-results :contradicted (not accepted))))))

(deftest the-purpose-as-a-goal
  ;; proven or nothing
  (let ((proven (extend-criteria *default-criteria*
                                 :goal '(and (:status :optimal) (not (:contradicted))))))
    (ok (null (judgement-accepted-p (judge (unproven-answer :bound 32/3) :criteria proven))))
    (ok (eq t (judgement-accepted-p
               (judge (make-solution (item-problem) :optimal
                                     :values '((a . 1) (b . 1) (c . 0)))
                      :criteria proven)))))
  ;; A limit on what was not measured contradicts nothing: an answer
  ;; without a bound passes a gap limit. A purpose that needs the
  ;; measurement asks for it.
  (ok (eq t (judgement-accepted-p (judge (unproven-answer) :facts '((:at-most :gap 0 1))))))
  (let ((measured (extend-criteria *default-criteria*
                                   :goal '(and (:answered) (not (:contradicted))
                                               (:measured :gap 0 ?lo ?hi))
                                   :facts '((:at-most :gap 0 3)))))
    (ok (null (judgement-accepted-p (judge (unproven-answer) :criteria measured))))
    (ok (eq t (judgement-accepted-p (judge (unproven-answer :bound 32/3) :criteria measured))))
    ;; a proven answer has the measurement: 0
    (ok (eq t (judgement-accepted-p
               (judge (make-solution (item-problem) :optimal
                                     :values '((a . 1) (b . 1) (c . 0)))
                      :criteria measured))))))

(deftest the-explanation-of-an-unproven-answer
  (let ((text (judgement-explanation (judge (unproven-answer :bound 32/3)))))
    (ok (eql 0 (search "accepted: status :feasible, accuracy 0" text))))
  (let ((text (judgement-explanation
               (judge (unproven-answer :bound 32/3) :facts '((:at-most :gap 0 1))))))
    (ok (eql 0 (search "not accepted: status :feasible, accuracy 0" text)))
    (ok (mentions-p text
                    "held (:answered)"
                    "failed (not (:contradicted))"
                    "(:measured :gap 0 8/3 8/3)"
                    "(:at-most :gap 0 1)")))
  (let ((text (judgement-explanation
               (judge (make-solution (item-problem) :optimal
                                     :values '((a . 1) (b . 2/3) (c . 1)))))))
    (ok (mentions-p text
                    "failed (not (:contradicted))"
                    "(:measured :integrality b 1/3 1/3)"
                    "(:at-most :integrality b 0)"))))

(deftest accept-returns-a-feasible-answer
  (let ((solution (unproven-answer :bound 32/3)))
    (ok (eq (accept solution) solution))
    (ok (signals (setf *sink* (accept solution :facts '((:at-most :gap 0 1))))
                 'optimize-not-accepted))))
