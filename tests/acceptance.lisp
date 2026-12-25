(in-package #:optimize-protocol/tests)

;;; 0.4.0, optimize-protocol/acceptance: is an answer good enough for what
;;; it is for? The facts of an answer are intervals of its values, rows and
;;; objectives; acceptance criteria are Datalog rules and a Boolean goal
;;; over those facts; a judgement says whether the goal holds and why.
;;;
;;; The answers here are made with MAKE-SOLUTION: no backend runs.

(defvar *acceptance-sink* nil
  "Where calls that must signal put their value, so that no compiler drops
them.")

(defun same-set-p (left right)
  "True when LEFT and RIGHT hold the same elements (EQUAL), each once."
  (and (= (length left) (length right))
       (null (set-difference left right :test #'equal))
       (null (set-difference right left :test #'equal))))

(defun plan-problem ()
  "Maximise 3x + 2y on cap: x + y <= 4, mix: x + 3y <= 9, 0 <= x <= 3,
y >= 0. The optimum is 11 at (3 1), where cap and the upper bound of x are
tight."
  (make-problem :variables '((x :lower 0 :upper 3) (y :lower 0))
                :constraints '((:constraint cap (<= (+ x y) 4))
                               (:constraint mix (<= (+ x (* 3 y)) 9)))
                :objective '(:maximize (+ (* 3 x) (* 2 y)))))

(defun exact-answer (&optional (problem (plan-problem)))
  (make-solution problem :optimal :values '((x . 3) (y . 1))))

(defun near-answer (&optional (problem (plan-problem)))
  "The optimum missed by 1/100 in x, from a backend that states the
accuracy 1/100: x is a little above its upper bound and cap a little over."
  (make-solution problem :optimal :values '((x . 301/100) (y . 1))
                                  :exact-p nil :accuracy 1/100))

(defun outside-of (judgement)
  "((kind subject) ...) of the quantities JUDGEMENT finds :OUTSIDE."
  (mapcar (lambda (answer)
            (list (cdr (assoc '?k answer)) (cdr (assoc '?s answer))))
          (judgement-query judgement '(:outside ?k ?s))))

(defun crossing-of (judgement)
  (mapcar (lambda (answer)
            (list (cdr (assoc '?k answer)) (cdr (assoc '?s answer))))
          (judgement-query judgement '(:crossing ?k ?s))))

(defun default-results (&key (answered t) (contradicted nil) (unsure nil) (coarse nil))
  "JUDGEMENT-RESULTS under the default criteria."
  `(((:answered) . ,answered)
    ((not (:contradicted)) . ,(not contradicted))
    ((not (:unsure)) . ,(not unsure))
    ((not (:coarse)) . ,(not coarse))))

;;; The facts of an answer

(deftest facts-of-an-exact-answer-are-points
  (ok (same-set-p (answer-facts (exact-answer))
                  '((:status :optimal) (:accuracy 0) (:exact)
                    (:measured :value x 3 3) (:measured :value y 1 1)
                    (:at-least :value x 0) (:at-most :value x 3)
                    (:at-least :value y 0)
                    (:measured :row cap 4 4) (:at-most :row cap 4)
                    (:measured :row mix 6 6) (:at-most :row mix 9)
                    (:measured :objective 0 11 11)
                    ;; since 0.5.0: proven, so the bound is the objective and the gap 0
                    (:measured :bound 0 11 11)
                    (:measured :gap 0 0 0)
                    (:measured :relative-gap 0 0 0)
                    ;; since 0.5.0 (#16): the expected size of each quantity the
                    ;; problem gives one for, and the half-width of its interval
                    ;; over it, 0 for a point. y has no upper bound, and the
                    ;; objective mentions y: no estimate.
                    (:expected :value x 3) (:coarseness :value x 0)
                    (:no-estimate :value y)
                    (:expected :row cap 4) (:coarseness :row cap 0)
                    (:expected :row mix 9) (:coarseness :row mix 0)
                    (:no-estimate :objective 0)))))

(deftest facts-of-an-inexact-answer-are-intervals
  ;; x = 301/100 at 1/100: 301/100 -+ 301/10000. y = 1: 1 -+ 1/100.
  ;; cap = x + y, mix = x + 3y, the objective 3x + 2y, end by end.
  (ok (same-set-p (answer-facts (near-answer))
                  '((:status :optimal) (:accuracy 1/100)
                    (:measured :value x 29799/10000 30401/10000)
                    (:measured :value y 99/100 101/100)
                    (:at-least :value x 0) (:at-most :value x 3)
                    (:at-least :value y 0)
                    (:measured :row cap 39699/10000 40501/10000) (:at-most :row cap 4)
                    (:measured :row mix 59499/10000 60701/10000) (:at-most :row mix 9)
                    (:measured :objective 0 109197/10000 111403/10000)
                    ;; since 0.5.0: the bound of a proven answer is its objective,
                    ;; 1103/100 -+ 1103/10000, and the gap 0
                    (:measured :bound 0 109197/10000 111403/10000)
                    (:measured :gap 0 0 0)
                    (:measured :relative-gap 0 0 0)
                    ;; since 0.5.0 (#16): the half-width over the expected size.
                    ;; x: 301/10000 over 3. cap: 401/10000 over 4. mix:
                    ;; 601/10000 over 9.
                    (:expected :value x 3) (:coarseness :value x 301/30000)
                    (:no-estimate :value y)
                    (:expected :row cap 4) (:coarseness :row cap 401/40000)
                    (:expected :row mix 9) (:coarseness :row mix 601/90000)
                    (:no-estimate :objective 0)))))

(deftest the-width-of-a-value-is-relative-above-one-and-absolute-below
  (let* ((problem (make-problem :variables '(big small negative zero)))
         (facts (answer-facts
                 (make-solution problem :optimal
                                :values '((big . 200) (small . 1/2)
                                          (negative . -4) (zero . 0))
                                :exact-p nil :accuracy 1/100))))
    (ok (same-set-p facts
                    '((:status :optimal) (:accuracy 1/100)
                      (:measured :value big 198 202)
                      (:measured :value small 49/100 51/100)
                      (:measured :value negative -101/25 -99/25)
                      (:measured :value zero -1/100 1/100)
                      ;; since 0.5.0 (#16): free variables have no estimate
                      (:no-estimate :value big) (:no-estimate :value small)
                      (:no-estimate :value negative) (:no-estimate :value zero))))))

(deftest the-accuracy-of-the-facts
  (let ((problem (plan-problem)))
    ;; the solution's own
    (ok (member '(:accuracy 1/100) (answer-facts (near-answer problem)) :test #'equal))
    ;; the caller's, which wins, also over an exact answer
    (ok (member '(:accuracy 1/1000) (answer-facts (near-answer problem) :accuracy 1/1000)
                :test #'equal))
    (ok (member '(:measured :value x 2997/1000 3003/1000)
                (answer-facts (exact-answer problem) :accuracy 1/1000)
                :test #'equal))
    ;; an exact answer stays marked exact whatever accuracy the caller reads it with
    (ok (member '(:exact) (answer-facts (exact-answer problem) :accuracy 1/1000)
                :test #'equal))
    ;; inexact and not stated: the default
    (ok (eql +default-accuracy+ 1/1000000))
    (ok (member '(:accuracy 1/1000000)
                (answer-facts (make-solution problem :optimal
                                                     :values '((x . 3) (y . 1))
                                                     :exact-p nil))
                :test #'equal))
    ;; a float is read as a rational
    (ok (member '(:accuracy 1/2) (answer-facts (near-answer problem) :accuracy 0.5d0)
                :test #'equal))
    (ok (signals (setf *acceptance-sink* (answer-facts (near-answer problem) :accuracy -1))
                 'type-error))
    (ok (signals (setf *acceptance-sink* (answer-facts (near-answer problem) :accuracy :fine))
                 'type-error))))

(deftest an-answer-without-values-has-only-its-status
  (let ((problem (plan-problem)))
    (ok (same-set-p (answer-facts (make-solution problem :infeasible))
                    '((:status :infeasible) (:accuracy 0) (:exact))))
    (ok (same-set-p (answer-facts (make-solution problem :unbounded))
                    '((:status :unbounded) (:accuracy 0) (:exact))))
    (ok (same-set-p (answer-facts (make-solution problem :budget :exact-p nil
                                                                  :accuracy 1/1000))
                    '((:status :budget) (:accuracy 1/1000))))))

(deftest rows-and-their-limits
  ;; an equality has both limits, >= the lower one; a bare relation has its
  ;; position as id; a row without terms measures 0; a problem with no
  ;; objective has no objective fact
  (let* ((problem (make-problem :variables '(x y)
                                :constraints '((:constraint sum (= (+ x y) 10))
                                               (>= (- x y) 2)
                                               (<= 1 2)
                                               (:constraint twice (<= (* 2 x) (+ y 9))))))
         (facts (answer-facts (make-solution problem :optimal :values '((x . 6) (y . 4))))))
    (ok (same-set-p facts
                    '((:status :optimal) (:accuracy 0) (:exact)
                      (:measured :value x 6 6) (:measured :value y 4 4)
                      (:measured :row sum 10 10) (:at-least :row sum 10) (:at-most :row sum 10)
                      (:measured :row 1 2 2) (:at-least :row 1 2)
                      (:measured :row 2 0 0) (:at-most :row 2 1)
                      (:measured :row twice 8 8) (:at-most :row twice 9)
                      ;; since 0.5.0 (#16): a row is expected to be of the size
                      ;; of its right-hand side; free variables have no estimate
                      (:no-estimate :value x) (:no-estimate :value y)
                      (:expected :row sum 10) (:coarseness :row sum 0)
                      (:expected :row 1 2) (:coarseness :row 1 0)
                      (:expected :row 2 1) (:coarseness :row 2 0)
                      (:expected :row twice 9) (:coarseness :row twice 0))))))

(deftest a-negative-coefficient-turns-the-interval
  (let* ((problem (make-problem :variables '(x y)
                                :constraints '((:constraint gap (>= (- x (* 2 y)) 0)))))
         (facts (answer-facts (make-solution problem :optimal :values '((x . 10) (y . 5))
                                                              :exact-p nil :accuracy 1/10))))
    ;; x in [9, 11], y in [9/2, 11/2]: x - 2y in [9 - 11, 11 - 9]
    (ok (member '(:measured :row gap -2 2) facts :test #'equal))
    (ok (member '(:at-least :row gap 0) facts :test #'equal))))

(deftest soft-rows-are-measured-and-have-no-limit
  (let* ((problem (make-problem :variables '((width :lower 0))
                                :constraints '((:constraint fits (<= width 800))
                                               (:constraint wide (= width 900) :strength :weak))))
         (facts (answer-facts (make-solution problem :optimal :values '((width . 800))))))
    (ok (same-set-p facts
                    '((:status :optimal) (:accuracy 0) (:exact)
                      (:measured :value width 800 800) (:at-least :value width 0)
                      (:measured :row fits 800 800) (:at-most :row fits 800)
                      (:measured :row wide 800 800) (:soft :row wide)
                      ;; since 0.5.0 (#16): a soft row has an estimate as any row
                      (:no-estimate :value width)
                      (:expected :row fits 800) (:coarseness :row fits 0)
                      (:expected :row wide 900) (:coarseness :row wide 0))))))

(deftest one-objective-fact-per-objective
  (let* ((problem (make-problem :variables '(x y)
                                :constraints '((:constraint cap (<= (+ x y) 4)))
                                :objective '(:lex (:maximize x) (:minimize (+ y 1)))))
         (facts (answer-facts (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                              :exact-p nil :accuracy 1/4))))
    ;; x in [3, 5], y in [-1/4, 1/4]
    (ok (member '(:measured :objective 0 3 5) facts :test #'equal))
    (ok (member '(:measured :objective 1 3/4 5/4) facts :test #'equal))))

(deftest a-quadratic-objective-is-measured-term-by-term
  ;; (x - 3)^2 is x^2 - 6x + 9 in normal form. x = 1 at 1/10 is [9/10, 11/10]:
  ;; x^2 in [81/100, 121/100], -6x in [-66/10, -54/10].
  (let* ((problem (make-problem :variables '(x)
                                :objective '(:minimize (square (- x 3)))))
         (facts (answer-facts (make-solution problem :optimal :values '((x . 1))
                                                              :exact-p nil :accuracy 1/10))))
    (ok (member '(:measured :objective 0 321/100 481/100) facts :test #'equal)))
  ;; a square of an interval around zero starts at zero
  (let* ((problem (make-problem :variables '(x)
                                :objective '(:minimize (square x))))
         (facts (answer-facts (make-solution problem :optimal :values '((x . 0))
                                                              :exact-p nil :accuracy 1/10))))
    (ok (member '(:measured :objective 0 0 1/100) facts :test #'equal)))
  ;; a product of two variables: the least and the greatest of the four
  ;; products of the ends. x = -2 at 1/2 is [-3, -1], y = 4 is [2, 6].
  (let* ((problem (make-problem :variables '(x y)
                                :objective '(:minimize (+ (* x y) (square y)))))
         (facts (answer-facts (make-solution problem :optimal :values '((x . -2) (y . 4))
                                                              :exact-p nil :accuracy 1/2))))
    ;; xy in [-18, -2], y^2 in [4, 36]
    (ok (member '(:measured :objective 0 -14 34) facts :test #'equal))))

;;; The default criteria

(deftest the-default-criteria-are-data
  (ok (typep *default-criteria* 'criteria))
  (ok (equal (criteria-goal *default-criteria*)
             '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse)))))
  ;; since 0.5.0 (#16): one fact, the default limit on the coarseness
  (ok (equal (criteria-facts *default-criteria*) '((:coarseness-limit 1))))
  (ok (consp (criteria-rules *default-criteria*)))
  (ok (every #'consp (criteria-rules *default-criteria*))))

(deftest an-exact-answer-is-accepted
  (let* ((solution (exact-answer))
         (judgement (judge solution)))
    (ok (typep judgement 'judgement))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (eq solution (judgement-solution judgement)))
    (ok (eq :optimal (judgement-status judgement)))
    (ok (eq *default-criteria* (judgement-criteria judgement)))
    (ok (equal (judgement-results judgement) (default-results)))
    (ok (null (outside-of judgement)))
    ;; a point on its limit is inside: nothing crosses
    (ok (null (crossing-of judgement)))
    (ok (same-set-p (judgement-facts judgement)
                    ;; since 0.5.0 (#16): the default criteria have a fact
                    (append (answer-facts solution) '((:coarseness-limit 1)))))))

(deftest an-answer-within-its-accuracy-is-accepted
  (let ((judgement (judge (near-answer))))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results)))
    (ok (null (outside-of judgement)))
    ;; the upper bound of x and cap are inside the intervals
    (ok (same-set-p (crossing-of judgement) '((:value x) (:row cap))))))

(deftest an-answer-outside-its-accuracy-is-not-accepted
  ;; the same values read at 1/1000: x is in [300699/100000, 301301/100000],
  ;; wholly above its upper bound 3, and cap wholly above 4
  (let ((judgement (judge (near-answer) :accuracy 1/1000)))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :contradicted t)))
    (ok (same-set-p (outside-of judgement) '((:value x) (:row cap))))
    (ok (null (crossing-of judgement)))
    (ok (eq :optimal (judgement-status judgement)))))

(deftest status-and-acceptance-are-two-things
  (let ((problem (plan-problem)))
    ;; not the optimum, and accepted: the required rows hold
    (let ((judgement (judge (make-solution problem :optimal :values '((x . 2) (y . 1))))))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (eq :optimal (judgement-status judgement))))
    ;; claimed optimal, and not accepted: mix does not hold
    (let ((judgement (judge (make-solution problem :optimal :values '((x . 3) (y . 3))))))
      (ok (null (judgement-accepted-p judgement)))
      (ok (eq :optimal (judgement-status judgement)))
      (ok (same-set-p (outside-of judgement) '((:row cap) (:row mix)))))
    ;; no values: nothing to accept
    (dolist (status '(:infeasible :unbounded :budget))
      (let ((judgement (judge (make-solution problem status))))
        (ok (null (judgement-accepted-p judgement)))
        (ok (eq status (judgement-status judgement)))
        (ok (equal (judgement-results judgement) (default-results :answered nil)))))))

(deftest a-soft-row-that-is-missed-does-not-refuse-an-answer
  (let* ((problem (make-problem :variables '((width :lower 0))
                                :constraints '((:constraint fits (<= width 800))
                                               (:constraint wide (= width 900) :strength :weak))))
         (judgement (judge (make-solution problem :optimal :values '((width . 800))))))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (null (outside-of judgement)))))

;;; Criteria the caller adds: facts

(deftest a-strict-kind-must-be-inside
  ;; (:strict :row): a row whose interval crosses its limit is not good enough
  (let ((judgement (judge (near-answer) :facts '((:strict :row)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :unsure t)))
    (ok (member '(:strict :row) (judgement-facts judgement) :test #'equal)))
  ;; mix does not cross: strict about nothing that crosses
  (ok (eq t (judgement-accepted-p (judge (near-answer) :facts '((:strict :objective))))))
  ;; an exact answer crosses nothing
  (ok (eq t (judgement-accepted-p
             (judge (exact-answer) :facts '((:strict :row) (:strict :value)))))))

(deftest an-accuracy-limit-refuses-a-coarse-answer
  (let ((judgement (judge (near-answer) :facts '((:accuracy-limit 1/1000)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :coarse t))))
  (ok (eq t (judgement-accepted-p (judge (near-answer) :facts '((:accuracy-limit 1/100))))))
  (ok (eq t (judgement-accepted-p (judge (exact-answer) :facts '((:accuracy-limit 0)))))))

(deftest the-purpose-as-a-limit-on-the-objective
  ;; "a plan worth at least 10": the objective is in [109197/10000, 111403/10000]
  (ok (eq t (judgement-accepted-p
             (judge (near-answer) :facts '((:at-least :objective 0 10))))))
  (let ((judgement (judge (near-answer) :facts '((:at-least :objective 0 12)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (same-set-p (outside-of judgement) '((:objective 0)))))
  ;; a feasible answer that is not the optimum: worth 8, enough for 8, not for 10
  (let ((modest (make-solution (plan-problem) :optimal :values '((x . 2) (y . 1)))))
    (ok (eq t (judgement-accepted-p (judge modest :facts '((:at-least :objective 0 8))))))
    (ok (null (judgement-accepted-p (judge modest :facts '((:at-least :objective 0 10))))))))

(deftest the-purpose-as-a-limit-on-a-value
  ;; "y is at most 1/2" is the caller's, not the problem's
  (let ((judgement (judge (exact-answer) :facts '((:at-most :value y 1/2)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (same-set-p (outside-of judgement) '((:value y)))))
  (ok (eq t (judgement-accepted-p (judge (exact-answer) :facts '((:at-most :value y 1)))))))

;;; Criteria the caller writes: rules and a goal

(deftest criteria-are-made-of-rules-facts-and-a-goal
  (let ((criteria (make-criteria :rules '((rule (:roomy) :- (:measured :value x ?lo ?hi) (>= ?lo 2)))
                                 :facts '((:note 1))
                                 :goal '(:roomy))))
    (ok (typep criteria 'criteria))
    (ok (equal (criteria-rules criteria)
               '((rule (:roomy) :- (:measured :value x ?lo ?hi) (>= ?lo 2)))))
    (ok (equal (criteria-facts criteria) '((:note 1))))
    (ok (equal (criteria-goal criteria) '(:roomy)))
    ;; a goal that is one atom: the Datalog query form. One result, the goal.
    (let ((judgement (judge (near-answer) :criteria criteria)))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (equal (judgement-results judgement) '(((:roomy) . t))))
      (ok (eq criteria (judgement-criteria judgement)))
      (ok (member '(:note 1) (judgement-facts judgement) :test #'equal)))
    ;; x = 1 is not roomy
    (let ((judgement (judge (make-solution (plan-problem) :optimal :values '((x . 1) (y . 1)))
                            :criteria criteria)))
      (ok (null (judgement-accepted-p judgement)))
      (ok (equal (judgement-results judgement) '(((:roomy) . nil)))))))

(deftest criteria-made-from-nothing-have-no-rules
  ;; no rules, no facts, the goal (and): everything is accepted
  (let ((criteria (make-criteria)))
    (ok (null (criteria-rules criteria)))
    (ok (null (criteria-facts criteria)))
    (ok (equal (criteria-goal criteria) '(and)))
    (let ((judgement (judge (make-solution (plan-problem) :infeasible) :criteria criteria)))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (null (judgement-results judgement)))))
  ;; (or) never holds; it is its own single result
  (let ((judgement (judge (exact-answer) :criteria (make-criteria :goal '(or)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) '(((or) . nil))))))

(deftest a-goal-is-a-boolean-program-over-atoms
  ;; "exact, or nothing crosses", with the rules of the default criteria
  (let ((criteria (extend-criteria *default-criteria*
                                   :goal '(or (:exact) (not (:crossing ?k ?s))))))
    (ok (eq t (judgement-accepted-p (judge (exact-answer) :criteria criteria))))
    (let ((judgement (judge (near-answer) :criteria criteria)))
      (ok (null (judgement-accepted-p judgement)))
      (ok (equal (judgement-results judgement)
                 '(((or (:exact) (not (:crossing ?k ?s))) . nil))))))
  ;; nested: one result per part of the outer AND
  (let* ((criteria (extend-criteria *default-criteria*
                                    :goal '(and (:answered)
                                                (or (:exact)
                                                    (and (not (:contradicted))
                                                         (:accuracy 1/100)))
                                                (not (:status :budget)))))
         (judgement (judge (near-answer) :criteria criteria)))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement)
               '(((:answered) . t)
                 ((or (:exact) (and (not (:contradicted)) (:accuracy 1/100))) . t)
                 ((not (:status :budget)) . t))))
    (let ((judgement (judge (near-answer) :criteria criteria :accuracy 1/50)))
      (ok (null (judgement-accepted-p judgement)))
      (ok (equal (judgement-results judgement)
                 '(((:answered) . t)
                   ((or (:exact) (and (not (:contradicted)) (:accuracy 1/100))) . nil)
                   ((not (:status :budget)) . t))))))
  ;; an atom with variables holds when something matches it
  (let ((criteria (extend-criteria *default-criteria* :goal '(:measured :row ?id ?lo ?hi))))
    (ok (eq t (judgement-accepted-p (judge (exact-answer) :criteria criteria))))
    (ok (null (judgement-accepted-p
               (judge (make-solution (plan-problem) :infeasible) :criteria criteria))))))

(deftest extending-criteria
  (let* ((rule '(rule (:worth-it) :- (:measured :objective 0 ?lo ?hi) (>= ?lo 10)))
         (extended (extend-criteria *default-criteria*
                                    :rules (list rule)
                                    :facts '((:strict :row)))))
    ;; rules and facts are added after those it had; the goal is kept
    (ok (equal (criteria-rules extended)
               (append (criteria-rules *default-criteria*) (list rule))))
    (ok (equal (criteria-facts extended) '((:coarseness-limit 1) (:strict :row))))
    (ok (equal (criteria-goal extended) (criteria-goal *default-criteria*)))
    ;; the criteria extended are as they were
    (ok (equal (criteria-facts *default-criteria*) '((:coarseness-limit 1))))
    (ok (null (judgement-accepted-p (judge (near-answer) :criteria extended))))
    ;; a new goal replaces the old one
    (let ((purpose (extend-criteria extended :goal '(and (:answered) (:worth-it)))))
      (ok (equal (criteria-goal purpose) '(and (:answered) (:worth-it))))
      (ok (equal (criteria-facts purpose) '((:coarseness-limit 1) (:strict :row))))
      (ok (eq t (judgement-accepted-p (judge (near-answer) :criteria purpose))))
      (ok (null (judgement-accepted-p
                 (judge (make-solution (plan-problem) :optimal :values '((x . 2) (y . 1)))
                        :criteria purpose)))))))

(deftest a-malformed-goal-is-a-syntax-error
  (dolist (goal '(5 "goal" (not) (not (:a) (:b)) (and (:a) 7) (or (not))))
    (ok (signals (setf *acceptance-sink* (make-criteria :goal goal))
                 'optimize-syntax-error)
        (format nil "~S" goal)))
  (ok (signals (setf *acceptance-sink*
                     (extend-criteria *default-criteria* :goal '(not)))
               'optimize-syntax-error)))

(deftest a-rule-or-fact-the-logic-refuses-is-its-error
  ;; an unsafe rule: logic-protocol's own condition, from MAKE-CRITERIA or JUDGE
  (ok (signals (setf *acceptance-sink*
                     (judge (exact-answer)
                            :criteria (make-criteria
                                       :rules '((rule (:p ?x) :- (not (:q ?x))))
                                       :goal '(:p 1))))
               'logic-protocol:logic-error))
  ;; a fact is a ground atom over constants: a list is not a constant
  (ok (signals (setf *acceptance-sink*
                     (judge (exact-answer) :facts '((:strict (:lower x)))))
               'logic-protocol:logic-error)))

;;; Asking a judgement

(deftest a-judgement-answers-queries
  (let ((judgement (judge (near-answer) :accuracy 1/1000)))
    ;; base facts and what the rules derive
    (ok (equal (judgement-query judgement '(:status ?s)) '(((?s . :optimal)))))
    (ok (equal (judgement-query judgement '(:measured :row mix ?lo ?hi))
               '(((?lo . 600399/100000) (?hi . 601601/100000)))))
    (ok (equal (judgement-query judgement '(:contradicted)) '(nil)))
    (ok (null (judgement-query judgement '(:coarse))))
    (ok (same-set-p (outside-of judgement) '((:value x) (:row cap))))))

;;; The explanation

(defun mentions-p (text &rest pieces)
  (every (lambda (piece) (search piece text)) pieces))

(deftest the-explanation-of-an-accepted-answer
  (let ((text (judgement-explanation (judge (near-answer)))))
    (ok (stringp text))
    (ok (eql 0 (search "accepted: status :optimal, accuracy 1/100" text)))
    (ok (mentions-p text
                    "held (:answered)"
                    "held (not (:contradicted))"
                    "held (not (:unsure))"
                    "held (not (:coarse))"))
    (ok (not (search "failed" text)))))

(deftest the-explanation-of-a-refused-answer-names-the-facts
  ;; one quantity outside, the objective: its interval and the limit it misses
  (let ((text (judgement-explanation
               (judge (near-answer) :facts '((:at-least :objective 0 12))))))
    (ok (eql 0 (search "not accepted: status :optimal, accuracy 1/100" text)))
    (ok (mentions-p text
                    "held (:answered)"
                    "failed (not (:contradicted))"
                    "(:measured :objective 0 109197/10000 111403/10000)"
                    "(:at-least :objective 0 12)")))
  ;; symbols are printed by name, in lower case, whatever their package
  (let ((text (judgement-explanation
               (judge (make-solution (plan-problem) :optimal :values '((x . 0) (y . 7/2)))))))
    (ok (mentions-p text
                    "failed (not (:contradicted))"
                    "(:measured :row mix 21/2 21/2)"
                    "(:at-most :row mix 9)"))
    (ok (not (search "OPTIMIZE-PROTOCOL" (string-upcase text) :test #'string=))))
  ;; a coarse answer: the two facts that make it coarse
  (let ((text (judgement-explanation (judge (near-answer) :facts '((:accuracy-limit 1/1000))))))
    (ok (mentions-p text
                    "failed (not (:coarse))"
                    "(:accuracy 1/100)"
                    "(:accuracy-limit 1/1000)")))
  ;; an atom that does not hold: what is missing
  (let ((text (judgement-explanation (judge (make-solution (plan-problem) :infeasible)))))
    (ok (eql 0 (search "not accepted: status :infeasible, accuracy 0" text)))
    (ok (mentions-p text
                    "failed (:answered)"
                    "no (:status :optimal)"
                    "held (not (:contradicted))"))))

(deftest explain-judgement-writes-the-explanation
  (let* ((judgement (judge (near-answer)))
         (returned nil)
         (text (with-output-to-string (stream)
                 (setf returned (explain-judgement judgement stream)))))
    (ok (eq returned judgement))
    (ok (string= text (judgement-explanation judgement))))
  (let* ((judgement (judge (near-answer)))
         (text (with-output-to-string (*standard-output*)
                 (explain-judgement judgement))))
    (ok (string= text (judgement-explanation judgement)))))

;;; ACCEPT: the answer, or a condition with restarts

(deftest accept-returns-an-accepted-answer
  (let ((solution (near-answer)))
    (multiple-value-bind (accepted judgement) (accept solution)
      (ok (eq accepted solution))
      (ok (typep judgement 'judgement))
      (ok (eq t (judgement-accepted-p judgement))))
    ;; the keys of JUDGE
    (multiple-value-bind (accepted judgement)
        (accept solution :facts '((:at-least :objective 0 10))
                         :criteria *default-criteria* :accuracy 1/100)
      (ok (eq accepted solution))
      (ok (member '(:at-least :objective 0 10) (judgement-facts judgement) :test #'equal)))))

(deftest accept-signals-for-an-answer-that-is-not-accepted
  (let ((solution (near-answer)))
    (ok (signals (setf *acceptance-sink* (accept solution :accuracy 1/1000))
                 'optimize-not-accepted))
    (ok (signals (setf *acceptance-sink* (accept solution :accuracy 1/1000))
                 'optimize-error))
    (let ((seen nil))
      (handler-case (setf *acceptance-sink* (accept solution :accuracy 1/1000))
        (optimize-not-accepted (condition) (setf seen condition)))
      (ok seen)
      (let ((judgement (optimize-not-accepted-judgement seen)))
        (ok (typep judgement 'judgement))
        (ok (null (judgement-accepted-p judgement)))
        (ok (eq solution (judgement-solution judgement))))
      ;; the report carries the explanation
      (ok (search "not accepted: status :optimal, accuracy 1/1000"
                  (princ-to-string seen))))))

(deftest continue-accepts-the-answer-as-it-is
  (let ((solution (near-answer)))
    (multiple-value-bind (accepted judgement)
        (handler-bind ((optimize-not-accepted #'continue))
          (accept solution :accuracy 1/1000))
      (ok (eq accepted solution))
      (ok (typep judgement 'judgement))
      (ok (null (judgement-accepted-p judgement))))))

(deftest use-value-judges-another-solution
  (let* ((problem (plan-problem))
         (refused (near-answer problem))
         (better (exact-answer problem))
         (signalled 0))
    (multiple-value-bind (accepted judgement)
        (handler-bind ((optimize-not-accepted
                         (lambda (condition)
                           (incf signalled)
                           (use-value better condition))))
          (accept refused :accuracy 1/1000))
      (ok (eq accepted better))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (eq better (judgement-solution judgement)))
      (ok (= signalled 1))))
  ;; the replacement is judged by the same criteria: one that fails them too
  ;; is signalled in its turn
  (let* ((problem (plan-problem))
         (refused (near-answer problem))
         (also-refused (make-solution problem :optimal :values '((x . 3) (y . 3))))
         (better (exact-answer problem))
         (seen '()))
    (multiple-value-bind (accepted judgement)
        (handler-bind ((optimize-not-accepted
                         (lambda (condition)
                           (push (judgement-solution
                                  (optimize-not-accepted-judgement condition))
                                 seen)
                           (use-value (if (rest seen) better also-refused) condition))))
          (accept refused :accuracy 1/1000))
      (ok (eq accepted better))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (equal (reverse seen) (list refused also-refused))))))

(deftest use-backend-solves-again-and-judges-that-answer
  (let* ((problem (plan-problem))
         (refused (near-answer problem))
         (backend (make-instance 'reference-backend)))
    (multiple-value-bind (accepted judgement)
        (handler-bind ((optimize-not-accepted
                         (lambda (condition) (use-backend backend condition))))
          (accept refused :accuracy 1/1000 :facts '((:at-least :objective 0 11))))
      (ok (not (eq accepted refused)))
      (ok (eq (solution-problem accepted) problem))
      (ok (equal (solution-values accepted) '((x . 3) (y . 1))))
      (ok (solution-exact-p accepted))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (eq accepted (judgement-solution judgement)))
      ;; the caller's facts are still in force, the accuracy given too
      (ok (member '(:at-least :objective 0 11) (judgement-facts judgement) :test #'equal))
      (ok (member '(:accuracy 1/1000) (judgement-facts judgement) :test #'equal)))))
