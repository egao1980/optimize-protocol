(in-package #:optimize-protocol/tests)

;;; 0.5.0, optimize-protocol#16: coarseness is relative to an expected
;;; estimate. Per measured quantity of the kinds :VALUE, :ROW and :OBJECTIVE
;;; the facts hold its expected size, (:expected KIND SUBJECT E), derived
;;; from the problem or stated by the caller, and the half-width of its
;;; interval over that size, (:coarseness KIND SUBJECT R); or
;;; (:no-estimate KIND SUBJECT). The default criteria carry the fact
;;; (:coarseness-limit 1) and two rules: a quantity is :WIDE when its
;;; coarseness exceeds a limit, and an answer with a wide quantity is
;;; :COARSE. Every number below is worked by hand in the comments.

(defvar *coarseness-sink* nil
  "Where calls that must signal put their value, so that no compiler drops
them.")

(defun estimates-of (facts)
  "The facts of FACTS in the relations #16 adds to the facts of an answer."
  (remove-if-not (lambda (fact) (member (first fact) '(:expected :coarseness :no-estimate)))
                 facts))

(defun wide-of (judgement)
  "((kind subject) ...) of the quantities JUDGEMENT finds :WIDE."
  (mapcar (lambda (answer)
            (list (cdr (assoc '?k answer)) (cdr (assoc '?s answer))))
          (judgement-query judgement '(:wide ?k ?s))))

(defun lines-of (text)
  (loop for start = 0 then (1+ end)
        for end = (position #\Newline text :start start)
        collect (subseq text start end)
        while end))

(defun same-form-p (left right)
  "True when LEFT and RIGHT are the same tree with symbols compared by name:
a rule written in another package is the same data."
  (cond ((and (consp left) (consp right))
         (and (same-form-p (car left) (car right))
              (same-form-p (cdr left) (cdr right))))
        ((and (symbolp left) (symbolp right))
         (string= left right))
        (t (equal left right))))

(defun dial-problem ()
  "x in [0, 4] and nothing else: one measured quantity, expected to be of
size 4."
  (make-problem :variables '((x :lower 0 :upper 4))))

(defun dial-answer (&optional (accuracy 3))
  "x = 2 from a backend that states ACCURACY: the interval 2 -+ 2 ACCURACY,
so a coarseness of ACCURACY / 2. At 3: [-4, 8] and 3/2."
  (make-solution (dial-problem) :optimal :values '((x . 2))
                                         :exact-p nil :accuracy accuracy))

(defun boxed-problem ()
  "x in [0, 3], y in [-2, 1], cap: x + y <= 4, maximise 3x + 2y. Every
quantity has an estimate: 3, 2, 4, and 11 for the objective, whose range
over the box is [-4, 11]."
  (make-problem :variables '((x :lower 0 :upper 3) (y :lower -2 :upper 1))
                :constraints '((:constraint cap (<= (+ x y) 4)))
                :objective '(:maximize (+ (* 3 x) (* 2 y)))))

(defun osqp-problem ()
  "The problem of optimize-protocol#16."
  (make-problem :variables '((x :lower 0) (y :lower 0) (z :lower 0 :upper 1/2))
                :constraints '((:constraint edge (<= (+ x (* 2 y)) 4))
                               (:constraint level (= (+ x y z) 7/2)))
                :objective '(:minimize (+ (* (- x 3) (- x 3)) (* (- y 3) (- y 3))
                                        (* z z) (* x z)))))

(defun osqp-answer ()
  "The answer of optimize-protocol#16, as a stand-in: x = 1.712, y = -0.293,
z = -3.154 from a backend that states an accuracy of 110000. y and z break
their bounds, and no interval is outside anything."
  (make-solution (osqp-problem) :optimal
                 :values '((x . 214/125) (y . -293/1000) (z . -1577/500))
                 :exact-p nil :accuracy 110000))

(defun freight-problem ()
  "Values of the size of a million: x and y in [0, 2000000],
total: x + y <= 3000000, maximise x + y."
  (make-problem :variables '((x :lower 0 :upper 2000000) (y :lower 0 :upper 2000000))
                :constraints '((:constraint total (<= (+ x y) 3000000)))
                :objective '(:maximize (+ x y))))

;;; The estimates the problem gives

(deftest-parametrize the-expected-size-of-a-value-is-its-larger-bound
    ((variable expected)
     :rows '(((v :lower 0 :upper 4) 4)
             ((v :lower -5 :upper 3) 5)
             ((v :lower -7/2 :upper -1) 7/2)
             ((v :lower 2 :upper 2) 2)
             ;; a Boolean is bounded by [0, 1]
             ((v :kind :boolean) 1)
             ((v :kind :integer :lower 2 :upper 7) 7)
             ;; one bound, or none: no estimate
             ((v :lower 0) nil)
             ((v :upper 9) nil)
             ((v) nil)
             ((v :kind :integer :lower 0) nil)
             ;; an estimate of 0 is none
             ((v :lower 0 :upper 0) nil)))
  (let* ((problem (make-problem :variables (list variable)))
         (solution (make-solution problem :optimal :values '((v . 1)))))
    (ok (same-set-p (estimates-of (answer-facts solution))
                    (if expected
                        `((:expected :value v ,expected) (:coarseness :value v 0))
                        '((:no-estimate :value v)))))))

(deftest-parametrize the-expected-size-of-a-row-is-its-right-hand-side
    ((constraint expected)
     :rows '(((:constraint r (<= (+ x y) 6)) 6)
             ((:constraint r (>= x -9/2)) 9/2)
             ((:constraint r (= (- x y) 3)) 3)
             ;; the constant is on the right, as PROBLEM-ROWS has it
             ((:constraint r (<= (+ x 1) 5)) 4)
             ((:constraint r (<= (* 2 x) (+ y 9))) 9)
             ;; a soft row, as PROBLEM-SOFT-ROWS has it
             ((:constraint r (= x 3) :strength :weak) 3)
             ((:constraint r (= (+ x 2) 3) :strength :strong) 1)
             ;; a right-hand side of 0: no estimate
             ((:constraint r (>= (- x y) 0)) nil)
             ((:constraint r (= x y)) nil)
             ((:constraint r (= (* 2 x) 0) :strength :weak) nil)))
  (let* ((problem (make-problem :variables '(x y) :constraints (list constraint)))
         (solution (make-solution problem :optimal :values '((x . 1) (y . 1)))))
    (ok (same-set-p (remove :row (estimates-of (answer-facts solution))
                            :key #'second :test-not #'eq)
                    (if expected
                        `((:expected :row r ,expected) (:coarseness :row r 0))
                        '((:no-estimate :row r)))))))

(deftest-parametrize the-expected-size-of-an-objective-is-the-larger-end-of-its-range
    ((objective expected)
     ;; x in [0, 3], y in [-2, 1], w free, p in [0, 0]. EXPECTED: one entry
     ;; per objective, NIL for no estimate.
     :rows '(((:maximize (+ (* 3 x) (* 2 y))) (11))          ; [-4, 11]
             ((:minimize (- (* 2 y) x)) (7))                 ; [-7, 2]
             ((:minimize (+ x 10)) (13))                     ; [10, 13]
             ;; no variable: the constant
             ((:minimize 5) (5))
             ;; quadratic terms as the measurement reads them, term by term:
             ;; x x in [0, 9], y y in [0, 4], x y in [-6, 3]
             ((:minimize (+ (* x x) (* y y) (* x y))) (16))  ; [-6, 16]
             ((:minimize (+ (* y y) x)) (7))                 ; [0, 7]
             ;; a variable without both bounds is mentioned: no estimate
             ((:maximize (+ x w)) (nil))
             ((:minimize (+ (* w w) x)) (nil))
             ;; a range of [0, 0]: an estimate of 0 is none
             ((:minimize p) (nil))
             ;; one per objective: w is not mentioned by the first and the
             ;; third, whose range is [-1, 2]
             ((:lex (:maximize x) (:minimize w) (:minimize (+ y 1))) (3 nil 2))))
  (let* ((problem (make-problem :variables '((x :lower 0 :upper 3) (y :lower -2 :upper 1)
                                             w (p :lower 0 :upper 0))
                                :objective objective))
         (solution (make-solution problem :optimal
                                          :values '((x . 1) (y . 1) (w . 1) (p . 0)))))
    (ok (same-set-p (remove :objective (estimates-of (answer-facts solution))
                            :key #'second :test-not #'eq)
                    (loop for estimate in expected
                          for index from 0
                          if estimate
                            collect `(:expected :objective ,index ,estimate)
                            and collect `(:coarseness :objective ,index 0)
                          else
                            collect `(:no-estimate :objective ,index))))))

;;; The coarseness: the half-width of the interval over the expected size

(deftest the-coarseness-is-the-half-width-over-the-expected-size
  (let ((solution (make-solution (boxed-problem) :optimal :values '((x . 3) (y . 1))
                                                          :exact-p nil :accuracy 1/100)))
    ;; x = 3 -+ 3/100 over 3. y = 1 -+ 1/100 over 2. cap = 4 -+ 4/100 over
    ;; 4. The objective 11 -+ (9/100 + 2/100) over 11.
    (ok (same-set-p (estimates-of (answer-facts solution))
                    '((:expected :value x 3) (:coarseness :value x 1/100)
                      (:expected :value y 2) (:coarseness :value y 1/200)
                      (:expected :row cap 4) (:coarseness :row cap 1/100)
                      (:expected :objective 0 11) (:coarseness :objective 0 1/100))))
    ;; read with the caller's accuracy: ten times as wide
    (ok (same-set-p (estimates-of (answer-facts solution :accuracy 1/10))
                    '((:expected :value x 3) (:coarseness :value x 1/10)
                      (:expected :value y 2) (:coarseness :value y 1/20)
                      (:expected :row cap 4) (:coarseness :row cap 1/10)
                      (:expected :objective 0 11) (:coarseness :objective 0 1/10)))))
  ;; below 1 the width of a value is absolute: 1/4 -+ 1/100, over 3
  (ok (member '(:coarseness :value x 1/300)
              (answer-facts (make-solution (boxed-problem) :optimal
                                           :values '((x . 1/4) (y . 0))
                                           :exact-p nil :accuracy 1/100))
              :test #'equal))
  ;; an exact answer is a point: 0 wherever there is an estimate
  (ok (same-set-p (estimates-of (answer-facts (make-solution (boxed-problem) :optimal
                                                             :values '((x . 3) (y . 1)))))
                  '((:expected :value x 3) (:coarseness :value x 0)
                    (:expected :value y 2) (:coarseness :value y 0)
                    (:expected :row cap 4) (:coarseness :row cap 0)
                    (:expected :objective 0 11) (:coarseness :objective 0 0)))))

(deftest an-answer-without-values-has-no-estimates
  (ok (null (estimates-of (answer-facts (make-solution (boxed-problem) :infeasible)))))
  ;; a bound is measured, and is not judged for coarseness
  (let ((facts (answer-facts (make-solution (boxed-problem) :budget :bound 12))))
    (ok (member '(:measured :bound 0 12 12) facts :test #'equal))
    (ok (null (estimates-of facts)))))

(deftest only-values-rows-and-objectives-have-estimates
  ;; an inexact, unproven integer answer measures :integrality, :bound, :gap
  ;; and :relative-gap too: none of them is in the new relations
  (let* ((solution (unproven-answer :bound 32/3 :exact-p nil :accuracy 1/100))
         (facts (answer-facts solution))
         (estimates (estimates-of facts)))
    (ok (member :gap facts :key #'second))
    (ok (member :integrality facts :key #'second))
    ;; a, b, c, weight and the objective: an estimate and a coarseness each
    (ok (= (length estimates) 10))
    (ok (every (lambda (fact) (member (second fact) '(:value :row :objective))) estimates))))

;;; The default criteria

(deftest the-default-limit-on-the-coarseness
  (ok (eql +default-coarseness-limit+ 1))
  (ok (equal (criteria-facts *default-criteria*)
             (list (list :coarseness-limit +default-coarseness-limit+))))
  ;; the goal is that of 0.4.0
  (ok (equal (criteria-goal *default-criteria*)
             '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse))))))

(deftest the-default-rules-are-data
  ;; the nine rules of 0.4.0 and of the first part of 0.5.0, and two more
  (let ((rules (criteria-rules *default-criteria*)))
    (ok (= (length rules) 11))
    (dolist (rule '((rule (:outside ?k ?s)
                          :- (:measured ?k ?s ?lo ?hi) (:at-least ?k ?s ?l) (< ?hi ?l))
                    (rule (:outside ?k ?s)
                          :- (:measured ?k ?s ?lo ?hi) (:at-most ?k ?s ?u) (> ?lo ?u))
                    (rule (:crossing ?k ?s)
                          :- (:measured ?k ?s ?lo ?hi) (:at-least ?k ?s ?l) (< ?lo ?l) (>= ?hi ?l))
                    (rule (:crossing ?k ?s)
                          :- (:measured ?k ?s ?lo ?hi) (:at-most ?k ?s ?u) (> ?hi ?u) (<= ?lo ?u))
                    (rule (:answered) :- (:status :optimal))
                    (rule (:answered) :- (:status :feasible))
                    (rule (:contradicted) :- (:outside ?k ?s))
                    (rule (:unsure) :- (:strict ?k) (:crossing ?k ?s))
                    (rule (:coarse) :- (:accuracy ?a) (:accuracy-limit ?l) (> ?a ?l))
                    ;; #16
                    (rule (:wide ?k ?s)
                          :- (:coarseness ?k ?s ?r) (:coarseness-limit ?l) (> ?r ?l)
                          (:measured ?k ?s ?lo ?hi) (:expected ?k ?s ?e))
                    (rule (:coarse) :- (:wide ?k ?s))))
      (ok (member rule rules :test #'same-form-p)))))

(deftest an-interval-wider-than-its-estimate-is-coarse
  ;; x = 2 at 3: [-4, 8], a half-width of 6 over an expected size of 4
  (let ((judgement (judge (dial-answer))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :coarse t)))
    ;; nothing is outside: 0.4.0 accepted this answer
    (ok (null (outside-of judgement)))
    (ok (equal (wide-of judgement) '((:value x))))
    (ok (same-set-p (judgement-facts judgement)
                    '((:status :optimal) (:accuracy 3)
                      (:measured :value x -4 8)
                      (:at-least :value x 0) (:at-most :value x 4)
                      (:expected :value x 4) (:coarseness :value x 3/2)
                      (:coarseness-limit 1)))))
  ;; a :FEASIBLE answer is judged as an :OPTIMAL one
  (let ((judgement (judge (make-solution (dial-problem) :feasible :values '((x . 2))
                                                                  :exact-p nil :accuracy 3))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (wide-of judgement) '((:value x)))))
  ;; read with the caller's accuracy, 2 -+ 1/50: fine
  (ok (eq t (judgement-accepted-p (judge (dial-answer) :accuracy 1/100)))))

(deftest-parametrize a-coarseness-that-exceeds-the-limit-is-wide
    ((accuracy accepted)
     ;; the coarseness of DIAL-ANSWER is ACCURACY / 2; the default limit is 1
     :rows '((1/100 t)
             (1 t)
             (199/100 t)
             ;; on the limit: it does not exceed it
             (2 t)
             (201/100 nil)
             (3 nil)
             (110000 nil)))
  (let ((judgement (judge (dial-answer accuracy))))
    (ok (eq (judgement-accepted-p judgement) accepted))
    (ok (equal (judgement-results judgement) (default-results :coarse (not accepted))))
    (ok (equal (judgement-query judgement '(:coarseness :value x ?r))
               `(((?r . ,(/ accuracy 2))))))
    (ok (equal (wide-of judgement) (if accepted '() '((:value x)))))))

(deftest-parametrize a-stricter-limit-is-one-more-fact
    ((facts accepted)
     ;; x = 2 at 1/100: 2 -+ 1/50, a coarseness of 1/200
     :rows '((() t)
             (((:coarseness-limit 1/100)) t)
             ;; on the limit
             (((:coarseness-limit 1/200)) t)
             (((:coarseness-limit 1/250)) nil)
             (((:coarseness-limit 0)) nil)
             ;; every limit present is applied: a looser one loosens nothing
             (((:coarseness-limit 1/250) (:coarseness-limit 100)) nil)
             (((:coarseness-limit 100) (:coarseness-limit 1/100)) t)))
  (let ((judgement (judge (dial-answer 1/100) :facts facts)))
    (ok (eq (judgement-accepted-p judgement) accepted))
    (ok (equal (judgement-results judgement) (default-results :coarse (not accepted)))))
  ;; the same as a fact of the criteria
  (let ((judgement (judge (dial-answer 1/100)
                          :criteria (extend-criteria *default-criteria* :facts facts))))
    (ok (eq (judgement-accepted-p judgement) accepted))))

(deftest a-looser-limit-needs-its-own-criteria
  ;; a coarseness of 3/2: the default limit refuses it whatever fact is added
  (ok (null (judgement-accepted-p (judge (dial-answer) :facts '((:coarseness-limit 2))))))
  (let ((loose (make-criteria :rules (criteria-rules *default-criteria*)
                              :facts '((:coarseness-limit 2))
                              :goal (criteria-goal *default-criteria*))))
    (ok (eq t (judgement-accepted-p (judge (dial-answer) :criteria loose))))
    ;; 5/2 exceeds 2
    (ok (null (judgement-accepted-p (judge (dial-answer 5) :criteria loose)))))
  ;; criteria without a limit judge nothing coarse by its width
  (let ((none (make-criteria :rules (criteria-rules *default-criteria*)
                             :goal (criteria-goal *default-criteria*))))
    (ok (eq t (judgement-accepted-p (judge (dial-answer 110000) :criteria none))))))

(deftest criteria-of-0.4.0-judge-as-before
  ;; criteria that never heard of coarseness: the new facts are there and
  ;; decide nothing
  (let* ((criteria (make-criteria :rules '((rule (:answered) :- (:status :optimal)))
                                  :goal '(:answered)))
         (judgement (judge (dial-answer) :criteria criteria)))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (member '(:coarseness :value x 3/2) (judgement-facts judgement) :test #'equal))
    (ok (not (member '(:coarseness-limit 1) (judgement-facts judgement) :test #'equal)))))

(deftest the-accuracy-limit-still-refuses-a-coarse-answer
  ;; the switch of 0.4.0: x = 2 at 1/100 is not wide, and coarser than 1/1000
  (let ((judgement (judge (dial-answer 1/100) :facts '((:accuracy-limit 1/1000)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :coarse t)))
    (ok (null (wide-of judgement)))
    (ok (mentions-p (judgement-explanation judgement)
                    "failed (not (:coarse))"
                    "    (:accuracy 1/100)"
                    "    (:accuracy-limit 1/1000)")))
  (ok (eq t (judgement-accepted-p (judge (dial-answer 1/100) :facts '((:accuracy-limit 1/100)))))))

(deftest an-exact-answer-is-never-coarse
  (let* ((solution (make-solution (dial-problem) :optimal :values '((x . 2))))
         (judgement (judge solution :facts '((:coarseness-limit 0)))))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (null (wide-of judgement)))
    (ok (equal (judgement-query judgement '(:coarseness ?k ?s ?r))
               '(((?k . :value) (?s . x) (?r . 0))))))
  ;; the values of #16's answer, exact: every coarseness is 0
  (let* ((solution (make-solution (osqp-problem) :optimal
                                  :values '((x . 214/125) (y . -293/1000) (z . -1577/500))))
         (judgement (judge solution)))
    (ok (null (wide-of judgement)))
    (ok (equal (judgement-results judgement) (default-results :contradicted t)))
    (ok (same-set-p (judgement-query judgement '(:coarseness ?k ?s 0))
                    '(((?k . :value) (?s . z)) ((?k . :row) (?s . edge))
                      ((?k . :row) (?s . level)))))))

;;; Estimates the caller states

(deftest a-stated-estimate-replaces-the-derived-one
  ;; a half-width of 6 over 300 where the bounds said 4
  (flet ((check (judgement)
           (ok (eq t (judgement-accepted-p judgement)))
           (ok (null (wide-of judgement)))
           (ok (same-set-p (estimates-of (judgement-facts judgement))
                           '((:expected :value x 300) (:coarseness :value x 1/50))))
           (ok (equal (judgement-query judgement '(:expected :value x ?e))
                      '(((?e . 300)))))
           (ok (equal (judgement-query judgement '(:coarseness :value x ?r))
                      '(((?r . 1/50)))))))
    ;; among the :FACTS of JUDGE
    (check (judge (dial-answer) :facts '((:expected :value x 300))))
    ;; among the facts of the criteria
    (check (judge (dial-answer)
                  :criteria (extend-criteria *default-criteria*
                                             :facts '((:expected :value x 300)))))
    ;; ACCEPT takes the keys of JUDGE
    (multiple-value-bind (solution judgement)
        (accept (dial-answer) :facts '((:expected :value x 300)))
      (ok (eq :optimal (solution-status solution)))
      (check judgement)))
  ;; a smaller one: x = 2 at 1 is [0, 4], fine over 4 and wide over 1/2
  (ok (eq t (judgement-accepted-p (judge (dial-answer 1)))))
  (let ((judgement (judge (dial-answer 1) :facts '((:expected :value x 1/2)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (wide-of judgement) '((:value x))))
    (ok (same-set-p (estimates-of (judgement-facts judgement))
                    '((:expected :value x 1/2) (:coarseness :value x 4)))))
  ;; a float is read as a rational: 6 over 5/2
  (ok (equal (judgement-query (judge (dial-answer) :facts '((:expected :value x 2.5d0)))
                              '(:coarseness :value x ?r))
             '(((?r . 12/5))))))

(deftest a-stated-estimate-judges-a-quantity-that-had-none
  ;; the objective of PLAN-PROBLEM mentions y, which has no upper bound. A
  ;; reference answer's optimum, 12: the interval 1103/100 -+ 1103/10000
  (let ((judgement (judge (near-answer) :facts '((:expected :objective 0 12)))))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (same-set-p (judgement-facts judgement)
                    (append (remove '(:no-estimate :objective 0) (answer-facts (near-answer))
                                    :test #'equal)
                            '((:coarseness-limit 1)
                              (:expected :objective 0 12)
                              (:coarseness :objective 0 1103/120000)))))
    (ok (equal (judgement-query judgement '(:no-estimate ?k ?s))
               '(((?k . :value) (?s . y))))))
  ;; a variable without an upper bound: x = 2 at 3 is accepted until the
  ;; caller says what size x has
  (let* ((problem (make-problem :variables '((x :lower 0))))
         (solution (make-solution problem :optimal :values '((x . 2))
                                                   :exact-p nil :accuracy 3)))
    (let ((judgement (judge solution)))
      (ok (eq t (judgement-accepted-p judgement)))
      (ok (equal (estimates-of (judgement-facts judgement)) '((:no-estimate :value x)))))
    (let ((judgement (judge solution :facts '((:expected :value x 4)))))
      (ok (null (judgement-accepted-p judgement)))
      (ok (equal (wide-of judgement) '((:value x))))
      (ok (same-set-p (estimates-of (judgement-facts judgement))
                      '((:expected :value x 4) (:coarseness :value x 3/2)))))))

(deftest every-stated-estimate-is-applied
  ;; one in the criteria and one from the caller: both are facts, with a
  ;; coarseness each, 6 over 300 and 6 over 2. The smaller one refuses.
  (let ((judgement (judge (dial-answer)
                          :criteria (extend-criteria *default-criteria*
                                                     :facts '((:expected :value x 300)))
                          :facts '((:expected :value x 2)))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (same-set-p (estimates-of (judgement-facts judgement))
                    '((:expected :value x 300) (:coarseness :value x 1/50)
                      (:expected :value x 2) (:coarseness :value x 3))))))

(deftest an-estimate-of-what-is-not-judged-for-coarseness-is-only-a-fact
  ;; a quantity that was not measured, and a kind that has no coarseness
  (let* ((solution (unproven-answer :bound 32/3))
         (stated '((:expected :value nosuch 3) (:expected :gap 0 1/1000)))
         (judgement (judge solution :facts stated)))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (same-set-p (estimates-of (judgement-facts judgement))
                    (append (estimates-of (answer-facts solution)) stated)))
    (ok (null (judgement-query judgement '(:coarseness :gap ?s ?r))))
    (ok (null (judgement-query judgement '(:coarseness :value nosuch ?r))))))

(deftest-parametrize an-estimate-that-is-not-a-positive-real-is-refused
    ((fact)
     :rows '(((:expected :value x 0))
             ((:expected :value x -3))
             ((:expected :value x -1/2))
             ((:expected :value x 0.0d0))
             ((:expected :value x :large))
             ;; whatever it names
             ((:expected :objective 0 0))
             ((:expected :value nosuch -1))))
  ;; when the judgement is made, among the :FACTS of JUDGE
  (let ((condition (syntax-error-from
                    (lambda ()
                      (setf *coarseness-sink* (judge (dial-answer) :facts (list fact)))))))
    (ok condition)
    (ok (and condition (equal (optimize-syntax-error-form condition) fact))))
  ;; among the facts of the criteria: they are made, and JUDGE refuses
  (let* ((criteria (extend-criteria *default-criteria* :facts (list fact)))
         (condition (syntax-error-from
                     (lambda ()
                       (setf *coarseness-sink* (judge (dial-answer) :criteria criteria))))))
    (ok (typep criteria 'criteria))
    (ok condition)
    (ok (and condition (equal (optimize-syntax-error-form condition) fact))))
  ;; for an answer without values too
  (ok (signals (setf *coarseness-sink*
                     (judge (make-solution (dial-problem) :infeasible) :facts (list fact)))
               'optimize-syntax-error))
  ;; and from ACCEPT: not an answer that is not accepted
  (ok (signals (setf *coarseness-sink* (accept (dial-answer 1/100) :facts (list fact)))
               'optimize-syntax-error)))

;;; optimize-protocol#16

(deftest the-facts-of-the-answer-of-issue-16
  (let ((facts (answer-facts (osqp-answer))))
    ;; x = 214/125 -+ 110000 * 214/125 = 188320. y, below 1: -293/1000 -+
    ;; 110000. z = -1577/500 -+ 110000 * 1577/500 = 346940.
    (ok (member '(:measured :value x -23539786/125 23540214/125) facts :test #'equal))
    (ok (member '(:measured :value y -110000293/1000 109999707/1000) facts :test #'equal))
    (ok (member '(:measured :value z -173471577/500 173468423/500) facts :test #'equal))
    ;; edge = x + 2y = 563/500 -+ (188320 + 220000). level = x + y + z =
    ;; -347/200 -+ (188320 + 110000 + 346940).
    (ok (member '(:measured :row edge -204159437/500 204160563/500) facts :test #'equal))
    (ok (member '(:measured :row level -129052347/200 129051653/200) facts :test #'equal))
    ;; z: 346940 over 1/2. edge: 408320 over 4. level: 645260 over 7/2. x
    ;; and y have no upper bound, and the objective mentions them.
    (ok (same-set-p (estimates-of facts)
                    '((:no-estimate :value x)
                      (:no-estimate :value y)
                      (:expected :value z 1/2) (:coarseness :value z 693880)
                      (:expected :row edge 4) (:coarseness :row edge 102080)
                      (:expected :row level 7/2) (:coarseness :row level 184360)
                      (:no-estimate :objective 0))))))

(deftest the-answer-of-issue-16-is-refused-by-default
  (let ((judgement (judge (osqp-answer))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-results judgement) (default-results :coarse t)))
    ;; what 0.4.0 saw: intervals that wide are outside nothing
    (ok (null (outside-of judgement)))
    (ok (same-set-p (wide-of judgement) '((:value z) (:row edge) (:row level))))
    (ok (same-set-p (judgement-query judgement '(:no-estimate ?k ?s))
                    '(((?k . :value) (?s . x)) ((?k . :value) (?s . y))
                      ((?k . :objective) (?s . 0))))))
  ;; the limit the issue tried still refuses it
  (ok (null (judgement-accepted-p (judge (osqp-answer) :facts '((:accuracy-limit 1/1000))))))
  ;; ACCEPT signals, and its report carries the explanation
  (let ((seen nil))
    (handler-case (setf *coarseness-sink* (accept (osqp-answer)))
      (optimize-not-accepted (condition) (setf seen condition)))
    (ok seen)
    (ok (and seen
             (mentions-p (princ-to-string seen)
                         "not accepted: status :optimal, accuracy 110000"
                         "failed (not (:coarse))"
                         "no estimate, not judged for coarseness: :value x, :value y, :objective 0")))))

(deftest the-explanation-of-the-answer-of-issue-16
  ;; Under the failed (not (:coarse)): the base facts of one proof, which
  ;; name the quantity, its coarseness, the limit, its interval and its
  ;; estimate. Which of the three wide quantities, and the order of the
  ;; four facts, are not specified. Then the quantities without an estimate.
  (let* ((lines (lines-of (judgement-explanation (judge (osqp-answer)))))
         (detail (and (= (length lines) 10) (subseq lines 5 9))))
    (ok (= (length lines) 10))
    (ok (equal (subseq lines 0 (min 5 (length lines)))
               '("not accepted: status :optimal, accuracy 110000"
                 "  held (:answered)"
                 "  held (not (:contradicted))"
                 "  held (not (:unsure))"
                 "  failed (not (:coarse))")))
    (ok (some (lambda (proof) (same-set-p detail proof))
              '(("    (:coarseness :value z 693880)"
                 "    (:coarseness-limit 1)"
                 "    (:measured :value z -173471577/500 173468423/500)"
                 "    (:expected :value z 1/2)")
                ("    (:coarseness :row edge 102080)"
                 "    (:coarseness-limit 1)"
                 "    (:measured :row edge -204159437/500 204160563/500)"
                 "    (:expected :row edge 4)")
                ("    (:coarseness :row level 184360)"
                 "    (:coarseness-limit 1)"
                 "    (:measured :row level -129052347/200 129051653/200)"
                 "    (:expected :row level 7/2)"))))
    (ok (equal (first (last lines))
               "  no estimate, not judged for coarseness: :value x, :value y, :objective 0"))))

(deftest the-explanation-of-one-wide-quantity
  ;; every measured quantity has an estimate: no last line
  (let* ((text (judgement-explanation (judge (dial-answer))))
         (lines (lines-of text))
         (detail (and (= (length lines) 9) (subseq lines 5 9))))
    (ok (= (length lines) 9))
    (ok (equal (subseq lines 0 (min 5 (length lines)))
               '("not accepted: status :optimal, accuracy 3"
                 "  held (:answered)"
                 "  held (not (:contradicted))"
                 "  held (not (:unsure))"
                 "  failed (not (:coarse))")))
    (ok (same-set-p detail '("    (:coarseness :value x 3/2)"
                             "    (:coarseness-limit 1)"
                             "    (:measured :value x -4 8)"
                             "    (:expected :value x 4)")))
    (ok (not (search "no estimate" text))))
  ;; a stated estimate and a stricter limit are the facts named
  (let ((text (judgement-explanation
               (judge (dial-answer) :facts '((:expected :value x 300)
                                            (:coarseness-limit 1/100))))))
    (ok (mentions-p text
                    "failed (not (:coarse))"
                    "    (:coarseness :value x 1/50)"
                    "    (:coarseness-limit 1/100)"
                    "    (:measured :value x -4 8)"
                    "    (:expected :value x 300)"))
    (ok (not (search "(:expected :value x 4)" text)))))

;;; Honestly large values

(deftest large-values-are-not-coarse-for-an-absolute-error-of-one
  ;; x = 2000000 and y = 1000000 at 1/1000000: absolute errors of 2 and 1
  (let* ((solution (make-solution (freight-problem) :optimal
                                  :values '((x . 2000000) (y . 1000000))
                                  :exact-p nil :accuracy 1/1000000))
         (facts (answer-facts solution))
         (judgement (judge solution)))
    (ok (member '(:measured :value x 1999998 2000002) facts :test #'equal))
    (ok (member '(:measured :value y 999999 1000001) facts :test #'equal))
    ;; 2 over 2000000, 1 over 2000000, 3 over 3000000, and the objective,
    ;; whose range over the box is [0, 4000000]: 3 over 4000000
    (ok (same-set-p (estimates-of facts)
                    '((:expected :value x 2000000) (:coarseness :value x 1/1000000)
                      (:expected :value y 2000000) (:coarseness :value y 1/2000000)
                      (:expected :row total 3000000) (:coarseness :row total 1/1000000)
                      (:expected :objective 0 4000000)
                      (:coarseness :objective 0 3/4000000))))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (null (wide-of judgement)))
    ;; and with the limit the accepted suite states
    (ok (eq t (judgement-accepted-p (judge solution :facts '((:accuracy-limit 1/1000)))))))
  ;; an absolute error of 1 on a value expected to be of size 1/2 is coarse:
  ;; 1/4 -+ 1 over 1/2
  (let* ((problem (make-problem :variables '((x :lower 0 :upper 1/2))))
         (judgement (judge (make-solution problem :optimal :values '((x . 1/4))
                                                           :exact-p nil :accuracy 1))))
    (ok (null (judgement-accepted-p judgement)))
    (ok (equal (judgement-query judgement '(:coarseness :value x ?r)) '(((?r . 2)))))
    (ok (equal (wide-of judgement) '((:value x))))))

;;; The quantities without an estimate

(deftest the-explanation-names-the-quantities-without-an-estimate
  ;; an accepted answer: the line is the last one
  (let ((lines (lines-of (judgement-explanation (judge (near-answer))))))
    (ok (equal lines
               '("accepted: status :optimal, accuracy 1/100"
                 "  held (:answered)"
                 "  held (not (:contradicted))"
                 "  held (not (:unsure))"
                 "  held (not (:coarse))"
                 "  no estimate, not judged for coarseness: :value y, :objective 0"))))
  ;; an exact answer has the line too
  (ok (equal (first (last (lines-of (judgement-explanation (judge (exact-answer))))))
             "  no estimate, not judged for coarseness: :value y, :objective 0"))
  ;; a stated estimate takes its quantity off the line
  (ok (equal (first (last (lines-of (judgement-explanation
                                     (judge (near-answer)
                                            :facts '((:expected :objective 0 12)))))))
             "  no estimate, not judged for coarseness: :value y"))
  ;; every quantity has an estimate: nothing is added
  (let ((text (judgement-explanation
               (judge (make-solution (boxed-problem) :optimal :values '((x . 3) (y . 1)))))))
    (ok (= (length (lines-of text)) 5))
    (ok (not (search "no estimate" text))))
  ;; an answer without values measured nothing
  (ok (not (search "no estimate"
                   (judgement-explanation (judge (make-solution (plan-problem) :infeasible))))))
  ;; EXPLAIN-JUDGEMENT writes the same text
  (let ((judgement (judge (near-answer))))
    (ok (equal (with-output-to-string (stream) (explain-judgement judgement stream))
               (judgement-explanation judgement)))))

(deftest the-quantities-without-an-estimate-are-named-in-order
  ;; values in declaration order, then the required rows, then the soft
  ;; rows, then the objectives; cap has an estimate
  (let* ((problem (make-problem :variables '(b a)
                                :constraints '((:constraint wish (= a b) :strength :weak)
                                               (:constraint cap (<= a 5))
                                               (:constraint zero (>= (- a b) 0)))
                                :objective '(:lex (:minimize a) (:minimize b))))
         (judgement (judge (make-solution problem :optimal :values '((b . 1) (a . 1))))))
    (ok (eq t (judgement-accepted-p judgement)))
    (ok (same-set-p (judgement-query judgement '(:no-estimate ?k ?s))
                    '(((?k . :value) (?s . b)) ((?k . :value) (?s . a))
                      ((?k . :row) (?s . zero)) ((?k . :row) (?s . wish))
                      ((?k . :objective) (?s . 0)) ((?k . :objective) (?s . 1)))))
    (ok (equal (first (last (lines-of (judgement-explanation judgement))))
               "  no estimate, not judged for coarseness: :value b, :value a, :row zero, :row wish, :objective 0, :objective 1"))))
