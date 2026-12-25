(in-package #:optimize-protocol/tests)

;;; 0.7.0, good enough for an answer that is not proven: the facts of a
;;; black-box objective, *BOUNDED-CRITERIA*, ACCEPTANCE-TEST as the UNTIL of
;;; a run and ADVANCE-UNTIL-ACCEPTED. The default criteria are those of
;;; 0.4.0, unchanged: an answer without a bound has no gap to judge, and a
;;; limit on a quantity that is not measured contradicts nothing.
;;;
;;; The whole numbers: maximise 3x + 2y, 11 at (3 1). With the bound 11 the
;;; gap of 5 at (1 1) is 6 and 6/5 of the objective, of 8 at (2 1) it is 3
;;; and 3/8, of 10 at (2 2) it is 1 and 1/10, of 11 it is 0.

(defun whole-answer (x y &rest keys)
  (apply #'make-solution (whole-problem) :feasible
         :values (list (cons 'x x) (cons 'y y)) keys))

(defun facts-about (kinds solution &rest keys)
  "The facts of SOLUTION whose quantity is of one of KINDS, in their order."
  (remove-if-not (lambda (fact) (member (second fact) kinds))
                 (apply #'answer-facts solution keys)))

(defun stepping (&rest points)
  "A puppet that reports each (x y) of POINTS in turn."
  (apply #'puppet (loop for (x y) in points collect (reporting x y))))

;;; The default criteria are unchanged

(deftest the-default-criteria-take-an-answer-without-a-bound
  (let ((unbounded (whole-answer 1 1)))
    (ok (judgement-accepted-p (judge unbounded)))
    ;; a limit on the gap says nothing of an answer that has no gap
    (ok (judgement-accepted-p (judge unbounded :facts '((:at-most :relative-gap 0 1/10)))))
    (ok (judgement-accepted-p (judge unbounded :facts '((:at-most :gap 0 0)))))
    ;; with a bound the same limit decides
    (ok (not (judgement-accepted-p (judge (whole-answer 1 1 :bound 11)
                                          :facts '((:at-most :relative-gap 0 1/10))))))
    (ok (judgement-accepted-p (judge (whole-answer 2 2 :bound 11)
                                     :facts '((:at-most :relative-gap 0 1/10)))))
    ;; which is why there are criteria that want a bound
    (ok (not (judgement-accepted-p (judge unbounded :criteria *bounded-criteria*))))))

;;; *BOUNDED-CRITERIA*

(deftest the-bounded-criteria-are-the-default-and-a-bound
  (ok (typep *bounded-criteria* 'criteria))
  (ok (equal (criteria-goal *bounded-criteria*)
             '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse))
               (:bounded))))
  ;; the rules of the default, in order, then two: a measured gap, a proof
  (ok (= (length (criteria-rules *bounded-criteria*)) 13))
  (ok (equal (subseq (criteria-rules *bounded-criteria*) 0 11)
             (criteria-rules *default-criteria*)))
  (ok (equal (criteria-facts *bounded-criteria*) (criteria-facts *default-criteria*)))
  ;; the default criteria are those of 0.4.0
  (ok (equal (criteria-goal *default-criteria*)
             '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse)))))
  (ok (= (length (criteria-rules *default-criteria*)) 11))
  (ok (equal (criteria-facts *default-criteria*)
             (list (list :coarseness-limit +default-coarseness-limit+)))))

(deftest-parametrize the-bounded-criteria-want-a-measured-gap
    ((status keys accepted)
     :rows '(;; no bound, no gap
             (:feasible (:values ((x . 2) (y . 1))) nil)
             (:feasible (:values ((x . 3) (y . 1))) nil)
             ;; any bound is a bound: how near is the caller's purpose
             (:feasible (:values ((x . 2) (y . 1)) :bound 11) t)
             (:feasible (:values ((x . 0) (y . 0)) :bound 1000) t)
             ;; a proven optimum has its objective for a bound
             (:optimal (:values ((x . 3) (y . 1))) t)
             ;; no answer
             (:budget () nil)
             (:budget (:bound 11) nil)
             (:infeasible () nil)))
  (let ((solution (apply #'make-solution (whole-problem) status keys)))
    (ok (eq (judgement-accepted-p (judge solution :criteria *bounded-criteria*)) accepted))))

(deftest the-bounded-criteria-say-what-is-missing
  (let ((judgement (judge (whole-answer 2 1) :criteria *bounded-criteria*)))
    (ok (equal (judgement-results judgement)
               '(((:answered) . t) ((not (:contradicted)) . t) ((not (:unsure)) . t)
                 ((not (:coarse)) . t) ((:bounded) . nil))))
    (ok (equal (judgement-explanation judgement)
               (format nil "not accepted: status :feasible, accuracy 0~@
                            ~2Theld (:answered)~@
                            ~2Theld (not (:contradicted))~@
                            ~2Theld (not (:unsure))~@
                            ~2Theld (not (:coarse))~@
                            ~2Tfailed (:bounded)~@
                            ~4Tno (:measured :gap 0 ?lo ?hi)~@
                            ~4Tno (:status :optimal)")))))

(deftest-parametrize a-limit-on-the-gap-with-the-bounded-criteria
    ((x y facts accepted)
     :rows '((1 1 ((:at-most :relative-gap 0 1/10)) nil)
             (2 1 ((:at-most :relative-gap 0 1/10)) nil)
             (2 2 ((:at-most :relative-gap 0 1/10)) t)
             (3 1 ((:at-most :relative-gap 0 1/10)) t)
             (2 1 ((:at-most :relative-gap 0 3/8)) t)
             (2 2 ((:at-most :gap 0 1)) t)
             (2 2 ((:at-most :gap 0 1/2)) nil)
             (3 1 ((:at-most :gap 0 0)) t)))
  (ok (eq (judgement-accepted-p (judge (whole-answer x y :bound 11)
                                       :criteria *bounded-criteria* :facts facts))
          accepted))
  ;; without a bound the limit is not reached: there is nothing to limit
  (ok (not (judgement-accepted-p (judge (whole-answer x y)
                                        :criteria *bounded-criteria* :facts facts)))))

;;; The facts of a black-box objective

(deftest the-objective-of-a-black-box-is-measured-and-has-no-estimate
  (let ((solution (make-solution (black-bowl-problem) :feasible :values (at 2 1))))
    ;; the number the function gave; the problem says nothing of its size
    (ok (equal (facts-about '(:objective :bound :gap :relative-gap) solution)
               '((:measured :objective 0 3 3) (:no-estimate :objective 0))))
    ;; the values and the rows are those of any problem
    (ok (member '(:measured :row cap 3 3) (answer-facts solution) :test #'equal))
    (ok (member '(:at-most :row cap 5) (answer-facts solution) :test #'equal))
    (ok (member '(:expected :value x 5) (answer-facts solution) :test #'equal))))

(deftest-parametrize the-facts-of-a-black-box-answer
    ((function status x y keys facts)
     :rows '(;; a bound: the gap between the number and it
             (bowl :feasible 2 1 (:bound 2)
              ((:measured :objective 0 3 3) (:no-estimate :objective 0)
               (:measured :bound 0 2 2) (:measured :gap 0 1 1)
               (:measured :relative-gap 0 1/3 1/3)))
             ;; a float of the function is its exact value
             (half-bowl :feasible 0 0 (:bound 1/2)
              ((:measured :objective 0 6 6) (:no-estimate :objective 0)
               (:measured :bound 0 1/2 1/2) (:measured :gap 0 11/2 11/2)
               (:measured :relative-gap 0 11/12 11/12)))
             ;; an optimum someone vouches for: no gap
             (bowl :optimal 3 1 ()
              ((:measured :objective 0 2 2) (:no-estimate :objective 0)
               (:measured :bound 0 2 2) (:measured :gap 0 0 0)
               (:measured :relative-gap 0 0 0)))
             ;; an inexact answer: the number is read at the accuracy, as a
             ;; value is: 3 within a tenth of itself, the bound 2 likewise;
             ;; the gap is between 27/10 - 11/5 and 33/10 - 9/5, over the
             ;; objective
             (bowl :feasible 2 1 (:bound 2 :exact-p nil :accuracy 1/10)
              ((:measured :objective 0 27/10 33/10) (:no-estimate :objective 0)
               (:measured :bound 0 9/5 11/5) (:measured :gap 0 1/2 3/2)
               (:measured :relative-gap 0 5/33 5/9)))))
  (let ((solution (apply #'make-solution (black-bowl-problem :function function) status
                         :values (at x y) keys)))
    (ok (equal (facts-about '(:objective :bound :gap :relative-gap) solution) facts))))

(deftest a-black-box-answer-is-judged
  (let* ((solution (make-solution (black-bowl-problem) :feasible :values (at 2 1) :bound 2))
         (judgement (judge solution)))
    (ok (judgement-accepted-p judgement))
    (ok (equal (judgement-explanation judgement)
               (format nil "accepted: status :feasible, accuracy 0~@
                            ~2Theld (:answered)~@
                            ~2Theld (not (:contradicted))~@
                            ~2Theld (not (:unsure))~@
                            ~2Theld (not (:coarse))~@
                            ~2Tno estimate, not judged for coarseness: :objective 0")))
    ;; the caller's purpose: a limit on the objective, on the gap
    (ok (judgement-accepted-p (judge solution :facts '((:at-most :objective 0 3)))))
    (ok (not (judgement-accepted-p (judge solution :facts '((:at-most :objective 0 5/2))))))
    (ok (judgement-accepted-p (judge solution :criteria *bounded-criteria*
                                              :facts '((:at-most :relative-gap 0 1/3)))))
    (ok (not (judgement-accepted-p (judge solution :criteria *bounded-criteria*
                                                   :facts '((:at-most :relative-gap 0 1/4))))))
    ;; the caller's estimate takes the place of the one there is not
    (let ((stated (judge solution :facts '((:expected :objective 0 10)))))
      (ok (judgement-accepted-p stated))
      (ok (member '(:expected :objective 0 10) (judgement-facts stated) :test #'equal))
      (ok (not (member '(:no-estimate :objective 0) (judgement-facts stated)
                       :test #'equal))))))

;;; ACCEPTANCE-TEST

(deftest an-acceptance-test-is-a-function-of-a-solution
  (let ((default (acceptance-test))
        (bounded (acceptance-test :criteria *bounded-criteria*))
        (near (acceptance-test :criteria *bounded-criteria*
                               :facts '((:at-most :relative-gap 0 1/10)))))
    (ok (functionp default))
    ;; exactly T or NIL: what JUDGEMENT-ACCEPTED-P says
    (ok (eq (funcall default (whole-answer 2 1)) t))
    (ok (eq (funcall default (make-solution (whole-problem) :budget)) nil))
    (ok (eq (funcall bounded (whole-answer 2 1)) nil))
    (ok (eq (funcall bounded (whole-answer 2 1 :bound 11)) t))
    (ok (eq (funcall near (whole-answer 2 1 :bound 11)) nil))
    (ok (eq (funcall near (whole-answer 2 2 :bound 11)) t))))

(deftest an-acceptance-test-reads-with-the-accuracy-it-was-given
  ;; d: x <= 3 at x = 3 read within a hundredth crosses its limit; :STRICT
  ;; makes that not good enough
  (let ((solution (whole-answer 3 1)))
    (ok (funcall (acceptance-test :facts '((:strict :row))) solution))
    (ok (not (funcall (acceptance-test :accuracy 1/100 :facts '((:strict :row))) solution)))
    (ok (eq (funcall (acceptance-test :accuracy 1/100 :facts '((:strict :row))) solution)
            (judgement-accepted-p (judge solution :accuracy 1/100
                                                  :facts '((:strict :row))))))))

(deftest an-acceptance-test-checks-its-criteria-when-it-is-made
  (ok (signals (setf *heuristic-sink* (acceptance-test :criteria :strict)) 'type-error))
  (ok (signals (setf *heuristic-sink* (acceptance-test :criteria nil)) 'type-error)))

(deftest an-acceptance-test-is-the-until-of-a-run
  (let* ((run (make-run (whole-problem)
                        :backend (stepping '(1 1) '(2 1) '(2 2) '(3 1))
                        :bound 11
                        :until (acceptance-test :criteria *bounded-criteria*
                                                :facts '((:at-most :relative-gap 0 3/8)))))
         (values (multiple-value-list (advance run))))
    (ok (eq (second values) :accepted))
    (ok (eql (solution-objective (first values)) 8))
    (ok (eql (run-steps run) 2)))
  ;; and of SOLVE
  (let ((solution (solve (whole-problem)
                         :backend (stepping '(1 1) '(2 1) '(2 2) '(3 1))
                         :bound 11
                         :until (acceptance-test :criteria *bounded-criteria*
                                                 :facts '((:at-most :relative-gap 0 1/10))))))
    (ok (eql (solution-objective solution) 10))))

;;; ADVANCE-UNTIL-ACCEPTED

(deftest advance-until-accepted-stops-at-the-first-good-enough
  (let* ((run (make-run (whole-problem)
                        :backend (stepping '(1 1) '(2 1) '(2 2) '(3 1))
                        :bound 11))
         (values (multiple-value-list
                  (advance-until-accepted run :criteria *bounded-criteria*
                                              :facts '((:at-most :relative-gap 0 1/10))))))
    (ok (= (length values) 3))
    (destructuring-bind (solution judgement reason) values
      (ok (eql (solution-objective solution) 10))
      (ok (eq solution (run-solution run)))
      (ok (typep judgement 'judgement))
      (ok (judgement-accepted-p judgement))
      ;; the judgement of that answer by those criteria and facts
      (ok (eq (judgement-solution judgement) solution))
      (ok (eq (judgement-criteria judgement) *bounded-criteria*))
      (ok (member '(:at-most :relative-gap 0 1/10) (judgement-facts judgement) :test #'equal))
      (ok (member '(:measured :relative-gap 0 1/10 1/10) (judgement-facts judgement)
                  :test #'equal))
      (ok (eq reason :accepted)))
    (ok (eql (run-steps run) 3))
    ;; a stricter purpose: on it goes
    (destructuring-bind (solution judgement reason)
        (multiple-value-list
         (advance-until-accepted run :criteria *bounded-criteria*
                                     :facts '((:at-most :relative-gap 0 1/20))))
      (ok (eql (solution-objective solution) 11))
      (ok (judgement-accepted-p judgement))
      (ok (eq reason :accepted))
      (ok (eql (run-steps run) 4)))))

(deftest advance-until-accepted-judges-by-the-default-criteria
  ;; which take the first answer there is
  (let ((run (make-run (whole-problem) :backend (stepping '(1 1) '(2 1) '(3 1)))))
    (destructuring-bind (solution judgement reason)
        (multiple-value-list (advance-until-accepted run))
      (ok (eql (solution-objective solution) 5))
      (ok (judgement-accepted-p judgement))
      (ok (eq (judgement-criteria judgement) *default-criteria*))
      (ok (eq reason :accepted))
      (ok (eql (run-steps run) 1)))))

(deftest advance-until-accepted-says-why-the-answer-is-not-good-enough
  ;; no bound: the bounded criteria take nothing, and the search ends
  (let ((run (make-run (whole-problem) :backend (stepping '(1 1) '(2 1) '(3 1)))))
    (destructuring-bind (solution judgement reason)
        (multiple-value-list (advance-until-accepted run :criteria *bounded-criteria*))
      (ok (eql (solution-objective solution) 11))
      (ok (not (judgement-accepted-p judgement)))
      (ok (equal (first (last (judgement-results judgement))) '((:bounded) . nil)))
      (ok (search "no (:measured :gap 0 ?lo ?hi)" (judgement-explanation judgement)))
      (ok (eq reason :finished))))
  ;; out of budget before anything is found
  (let ((run (make-run (whole-problem) :backend (puppet (pausing) (reporting 3 1)) :bound 11)))
    (destructuring-bind (solution judgement reason)
        (multiple-value-list
         (advance-until-accepted run :criteria *bounded-criteria* :budget 1))
      (ok (eq (solution-status solution) :budget))
      (ok (not (judgement-accepted-p judgement)))
      (ok (eq (judgement-status judgement) :budget))
      (ok (eq reason :budget)))
    ;; a timeout of zero
    (ok (eq (nth-value 2 (advance-until-accepted run :criteria *bounded-criteria* :timeout 0))
            :timeout))
    (ok (eq (nth-value 2 (advance-until-accepted run :criteria *bounded-criteria*))
            :accepted))))

(deftest advance-until-accepted-on-a-backend-that-proves
  ;; the one-shot run of an exact backend: its answer is judged
  (destructuring-bind (solution judgement reason)
      (multiple-value-list
       (advance-until-accepted (make-run (whole-problem) :backend (reference))
                               :criteria *bounded-criteria*
                               :facts '((:at-most :gap 0 0))))
    (ok (eq (solution-status solution) :optimal))
    (ok (judgement-accepted-p judgement))
    (ok (eq reason :accepted))))

(deftest advance-until-accepted-on-the-climber
  (dolist (seed '(0 1 2))
    (let ((run (make-run (whole-problem) :backend (climber) :seed seed :bound 11)))
      (destructuring-bind (solution judgement reason)
          (multiple-value-list
           (advance-until-accepted run :criteria *bounded-criteria*
                                       :facts '((:at-most :relative-gap 0 1/10))
                                       :budget 500))
        (ok (>= (solution-objective solution) 10))
        (ok (judgement-accepted-p judgement))
        (ok (eq reason :accepted))
        (ok (eq (solution-status solution) :feasible)))))
  ;; a test is an end: no budget is needed
  (let ((run (make-run (whole-problem) :backend (climber) :seed 4)))
    (ok (eq (nth-value 2 (advance-until-accepted run)) :accepted))
    (ok (eql (run-improvements run) 1))))

(deftest advance-until-accepted-reads-its-arguments
  (let ((run (make-run (whole-problem) :backend (stepping '(1 1)))))
    (ok (signals (setf *heuristic-sink* (advance-until-accepted run :criteria :strict))
            'type-error))
    (ok (signals (setf *heuristic-sink* (advance-until-accepted run :budget -1))
            'type-error))
    (ok (signals (setf *heuristic-sink* (advance-until-accepted (whole-problem)))
            'type-error))
    (ok (eql (run-steps run) 0))))
