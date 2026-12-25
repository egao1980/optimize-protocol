(in-package #:optimize-protocol/tests)

;;; 0.7.0, after the independent review: the acceptance test of a run. It
;;; is asked when a bound alone makes the answer good enough, so the reason
;;; of ADVANCE-UNTIL-ACCEPTED and its judgement agree; and what it is made
;;; of (criteria, accuracy, facts) is read when it is made, before any
;;; search.

(deftest advance-until-accepted-stops-when-a-bound-makes-the-answer-good-enough
  ;; 9 at (3 0) with no bound; then a point that is no incumbent proves the
  ;; bound 19/2: within a tenth
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 3 0)
                                        (reporting 1 1 :bound 19/2)
                                        (reporting 0 0) (reporting 0 1) (reporting 1 0)))))
    (multiple-value-bind (solution judgement reason)
        (advance-until-accepted run :criteria *bounded-criteria*
                                    :facts '((:at-most :relative-gap 0 1/10))
                                    :budget 5)
      (ok (eq reason :accepted))
      (ok (judgement-accepted-p judgement))
      (ok (eql (run-steps run) 2))
      (ok (eql (solution-objective solution) 9))
      (ok (eql (solution-bound solution) 19/2)))))

(deftest-parametrize an-acceptance-test-reads-its-purpose-when-it-is-made
    ((keys condition)
     :rows '(((:accuracy :fine) type-error)
             ((:accuracy -1) type-error)
             ((:facts :near) type-error)
             ;; an estimate that is not a positive real
             ((:facts ((:expected :objective 0 -1))) optimize-syntax-error)
             ((:criteria nil) type-error)))
  (ok (typep (signalled (lambda () (apply #'acceptance-test keys))) condition))
  ;; and ADVANCE-UNTIL-ACCEPTED before it searches
  (let ((run (make-run (whole-problem) :backend (stepping '(1 1) '(2 1)))))
    (ok (typep (signalled (lambda () (apply #'advance-until-accepted run :budget 5 keys)))
               condition))
    (ok (eql (run-steps run) 0))
    (ok (eql (run-improvements run) 0))
    (ok (null (run-reason run)))))

(deftest-parametrize facts-logic-protocol-refuses-are-refused-when-the-test-is-made
    ((facts)
     :rows '(((:near))
             (((:at-most :gap 0 ?limit)))
             ((("gap" . 1)))))
  ;; logic-protocol's own condition, as JUDGE signals it
  (ok (typep (signalled (lambda () (acceptance-test :facts facts))) 'error))
  (ok (not (typep (signalled (lambda () (acceptance-test :facts facts))) 'type-error)))
  (let ((run (make-run (whole-problem) :backend (stepping '(1 1) '(2 1)))))
    (ok (typep (signalled (lambda () (advance-until-accepted run :budget 5 :facts facts)))
               'error))
    (ok (eql (run-steps run) 0))
    (ok (eql (run-improvements run) 0))))

(deftest a-good-acceptance-test-is-made-as-before
  (let ((test (acceptance-test :criteria *bounded-criteria* :accuracy 1/1000
                               :facts '((:at-most :relative-gap 0 1/10)
                                        (:expected :objective 0 10)))))
    (ok (functionp test))
    (ok (funcall test (whole-answer 2 2 :bound 11)))
    (ok (not (funcall test (whole-answer 2 1 :bound 11))))))
