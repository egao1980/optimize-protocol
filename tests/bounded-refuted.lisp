(in-package #:optimize-protocol/tests)

;;; 0.7.1, the owner's decision on optimize-protocol#27: a proven :OPTIMAL
;;; answer is bounded under *BOUNDED-CRITERIA*, also when it has no gap to
;;; measure (a :lex objective, a soft row, no objective); and
;;; SOLUTION-WITH-BOUND signals OPTIMIZE-REFUTED-BOUND, as a run does, for
;;; an exact answer that is strictly better than the bound.
;;;
;;; The problem is WHOLE-PROBLEM: maximise 3x + 2y, so 8 at (2 1) and 11 at
;;; (3 1), the optimum.

(defun bounded-p (solution &rest keys)
  "True when *BOUNDED-CRITERIA* accept SOLUTION."
  (judgement-accepted-p (apply #'judge solution :criteria *bounded-criteria* keys)))

(defun refutations (restart solution bound)
  "Two values: SOLUTION-WITH-BOUND of SOLUTION and BOUND, with each
OPTIMIZE-REFUTED-BOUND answered by RESTART, a function of the condition; and
the bounds that were refuted, in order."
  (let* ((refuted '())
         (bounded (with-bound-restart
                   (lambda (condition)
                     (push (optimize-refuted-bound-bound condition) refuted)
                     (funcall restart condition))
                   (lambda () (solution-with-bound solution bound)))))
    (values bounded (nreverse refuted))))

;;; A proof is as good as a measured gap

(deftest-parametrize a-proven-optimum-is-bounded
    ((objective constraints)
     :rows '(;; one objective: its own bound, as before
             ((:maximize (+ (* 3 x) (* 2 y))) ())
             ;; no bound, so no gap fact
             ((:lex (:maximize x) (:maximize y)) ())
             ((:maximize (+ (* 3 x) (* 2 y)))
              ((:constraint wish (= y 5) :strength :weak)))
             (nil ())))
  (let ((problem (whole-problem :objective objective :constraints constraints)))
    (let ((solution (solve problem :backend (reference))))
      (ok (eq (solution-status solution) :optimal))
      (ok (bounded-p solution)))
    ;; the same purpose stops a run
    (ok (eq (nth-value 2 (advance-until-accepted (make-run problem :backend (reference))
                                                 :criteria *bounded-criteria*))
            :accepted))))

(deftest-parametrize a-point-without-a-proof-or-a-bound-is-not-bounded
    ((objective constraints)
     :rows '(((:maximize (+ (* 3 x) (* 2 y))) ())
             ((:lex (:maximize x) (:maximize y)) ())
             ((:maximize (+ (* 3 x) (* 2 y)))
              ((:constraint wish (= y 5) :strength :weak)))
             (nil ())))
  (let ((judgement (judge (make-solution (whole-problem :objective objective
                                                        :constraints constraints)
                                         :feasible :values (at 2 1))
                          :criteria *bounded-criteria*)))
    (ok (not (judgement-accepted-p judgement)))
    ;; one line for each of the two rules
    (ok (search (format nil "~2Tfailed (:bounded)~@
                             ~4Tno (:measured :gap 0 ?lo ?hi)~@
                             ~4Tno (:status :optimal)")
                (judgement-explanation judgement)))))

(deftest-parametrize an-answer-without-a-point-is-not-bounded
    ((status keys)
     :rows '((:budget ())
             (:budget (:bound 11))
             (:infeasible ())))
  (ok (not (bounded-p (apply #'make-solution (whole-problem) status keys)))))

(deftest a-limit-on-the-gap-still-refuses-a-bounded-answer
  (ok (bounded-p (whole-answer 2 1 :bound 11) :facts '((:at-most :gap 0 3))))
  (ok (not (bounded-p (whole-answer 2 1 :bound 11) :facts '((:at-most :gap 0 2))))))

;;; SOLUTION-WITH-BOUND and a bound the answer refutes

(deftest-parametrize an-answer-in-hand-refutes-a-bound
    ((objective given refuted)
     :rows '(;; maximise: 8 at (2 1); a bound below it is false
             ((:maximize (+ (* 3 x) (* 2 y))) 7 (7 8 nil))
             ((:maximize (+ (* 3 x) (* 2 y))) 15/2 (15/2 8 nil))
             ;; read with RATIONAL before it is compared
             ((:maximize (+ (* 3 x) (* 2 y))) 7.5d0 (15/2 8 nil))
             ((:maximize (+ (* 3 x) (* 2 y))) 8 nil)
             ((:maximize (+ (* 3 x) (* 2 y))) 17/2 nil)
             ((:maximize (+ (* 3 x) (* 2 y))) nil nil)
             ;; minimise: a bound above it is false
             ((:minimize (+ (* 3 x) (* 2 y))) 9 (9 8 nil))
             ((:minimize (+ (* 3 x) (* 2 y))) 8 nil)
             ((:minimize (+ (* 3 x) (* 2 y))) 7 nil)))
  (let ((solution (make-solution (whole-problem :objective objective)
                                 :feasible :values (at 2 1))))
    ;; (bound objective run): there is no run
    (ok (equal (refutation (lambda () (solution-with-bound solution given))) refuted))))

(deftest what-is-not-compared-with-a-bound
  ;; an inexact answer
  (let ((inexact (whole-answer 2 1 :exact-p nil)))
    (ok (eql (solution-bound (solution-with-bound inexact 7)) 7)))
  ;; an answer without values
  (let ((budget (make-solution (whole-problem) :budget)))
    (ok (eql (solution-bound (solution-with-bound budget 0)) 0)))
  ;; a proven one is its own bound
  (let ((proven (make-solution (whole-problem) :optimal :values (at 3 1))))
    (ok (eq (solution-with-bound proven 7) proven))))

(deftest-parametrize an-answer-without-one-objective-refutes-nothing
    ((objective constraints)
     :rows '((nil ())
             ((:lex (:maximize x) (:maximize y)) ())
             ((:maximize (+ (* 3 x) (* 2 y)))
              ((:constraint wish (= y 5) :strength :weak)))))
  (let ((solution (make-solution (whole-problem :objective objective
                                                :constraints constraints)
                                 :feasible :values (at 2 1))))
    (ok (eq (solution-with-bound solution 0) solution))))

(deftest a-refuted-bound-is-answered-with-another
  (multiple-value-bind (solution refuted)
      (refutations (lambda (condition) (use-value 11 condition)) (whole-answer 2 1) 7)
    (ok (equal refuted '(7)))
    (ok (eql (solution-bound solution) 11))
    (ok (eql (solution-gap solution) 3))
    (ok (equal (solution-values solution) (at 2 1)))
    (ok (bounded-p solution)))
  ;; read with RATIONAL, as the argument is
  (ok (eql (solution-bound (refutations (lambda (condition) (use-value 11.5d0 condition))
                                        (whole-answer 2 1) 7))
           23/2)))

(deftest another-refuted-bound-is-signalled-again
  (let ((others (list 5 15/2 8)))
    (multiple-value-bind (solution refuted)
        (refutations (lambda (condition) (use-value (pop others) condition))
                     (whole-answer 2 1) 7)
      (ok (equal refuted '(7 5 15/2)))
      (ok (null others))
      (ok (eql (solution-bound solution) 8))
      (ok (eql (solution-gap solution) 0)))))

(deftest continue-leaves-the-answer-without-a-bound
  ;; the bound it had goes too: the caller asked for another
  (dolist (answer (list (whole-answer 2 1) (whole-answer 2 1 :bound 11)))
    (multiple-value-bind (solution refuted) (refutations #'continue answer 7)
      (ok (equal refuted '(7)))
      (ok (null (solution-bound solution)))
      (ok (null (solution-gap solution)))
      (ok (eq (solution-status solution) :feasible))
      (ok (equal (solution-values solution) (at 2 1)))
      (ok (eql (solution-objective solution) 8))
      (ok (not (bounded-p solution))))))

(deftest a-refuted-bound-leaves-the-answer-in-hand-as-it-was
  (let ((answer (whole-answer 2 1 :bound 11)))
    (ok (equal (refutation (lambda () (solution-with-bound answer 7))) '(7 8 nil)))
    (ok (eql (solution-bound answer) 11))
    (ok (eql (solution-gap answer) 3))))

(deftest the-report-of-a-refuted-bound-without-a-run
  (let ((condition (signalled (lambda () (solution-with-bound (whole-answer 2 1) 7)))))
    (ok (typep condition 'optimize-refuted-bound))
    (ok (typep condition 'optimize-error))
    (ok (equal (princ-to-string condition)
               "The bound 7 is refuted: a point of the problem, checked exactly, has the objective 8"))))

(deftest a-run-signals-a-refuted-bound-once
  (let* ((times 0)
         (run (make-run (whole-problem) :backend (puppet (reporting-point 2 1)) :bound 7))
         (solution (with-bound-restart (lambda (condition)
                                         (incf times)
                                         (use-value 11 condition))
                     (lambda () (advance run :budget 5)))))
    (ok (eql times 1))
    (ok (eql (solution-bound solution) 11))
    (ok (eql (solution-bound (run-solution run)) 11))
    (ok (eql times 1))))
