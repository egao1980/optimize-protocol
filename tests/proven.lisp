(in-package #:optimize-protocol/tests)

;;; 0.7.0, the solution: SOLUTION-PROVEN-P, the predicate the status already
;;; states, and SOLUTION-WITH-BOUND, how an answer in hand is measured
;;; against a bound proven elsewhere. The problems are those of
;;; tests/feasible.lisp: the items (9 at (1 1 0)) and the whole numbers (11
;;; at (3 1)).

(defvar *heuristic-sink* nil
  "Receives the value of a call that must signal, so that the compiler
cannot drop the call. Shared by the 0.7.0 test files.")

(deftest-parametrize a-proven-status
    ((status keys proven)
     :rows '((:optimal (:values ((a . 1) (b . 1) (c . 0))) t)
             (:optimal (:values ((a . 1) (b . 1) (c . 0)) :duals ()) t)
             (:infeasible () t)
             (:infeasible (:multipliers ()) t)
             (:unbounded () t)
             ;; a point that is not proven optimal, with a bound or without
             (:feasible (:values ((a . 1) (b . 0) (c . 1))) nil)
             (:feasible (:values ((a . 1) (b . 1) (c . 0)) :bound 9) nil)
             (:budget () nil)
             (:budget (:bound 32/3) nil)))
  (let ((solution (apply #'make-solution (item-problem) status keys)))
    (ok (eq (solution-proven-p solution) proven))))

(deftest proven-wants-a-solution
  (ok (signals (setf *heuristic-sink* (solution-proven-p :optimal)) 'type-error))
  (ok (signals (setf *heuristic-sink* (solution-proven-p (item-problem))) 'type-error)))

(deftest the-reference-backend-proves-its-answers
  (ok (eq (solution-proven-p (solve (whole-problem) :backend (reference))) t))
  (ok (eq (solution-proven-p
           (solve (whole-problem :constraints '((>= x 9))) :backend (reference)))
          t)))

;;; SOLUTION-WITH-BOUND

(deftest a-feasible-answer-gets-a-bound
  ;; 3x + 2y at (2 1) is 8; the optimum, 11, is the bound: the gap is 3
  (let* ((problem (whole-problem))
         (plain (make-solution problem :feasible :values '((x . 2) (y . 1))))
         (bounded (solution-with-bound plain 11)))
    (ok (null (solution-bound plain)))
    (ok (eql (solution-bound bounded) 11))
    (ok (eql (solution-gap bounded) 3))
    ;; a fresh solution, equal in everything else
    (ok (not (eq bounded plain)))
    (ok (eq (solution-problem bounded) problem))
    (ok (eq (solution-status bounded) :feasible))
    (ok (equal (solution-values bounded) '((x . 2) (y . 1))))
    (ok (eql (solution-objective bounded) 8))
    (ok (equal (solution-certificate bounded) '(:feasible :values ((x . 2) (y . 1)))))
    (ok (solution-exact-p bounded))
    (ok (eql (solution-accuracy bounded) 0))
    ;; the answer in hand is not changed
    (ok (null (solution-bound plain)))
    (ok (null (solution-gap plain)))))

(deftest-parametrize a-bound-is-read-as-a-rational
    ((given bound gap)
     :rows '((11 11 3)
             (23/2 23/2 7/2)
             (11.5d0 23/2 7/2)
             (8 8 0)
             ;; a bound on the wrong side, refuted by the answer: no bound
             (5 nil nil)))
  (let ((bounded (handler-bind ((optimize-refuted-bound #'continue))
                   (solution-with-bound
                    (make-solution (whole-problem) :feasible :values '((x . 2) (y . 1)))
                    given))))
    (ok (eql (solution-bound bounded) bound))
    (ok (eql (solution-gap bounded) gap))))

(deftest a-bound-replaces-the-one-there-was
  (let ((stated (make-solution (whole-problem) :feasible :values '((x . 2) (y . 1))
                                                         :bound 12)))
    (ok (eql (solution-bound (solution-with-bound stated 11)) 11))
    (ok (eql (solution-bound (solution-with-bound stated 13)) 13))
    ;; NIL takes it away
    (ok (null (solution-bound (solution-with-bound stated nil))))
    (ok (null (solution-gap (solution-with-bound stated nil))))
    (ok (eql (solution-bound stated) 12))))

(deftest a-budget-answer-gets-a-bound-and-no-gap
  (let ((bounded (solution-with-bound (make-solution (whole-problem) :budget) 11)))
    (ok (eq (solution-status bounded) :budget))
    (ok (eql (solution-bound bounded) 11))
    (ok (null (solution-gap bounded)))
    (ok (null (solution-values bounded)))))

(deftest the-accuracy-of-an-answer-is-kept
  (let ((bounded (solution-with-bound
                  (make-solution (whole-problem) :feasible
                                 :values '((x . 2.0d0) (y . 1.0d0))
                                 :exact-p nil :accuracy 1/100)
                  11)))
    (ok (not (solution-exact-p bounded)))
    (ok (eql (solution-accuracy bounded) 1/100))
    (ok (eql (solution-bound bounded) 11))))

(deftest-parametrize a-proven-answer-is-returned-as-it-is
    ((status keys)
     :rows '((:optimal (:values ((x . 3) (y . 1))))
             (:optimal (:values ((x . 3) (y . 1)) :duals ((c . 2) (d . 1))))
             (:infeasible ())
             (:unbounded ())))
  ;; the bound of a proven optimum is its objective; the others have none
  ;; to speak of
  (let ((solution (apply #'make-solution (whole-problem) status keys)))
    (ok (eq (solution-with-bound solution 12) solution))
    (ok (eq (solution-with-bound solution nil) solution))))

(deftest-parametrize an-answer-without-one-objective-is-returned-as-it-is
    ((objective constraints)
     :rows '((nil ())
             ((:lex (:maximize x) (:maximize y)) ())
             ((:maximize (+ (* 3 x) (* 2 y)))
              ((:constraint wish (= y 5) :strength :weak)))))
  (let ((solution (make-solution (whole-problem :objective objective
                                                :constraints constraints)
                                 :feasible :values '((x . 2) (y . 1)))))
    (ok (null (solution-bound solution)))
    (ok (eq (solution-with-bound solution 11) solution))))

(deftest with-bound-checks-its-arguments
  (let ((solution (make-solution (whole-problem) :feasible :values '((x . 2) (y . 1)))))
    (ok (signals (setf *heuristic-sink* (solution-with-bound solution :eleven))
            'type-error))
    (ok (signals (setf *heuristic-sink* (solution-with-bound solution #c(1 1)))
            'type-error))
    (ok (signals (setf *heuristic-sink* (solution-with-bound (whole-problem) 11))
            'type-error))))
