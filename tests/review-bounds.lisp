(in-package #:optimize-protocol/tests)

;;; 0.7.0, after the independent review: what a bound is. A bound is a
;;; claim about the optimum, so an exact point of the problem that is
;;; strictly better refutes it (OPTIMIZE-REFUTED-BOUND, with USE-VALUE and
;;; CONTINUE); UNTIL is asked whenever the answer as it stands changes, a
;;; tighter bound alone included; RUN-BOUND is the bound the answer carries.
;;;
;;; The problem is WHOLE-PROBLEM: maximise 3x + 2y, so 5 at (1 1), 8 at
;;; (2 1), 10 at (2 2) and 11 at (3 1), the optimum.

(defun signalled (thunk)
  "The error THUNK signals, or NIL when it returns. Shared by the review
tests: a condition is looked at after the unwinding, never inside OK."
  (handler-case (progn (funcall thunk) nil)
    (error (condition) condition)))

(defun refutation (thunk)
  "(bound objective run) of the OPTIMIZE-REFUTED-BOUND THUNK signals; NIL
when it signals none."
  (let ((condition (signalled thunk)))
    (and (typep condition 'optimize-refuted-bound)
         (list (optimize-refuted-bound-bound condition)
               (optimize-refuted-bound-objective condition)
               (optimize-refuted-bound-run condition)))))

(defun with-bound-restart (restart thunk)
  "The values of THUNK, each OPTIMIZE-REFUTED-BOUND answered by RESTART: a
function of the condition."
  (handler-bind ((optimize-refuted-bound restart))
    (funcall thunk)))

(defun reporting-point (x y &rest keys)
  "A step of a puppet that reports (X Y) with KEYS and goes on."
  (lambda (run)
    (apply #'report-incumbent run (at x y) keys)
    nil))

;;; SOLUTION-WITH-BOUND

(deftest-parametrize a-bound-an-exact-point-refutes
    ((objective x y bound refuted)
     :rows '(;; maximising: the bound says no point is worth more
             ((:maximize (+ (* 3 x) (* 2 y))) 2 1 7 t)
             ((:maximize (+ (* 3 x) (* 2 y))) 2 1 15/2 t)
             ((:maximize (+ (* 3 x) (* 2 y))) 2 1 7.5d0 t)
             ((:maximize (+ (* 3 x) (* 2 y))) 2 1 8 nil)
             ((:maximize (+ (* 3 x) (* 2 y))) 2 1 11 nil)
             ;; minimising: no point is worth less
             ((:minimize (+ (* 3 x) (* 2 y))) 2 1 9 t)
             ((:minimize (+ (* 3 x) (* 2 y))) 2 1 8 nil)
             ((:minimize (+ (* 3 x) (* 2 y))) 2 1 0 nil)))
  (let* ((answer (make-solution (whole-problem :objective objective) :feasible
                                :values (at x y)))
         (seen (refutation (lambda () (solution-with-bound answer bound)))))
    (if refuted
        (ok (equal seen (list (rational bound) 8 nil)))
        (progn
          (ok (null seen))
          (ok (eql (solution-bound (solution-with-bound answer bound))
                   (rational bound)))))))

(deftest a-refuted-bound-is-an-optimize-error
  (ok (typep (signalled (lambda () (solution-with-bound (whole-answer 2 1) 7)))
             'optimize-error)))

(deftest another-bound-for-a-refuted-one
  (let ((answer (whole-answer 2 1)))
    ;; USE-VALUE: the bound to use, read as any bound
    (let ((bounded (with-bound-restart (lambda (condition) (use-value 12.5d0 condition))
                     (lambda () (solution-with-bound answer 7)))))
      (ok (eql (solution-bound bounded) 25/2))
      (ok (equal (solution-values bounded) (solution-values answer))))
    ;; which is checked as the first was
    (let* ((offers (list 6 15/2 9))
           (bounded (with-bound-restart (lambda (condition) (use-value (pop offers) condition))
                      (lambda () (solution-with-bound answer 7)))))
      (ok (eql (solution-bound bounded) 9))
      (ok (null offers)))
    ;; CONTINUE: the solution without a bound, also when it had one
    (let ((unbounded (with-bound-restart #'continue
                       (lambda () (solution-with-bound (whole-answer 2 1 :bound 11) 7)))))
      (ok (null (solution-bound unbounded)))
      (ok (null (solution-gap unbounded)))
      (ok (equal (solution-values unbounded) (solution-values answer)))
      (ok (eq (solution-status unbounded) :feasible)))))

(deftest what-refutes-no-bound
  ;; an inexact point is not compared
  (ok (eql (solution-bound (solution-with-bound (whole-answer 2 1 :exact-p nil) 7)) 7))
  ;; an answer without values has nothing to compare
  (ok (eql (solution-bound (solution-with-bound (make-solution (whole-problem) :budget) 0))
           0))
  ;; a proven answer is returned as it is, as before
  (let ((proven (make-solution (whole-problem) :optimal :values (at 3 1))))
    (ok (eq (solution-with-bound proven 7) proven)))
  ;; MAKE-SOLUTION and SOLUTION-GAP are as published: unchecked, absolute
  (ok (eql (solution-gap (whole-answer 2 1 :bound 7)) 1)))

;;; The bound of a run against its incumbent

(deftest the-caller-s-bound-refuted-by-an-incumbent
  (let* ((seen '())
         (run (make-run (whole-problem)
                        :backend (puppet (reporting-point 1 1) (reporting-point 2 1))
                        :bound 6
                        :on-improve (lambda (solution) (push solution seen))))
         ;; 5 at (1 1) is within the bound; 8 at (2 1) refutes it
         (refuted (refutation (lambda () (advance run :budget 5)))))
    (ok (equal refuted (list 6 8 run)))
    ;; the incumbent was recorded first; the run has no bound from then on
    (ok (eql (solution-objective (run-solution run)) 8))
    (ok (eql (run-improvements run) 2))
    (ok (null (run-bound run)))
    (ok (null (solution-bound (run-solution run))))
    (ok (null (solution-gap (run-solution run))))
    ;; so the bounded criteria do not take the answer
    (ok (not (judgement-accepted-p
              (judge (run-solution run) :criteria *bounded-criteria*
                                        :facts '((:at-most :relative-gap 0 1/2))))))
    ;; the observer saw the first incumbent, with the bound it then had
    (ok (equal (mapcar #'solution-bound seen) '(6)))
    ;; and the run is usable
    (ok (eq (nth-value 1 (advance run :budget 5)) :finished))
    (ok (eql (solution-objective (run-solution run)) 8))))

(deftest continue-goes-on-without-a-bound
  (let* ((seen '())
         (run (make-run (whole-problem)
                        :backend (puppet (reporting-point 2 1) (reporting-point 3 1))
                        :bound 6
                        :on-improve (lambda (solution) (push solution seen))))
         (solution (with-bound-restart #'continue (lambda () (advance run :budget 5)))))
    (ok (eql (solution-objective solution) 11))
    (ok (null (run-bound run)))
    (ok (eql (run-improvements run) 2))
    ;; the observer is told after the restart: it sees the answers of the run
    (ok (equal (mapcar #'solution-bound seen) '(nil nil)))
    (ok (eq (first seen) solution))
    (ok (eq (run-reason run) :finished))))

(deftest use-value-gives-the-run-another-bound
  (let* ((seen '())
         (run (make-run (whole-problem)
                        :backend (puppet (reporting-point 2 1) (reporting-point 3 1))
                        :bound 6
                        :on-improve (lambda (solution) (push solution seen))))
         (solution (with-bound-restart (lambda (condition) (use-value 12 condition))
                     (lambda () (advance run :budget 5)))))
    (ok (eql (run-bound run) 12))
    (ok (eql (solution-bound solution) 12))
    (ok (eql (solution-gap solution) 1))
    (ok (equal (mapcar #'solution-bound seen) '(12 12)))))

(deftest a-backend-s-bound-refuted-by-its-own-point
  (let* ((run (make-run (whole-problem)
                        :backend (puppet (reporting-point 2 1 :bound 7))))
         (refuted (refutation (lambda () (advance run :budget 5)))))
    (ok (equal refuted (list 7 8 run)))
    (ok (eql (solution-objective (run-solution run)) 8))
    (ok (null (run-bound run)))))

(deftest a-later-bound-the-incumbent-refutes
  ;; 10 at (2 2) stands; a point that is no incumbent comes with the bound 9
  (let* ((run (make-run (whole-problem)
                        :backend (puppet (reporting-point 2 2) (reporting-point 1 1 :bound 9))
                        :bound 12))
         (refuted (refutation (lambda () (advance run :budget 5)))))
    (ok (equal refuted (list 9 10 run)))
    (ok (eql (solution-objective (run-solution run)) 10))
    (ok (eql (run-improvements run) 1))
    ;; no bound at all: the caller's went when the tighter one came
    (ok (null (run-bound run)))
    (ok (null (solution-bound (run-solution run))))))

(deftest a-bound-above-the-incumbent-when-minimising-is-refuted
  (let* ((run (make-run (whole-problem :objective '(:minimize (+ (* 3 x) (* 2 y))))
                        :backend (puppet (reporting-point 2 1))
                        :bound 9))
         (refuted (refutation (lambda () (advance run :budget 5)))))
    (ok (equal refuted (list 9 8 run)))
    (ok (null (run-bound run)))))

(deftest an-inexact-incumbent-refutes-no-bound
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting-point 2 1 :exact-p nil :accuracy 1/1000))
                       :bound 7)))
    (ok (null (signalled (lambda () (advance run :budget 5)))))
    (ok (eql (run-bound run) 7))
    (ok (eql (solution-bound (run-solution run)) 7))))

(deftest-parametrize a-refuted-bound-of-a-one-shot-run
    ((entry given refuted)
     ;; the answer is 8 at (2 1); its own bound, the caller's, or both
     :rows '(((:feasible :values ((x . 2) (y . 1))) 7 7)
             ((:feasible :values ((x . 2) (y . 1)) :bound 7) nil 7)
             ((:feasible :values ((x . 2) (y . 1)) :bound 12) 15/2 15/2)
             ((:feasible :values ((x . 2) (y . 1)) :bound 7) 12 7)))
  (let* ((backend (scripted entry))
         (seen '())
         (run (make-run (whole-problem) :backend backend :bound given
                                        :on-improve (lambda (solution) (push solution seen))))
         (signalled (refutation (lambda () (advance run)))))
    (ok (equal signalled (list refuted 8 run)))
    ;; recorded, finished, and without a bound
    (ok (eql (solution-objective (run-solution run)) 8))
    (ok (eql (run-improvements run) 1))
    (ok (null (run-bound run)))
    (ok (null (solution-bound (run-solution run))))
    (ok (null seen))
    (ok (eq (nth-value 1 (advance run)) :finished))
    (ok (= (length (scripted-backend-calls backend)) 1))))

(deftest the-restarts-of-a-refuted-bound-of-a-one-shot-run
  (flet ((run-with (restart)
           (let* ((seen '())
                  (backend (scripted '(:feasible :values ((x . 2) (y . 1)))))
                  (run (make-run (whole-problem)
                                 :backend backend :bound 7
                                 :on-improve (lambda (solution) (push solution seen))))
                  (solution (with-bound-restart restart (lambda () (advance run)))))
             (list solution seen run (first (scripted-backend-answers backend))))))
    ;; CONTINUE: the backend's own answer, which had no bound
    (destructuring-bind (solution seen run answer) (run-with #'continue)
      (ok (eq solution answer))
      (ok (equal seen (list solution)))
      (ok (null (run-bound run)))
      (ok (eq (run-reason run) :finished)))
    ;; USE-VALUE: that answer with the bound
    (destructuring-bind (solution seen run answer)
        (run-with (lambda (condition) (use-value 12 condition)))
      (ok (not (eq solution answer)))
      (ok (eql (solution-bound solution) 12))
      (ok (equal seen (list solution)))
      (ok (eql (run-bound run) 12)))))

;;; UNTIL and a bound that tightens

(deftest until-is-asked-when-only-the-bound-tightens
  (let* ((asked '())
         (improved 0)
         (said '())
         (run (make-run (whole-problem)
                        :backend (puppet
                                  (reporting 2 2)
                                  ;; no incumbent: only a bound
                                  (lambda (run)
                                    (let ((stop (report-incumbent run (at 1 1) :bound 21/2)))
                                      (push stop said)
                                      stop))
                                  (reporting 3 1))
                        :on-improve (lambda (solution)
                                      (declare (ignore solution))
                                      (incf improved))
                        :until (lambda (solution)
                                 (push (list (solution-objective solution)
                                             (solution-bound solution))
                                       asked)
                                 (and (solution-gap solution)
                                      (<= (solution-gap solution) 1/2))))))
    (multiple-value-bind (solution reason) (advance run :budget 5)
      (ok (eq reason :accepted))
      (ok (eql (run-steps run) 2))
      (ok (equal (reverse asked) '((10 nil) (10 21/2))))
      ;; no new incumbent: ON-IMPROVE is not called again
      (ok (eql improved 1))
      (ok (eql (run-improvements run) 1))
      ;; the backend is told to stop
      (ok (equal said '(t)))
      (ok (eql (solution-bound solution) 21/2))
      (ok (eq (run-solution run) solution)))))

(deftest until-is-not-asked-of-an-answer-that-did-not-change
  (let* ((asked 0)
         (run (make-run (whole-problem)
                        :backend (puppet (reporting-point 2 2 :bound 12)
                                         ;; not tighter, and no incumbent
                                         (reporting-point 1 1 :bound 12)
                                         (reporting-point 1 1 :bound 13)
                                         (reporting-point 1 1))
                        :until (lambda (solution)
                                 (declare (ignore solution))
                                 (incf asked)
                                 nil))))
    (advance run :budget 5)
    (ok (eql asked 1))
    (ok (eql (run-bound run) 12))))

;;; RUN-BOUND is the bound the answer carries

(deftest-parametrize a-problem-without-a-bound-gives-its-run-none
    ((objective constraints)
     :rows '((nil ())
             ((:lex (:maximize x) (:minimize y)) ())
             ((:maximize (+ (* 3 x) (* 2 y)))
              ((:constraint wish (= x 1) :strength :weak)))))
  (let ((problem (whole-problem :objective objective :constraints constraints)))
    ;; a run of a backend's own
    (let ((run (make-run problem
                         :backend (make-instance 'puppet
                                                 :capabilities (list :linear :integer :anytime
                                                                     :lex :strengths))
                         :bound 4)))
      (ok (null (run-bound run)))
      (ok (null (solution-bound (run-solution run)))))
    ;; the one-shot run, before and after its solve
    (let ((run (make-run problem :backend (reference) :bound 4)))
      (ok (null (run-bound run)))
      (advance run)
      (ok (null (run-bound run)))
      (ok (null (solution-bound (run-solution run)))))))

(deftest the-bound-of-a-run-without-an-objective-after-an-incumbent
  (let ((run (make-run (whole-problem :objective nil)
                       :backend (puppet (reporting-point 2 1 :bound 3))
                       :bound 4)))
    (advance run :budget 5)
    (ok (equal (solution-values (run-solution run)) (at 2 1)))
    (ok (null (run-bound run)))
    (ok (null (solution-bound (run-solution run))))))

(deftest-parametrize the-bound-of-a-one-shot-run-is-its-answer-s
    ((entry given bound)
     :rows '(;; a proven answer has its own bound, whatever the caller said
             ((:optimal :values ((x . 3) (y . 1))) 30 11)
             ((:optimal :values ((x . 3) (y . 1))) nil 11)
             ((:infeasible) 30 nil)
             ((:unbounded) 30 nil)
             ;; an answer that is not proven: the tighter of the two
             ((:feasible :values ((x . 2) (y . 1)) :bound 11) 12 11)
             ((:feasible :values ((x . 2) (y . 1)) :bound 12) 11 11)
             ((:budget :bound 10) 11 10)))
  (let ((run (make-run (whole-problem) :backend (scripted entry) :bound given)))
    ;; before the solve: what the caller gave
    (ok (eql (run-bound run) given))
    (advance run)
    (ok (eql (run-bound run) bound))
    (ok (eql (solution-bound (run-solution run)) bound))))
