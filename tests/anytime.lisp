(in-package #:optimize-protocol/tests)

;;; 0.7.0, the laws of an :ANYTIME backend, shown on the stand-ins of
;;; tests/climber.lisp: what the protocol gives BACKEND-RUN and does with
;;; what a backend reports (the puppet says exactly what is reported and
;;; when), and what a search that keeps its state in the run gets for free
;;; (the climber): going on equals one longer advance, a seed is the whole
;;; of the randomness, a larger budget is never worse.
;;;
;;; The whole numbers again: maximise 3x + 2y over integers in [0, 5] on
;;; c: x + y <= 4, d: x <= 3. 3x + 2y is 0 at (0 0), 5 at (1 1), 8 at (2 1)
;;; and at (0 4), 10 at (2 2), 11 at (3 1), the optimum.

(defun trail (problem &rest keys &key (backend (climber)) &allow-other-keys)
  "Run PROBLEM on BACKEND with the keys of MAKE-RUN and of ADVANCE: the
objectives ON-IMPROVE saw in order, the run and the reason."
  (let* ((seen '())
         (advance-keys (loop for (key value) on keys by #'cddr
                             when (member key '(:budget :timeout))
                               append (list key value)))
         (run-keys (loop for (key value) on keys by #'cddr
                         unless (member key '(:budget :timeout :backend))
                           append (list key value)))
         (run (apply #'make-run problem
                     :backend backend
                     :on-improve (lambda (solution)
                                   (push (solution-objective solution) seen))
                     run-keys))
         (reason (nth-value 1 (apply #'advance run advance-keys))))
    (values (reverse seen) run reason)))

(defun run-state (run)
  "What can be seen of RUN from outside."
  (let ((solution (run-solution run)))
    (list (solution-status solution) (solution-values solution)
          (solution-objective solution) (solution-bound solution)
          (run-steps run) (run-improvements run)
          (multiple-value-list (run-nearest run)))))

(defun no-point-problem ()
  "lo: x >= 5 against hi: x <= 3 over integers in [0, 9]: no point."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 9)
                             (y :kind :integer :lower 0 :upper 9))
                :constraints '((:constraint lo (>= x 5)) (:constraint hi (<= x 3)))
                :objective '(:maximize (+ x y))))

;;; What the protocol gives BACKEND-RUN

(deftest the-run-of-an-anytime-backend-is-the-backend-s
  (let* ((backend (climber))
         (problem (whole-problem))
         (run (make-run problem :backend backend :seed 7 :bound 12)))
    ;; what the stand-in says of itself: it searches, and proves nothing
    (ok (equal (backend-capabilities backend)
               '(:linear :integer :black-box :anytime :moves :heuristic)))
    (ok (not (member :anytime (backend-capabilities (boastful-backend)))))
    (ok (typep run 'climber-run))
    (ok (typep run 'anytime-run))
    ;; the protocol fills in what it was given
    (ok (eq (run-problem run) problem))
    (ok (eq (run-backend run) backend))
    (ok (eql (run-seed run) 7))
    (ok (eql (run-bound run) 12))
    ;; nothing is searched
    (ok (eql (run-steps run) 0))
    (ok (eql (run-improvements run) 0))
    (ok (null (run-reason run)))
    (ok (eq (solution-status (run-solution run)) :budget))
    (ok (eql (solution-bound (run-solution run)) 12))
    (ok (= (length (climber-made backend)) 1))))

(deftest-parametrize what-backend-run-is-given
    ((keys seed hint moves)
     :rows '((() 0 nil (:step))
             ((:seed nil :hint nil :moves nil) 0 nil (:step))
             ((:seed 41) 41 nil (:step))
             ;; the hint: declaration order, rationals, what was named
             ((:hint ((y . 1) (x . 2))) 0 ((x . 2) (y . 1)) (:step))
             ((:hint ((y . 1.5d0))) 0 ((y . 3/2)) (:step))
             ((:hint ((x . 40))) 0 ((x . 40)) (:step))
             ;; the moves as they were given
             ((:moves (:swap :step :step)) 0 nil (:swap :step :step))))
  (let* ((backend (climber))
         (problem (whole-problem)))
    (apply #'make-run problem :backend backend keys)
    (ok (equal (climber-made backend) (list (list problem seed hint moves))))))

(deftest a-solution-as-a-hint-is-its-values
  (let* ((backend (climber))
         (problem (whole-problem)))
    (make-run problem :backend backend
                      :hint (make-solution problem :feasible :values '((y . 1) (x . 2))))
    (ok (equal (third (first (climber-made backend))) '((x . 2) (y . 1))))
    (make-run problem :backend backend :hint (make-solution problem :budget))
    (ok (null (third (first (climber-made backend)))))))

(deftest the-default-moves-are-given-fresh
  (let* ((backend (climber))
         (problem (moves-problem)))
    (make-run problem :backend backend)
    (make-run problem :backend backend)
    (destructuring-bind (second first) (climber-made backend)
      (ok (equal (fourth first) '(:flip :step :nudge)))
      (ok (equal (fourth second) '(:flip :step :nudge)))
      (ok (not (eq (fourth first) (fourth second)))))))

(deftest sources-that-are-functions-reach-the-backend
  (let* ((backend (climber))
         (calls 0)
         (source (lambda (problem values random)
                   (declare (ignore problem values))
                   (incf calls)
                   (list :step 'x (- 1 (* 2 (random-integer random 2))))))
         (run (make-run (whole-problem) :backend backend :moves (list source))))
    (ok (eq (first (fourth (first (climber-made backend)))) source))
    (advance run :budget 30)
    ;; the first step looks at the start; x alone moves, so 3x is at most 9
    (ok (<= 1 calls 29))
    (ok (eql (run-steps run) 30))
    (ok (>= (solution-objective (run-solution run)) 9))))

(deftest-parametrize an-anytime-backend-declares-all-the-problem-requires
    ((keys missing)
     ;; no stages are made for it
     :rows '(((:constraints ((:constraint wish (= y 3) :strength :weak))) (:strengths))
             ((:objective (:lex (:maximize x) (:minimize y))) (:lex))
             ((:objective (:minimize (+ (* x x) y))) (:quadratic))))
  (let ((backend (climber))
        (seen nil))
    (block refused
      (handler-bind ((optimize-unsupported
                       (lambda (condition)
                         (setf seen (list (optimize-unsupported-backend condition)
                                          (optimize-unsupported-missing condition)
                                          (and (find-restart 'use-backend condition) t)))
                         (return-from refused))))
        (make-run (apply #'whole-problem keys) :backend backend)))
    (ok (equal seen (list backend missing t)))
    (ok (null (climber-made backend)))
    ;; the one-shot run of an exact backend takes them as SOLVE does
    (ok (typep (make-run (apply #'whole-problem keys) :backend (reference)) 'anytime-run))))

(defclass runless-backend (climber) ()
  (:documentation "Declares :ANYTIME and gives no run."))

(defmethod backend-run ((backend runless-backend) problem &key seed hint moves)
  (declare (ignore problem seed hint moves))
  :no-run)

(deftest backend-run-must-give-a-run
  (ok (signals (setf *heuristic-sink*
                     (make-run (whole-problem) :backend (make-instance 'runless-backend)))
               'type-error)))

;;; What the protocol does with an incumbent

(deftest an-incumbent-is-a-feasible-answer
  (let* ((seen '())
         (problem (whole-problem))
         (run (make-run problem :backend (puppet (reporting 2 1) (pausing))
                                :on-improve (lambda (solution) (push solution seen))))
         (values (multiple-value-list (advance run))))
    (destructuring-bind (solution reason) values
      (ok (eq reason :budget))
      (ok (eq (solution-status solution) :feasible))
      (ok (eq (solution-problem solution) problem))
      (ok (equal (solution-values solution) '((x . 2) (y . 1))))
      (ok (eql (solution-objective solution) 8))
      (ok (null (solution-bound solution)))
      (ok (null (solution-gap solution)))
      (ok (not (solution-proven-p solution)))
      (ok (equal (solution-certificate solution) '(:feasible :values ((x . 2) (y . 1)))))
      ;; the one ON-IMPROVE saw, and the answer of the run
      (ok (equal seen (list solution)))
      (ok (eq (run-solution run) solution)))
    (ok (eql (run-improvements run) 1))
    (ok (eql (run-steps run) 2))))

(deftest only-a-strictly-better-incumbent-counts
  (let* ((returned '())
         (step (lambda (x y)
                 (lambda (run)
                   (push (report-incumbent run (list (cons 'x x) (cons 'y y))) returned)
                   nil)))
         ;; 8, then 5 (worse), 8 by another point (as good), 10, 10 again, 11
         (backend (puppet (funcall step 2 1) (funcall step 1 1) (funcall step 0 4)
                          (funcall step 2 2) (funcall step 2 2) (funcall step 3 1))))
    (multiple-value-bind (objectives run reason) (trail (whole-problem) :backend backend)
      (ok (equal objectives '(8 10 11)))
      (ok (eql (run-improvements run) 3))
      (ok (eql (run-steps run) 6))
      (ok (equal (solution-values (run-solution run)) '((x . 3) (y . 1))))
      ;; the backend said it has finished: the answer is still not proven
      (ok (eq reason :finished))
      (ok (eq (solution-status (run-solution run)) :feasible))
      (ok (not (solution-proven-p (run-solution run)))))
    ;; nothing told the backend to stop
    (ok (equal returned '(nil nil nil nil nil nil)))))

(deftest the-smaller-is-better-when-minimising
  (let ((problem (whole-problem :objective '(:minimize (+ (* 3 x) (* 2 y))))))
    (ok (equal (trail problem :backend (puppet (reporting 2 1) (reporting 2 2) (reporting 1 1)
                                               (reporting 1 1) (reporting 0 0)))
               '(8 5 0)))))

(deftest without-an-objective-the-first-incumbent-is-the-answer
  (let* ((problem (whole-problem :objective nil))
         (run (make-run problem :backend (puppet (reporting 2 1) (reporting 3 1)))))
    (advance run :budget 5)
    (ok (eql (run-improvements run) 1))
    (ok (equal (solution-values (run-solution run)) '((x . 2) (y . 1))))
    (ok (null (solution-objective (run-solution run))))))

(deftest the-values-of-an-incumbent-are-a-solution-s
  ;; as MAKE-SOLUTION keeps them: in declaration order
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run)
                                          (report-incumbent run '((y . 1) (x . 2)))))
                       :on-improve #'identity)))
    (advance run)
    (ok (equal (solution-values (run-solution run)) '((x . 2) (y . 1))))
    (ok (equal (solution-values (run-solution run))
               (solution-values (make-solution (whole-problem) :feasible
                                               :values '((y . 1) (x . 2))))))))

(deftest-parametrize an-incumbent-must-be-a-point-of-the-problem
    ((x y)
     :rows '(;; breaks c, breaks d, outside the bounds, a fraction
             (3 2) (4 0) (0 -1) (5/2 1) (2.5d0 1)))
  (let* ((signalled nil)
         (after nil)
         (run (make-run (whole-problem)
                        :backend (puppet (reporting 1 1)
                                         (lambda (run)
                                           (handler-case
                                               (report-incumbent
                                                run (list (cons 'x x) (cons 'y y)))
                                             (optimize-error (condition)
                                               (setf signalled condition)))
                                           nil)
                                         (lambda (run)
                                           (setf after (run-state run))
                                           nil))
                        :on-improve #'identity)))
    (advance run)
    (ok (typep signalled 'optimize-error))
    ;; nothing was recorded
    (ok (equal after '(:feasible ((x . 1) (y . 1)) 5 nil 3 1 (nil nil))))
    (ok (eql (run-improvements run) 1))))

(deftest an-incumbent-names-every-variable
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run) (report-incumbent run '((x . 2)))))
                       :on-improve #'identity)))
    (ok (signals (setf *heuristic-sink* (advance run)) 'optimize-error))
    (ok (eql (run-improvements run) 0))))

(deftest an-inexact-incumbent-is-not-checked
  ;; a float backend's point: it says so, and how exact it is. Here it is
  ;; outside d: x <= 3 by a hair, and no integer
  (let* ((point '((x . 3.0000001d0) (y . 1.0d0)))
         (run (make-run (whole-problem)
                        :backend (puppet (lambda (run)
                                           (report-incumbent run point :exact-p nil
                                                                       :accuracy 1/1000)))
                        :on-improve #'identity))
         (solution (advance run)))
    (ok (eq (solution-status solution) :feasible))
    (ok (not (solution-exact-p solution)))
    (ok (eql (solution-accuracy solution) 1/1000))
    (ok (equal (solution-values solution) point))
    (ok (eql (run-improvements run) 1)))
  ;; said to be exact, it is refused
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run)
                                          (report-incumbent
                                           run '((x . 3.0000001d0) (y . 1.0d0)))))
                       :on-improve #'identity)))
    (ok (signals (setf *heuristic-sink* (advance run)) 'optimize-error))))

(deftest report-incumbent-wants-a-run
  (ok (signals (setf *heuristic-sink* (report-incumbent :run '((x . 2) (y . 1)))) 'type-error))
  (ok (signals (setf *heuristic-sink* (report-nearest nil '((x . 2) (y . 1)))) 'type-error))
  (ok (signals (setf *heuristic-sink* (run-deadline-passed-p (whole-problem))) 'type-error))
  (let ((run (make-run (whole-problem) :backend (puppet))))
    (ok (signals (setf *heuristic-sink*
                       (report-incumbent run '((x . 2) (y . 1)) :bound :twelve))
            'type-error))))

;;; The observers

(deftest on-improve-then-until-per-incumbent
  (let* ((events '())
         (run (make-run (whole-problem)
                        :backend (puppet (reporting 2 1) (reporting 1 1) (reporting 3 1))
                        :on-improve (lambda (solution)
                                      (push (list :improve (solution-objective solution))
                                            events))
                        :until (lambda (solution)
                                 (push (list :until (solution-objective solution)) events)
                                 nil))))
    (advance run)
    (ok (equal (reverse events) '((:improve 8) (:until 8) (:improve 11) (:until 11))))))

(deftest until-stops-the-advance-and-the-run-goes-on
  (let* ((backend (puppet (reporting 1 1) (reporting 2 1) (reporting 2 2) (reporting 3 1)))
         (told '())
         (run (make-run (whole-problem)
                        :backend backend
                        :until (lambda (solution) (>= (solution-objective solution) 8))))
         (one (multiple-value-list (advance run))))
    (ok (eq (second one) :accepted))
    (ok (eq (run-reason run) :accepted))
    (ok (eql (solution-objective (first one)) 8))
    ;; the backend was told to stop at the step that reported it
    (ok (eql (run-steps run) 2))
    ;; the incumbent still passes: nothing is searched
    (ok (eq (nth-value 1 (advance run)) :accepted))
    (ok (eql (run-steps run) 2))
    (ok (equal (puppet-run-advances run) '(nil)))
    ;; another test for this advance: on it goes
    (let ((two (multiple-value-list
                (advance run :until (lambda (solution)
                                      (push (solution-objective solution) told)
                                      (>= (solution-objective solution) 10))))))
      (ok (eq (second two) :accepted))
      (ok (eql (solution-objective (first two)) 10))
      (ok (eql (run-steps run) 3))
      ;; the incumbent there was, then the new one
      (ok (equal (reverse told) '(8 10))))
    ;; no test at all
    (let ((three (multiple-value-list (advance run :until nil :budget 5))))
      (ok (eq (second three) :finished))
      (ok (eql (solution-objective (first three)) 11)))))

(deftest report-incumbent-says-when-to-stop
  (let* ((returned '())
         (step (lambda (x y)
                 (lambda (run)
                   (let ((stop (report-incumbent run (list (cons 'x x) (cons 'y y)))))
                     (push (and stop t) returned)
                     stop))))
         (run (make-run (whole-problem)
                        :backend (puppet (funcall step 1 1) (funcall step 2 1)
                                         (funcall step 2 2) (funcall step 3 1))
                        :until (lambda (solution) (= (solution-objective solution) 8)))))
    (advance run)
    (ok (equal (reverse returned) '(nil t)))
    (advance run :until (constantly nil))
    (ok (equal (reverse returned) '(nil t nil nil)))))

(deftest stop-run-stops-the-advance-and-the-run-goes-on
  (let* ((untils 0)
         (run (make-run (whole-problem)
                        :backend (puppet (reporting 1 1) (reporting 2 1) (reporting 3 1))
                        :on-improve (lambda (solution)
                                      (when (= (solution-objective solution) 8)
                                        (stop-run)))
                        :until (lambda (solution)
                                 (declare (ignore solution))
                                 (incf untils)
                                 nil)))
         (one (multiple-value-list (advance run))))
    (ok (eq (second one) :stopped))
    (ok (eq (run-reason run) :stopped))
    ;; the incumbent it was stopped at is recorded
    (ok (eql (solution-objective (first one)) 8))
    (ok (eql (run-steps run) 2))
    ;; UNTIL is not asked about the incumbent that stopped the run
    (ok (eql untils 1))
    (let ((two (multiple-value-list (advance run))))
      (ok (eq (second two) :finished))
      (ok (eql (solution-objective (first two)) 11))
      (ok (eql (run-steps run) 3)))))

(deftest stop-run-takes-an-optional-condition
  ;; as CL:CONTINUE does; NIL is no condition
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 1 1) (reporting 2 1))
                       :on-improve (lambda (solution)
                                     (declare (ignore solution))
                                     (stop-run nil)))))
    (ok (eq (nth-value 1 (advance run)) :stopped))
    (ok (eql (run-steps run) 1))))

(deftest an-error-of-on-improve-leaves-the-run-usable
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 1 1) (reporting 2 1) (reporting 3 1))
                       :on-improve (lambda (solution)
                                     (when (= (solution-objective solution) 8)
                                       (error 'observer-broke))))))
    (ok (signals (setf *heuristic-sink* (advance run)) 'observer-broke))
    ;; recorded before the observer was called
    (ok (eql (solution-objective (run-solution run)) 8))
    (ok (eql (run-improvements run) 2))
    (ok (eq (nth-value 1 (advance run)) :finished))
    (ok (eql (solution-objective (run-solution run)) 11))))

;;; The bound

(deftest-parametrize the-bound-of-a-run-only-tightens
    ((given reported bounds)
     ;; maximising: the smaller the tighter. REPORTED: the :BOUND of each
     ;; of four reports (8, 5 which is no incumbent, 10, 11); BOUNDS: the
     ;; bound of the run after each
     :rows '((nil (nil nil nil nil) (nil nil nil nil))
             (15 (nil nil nil nil) (15 15 15 15))
             (nil (14 nil nil nil) (14 14 14 14))
             (15 (20 14 nil 12.5d0) (15 14 14 25/2))
             ;; a report that is no incumbent still says what it knows
             (nil (nil 13 nil nil) (nil 13 13 13))
             (12 (13 14 15 16) (12 12 12 12))))
  (let* ((after '())
         (points '((2 1) (1 1) (2 2) (3 1)))
         (run (make-run (whole-problem)
                        :backend (apply #'puppet
                                        (loop for (x y) in points
                                              for bound in reported
                                              collect (let ((x x) (y y) (bound bound))
                                                        (lambda (run)
                                                          (report-incumbent
                                                           run (list (cons 'x x) (cons 'y y))
                                                           :bound bound)
                                                          (push (list (run-bound run)
                                                                      (solution-bound
                                                                       (run-solution run)))
                                                                after)
                                                          nil))))
                        :bound given
                        :on-improve #'identity)))
    (advance run)
    ;; the bound of the run, which is the bound of its answer
    (ok (equal (reverse after) (loop for bound in bounds collect (list bound bound))))
    (ok (eql (solution-objective (run-solution run)) 11))
    (ok (eql (solution-gap (run-solution run))
             (and (first (last bounds)) (- (first (last bounds)) 11))))))

(deftest the-tighter-bound-when-minimising-is-the-larger
  (let ((run (make-run (whole-problem :objective '(:minimize (+ (* 3 x) (* 2 y))))
                       :backend (puppet (reporting 2 2 :bound 1) (reporting 2 1 :bound 3)
                                        (reporting 1 1 :bound 2))
                       :bound 0
                       :on-improve #'identity)))
    (advance run)
    (ok (eql (run-bound run) 3))
    (ok (eql (solution-bound (run-solution run)) 3))
    (ok (eql (solution-gap (run-solution run)) 2))))

(deftest an-answer-keeps-its-identity-while-its-bound-stands
  (let* ((seen '())
         (run (make-run (whole-problem)
                        :backend (puppet (reporting 2 1 :bound 14) (pausing)
                                         (reporting 1 1) (pausing)
                                         (reporting 0 0 :bound 12) (pausing))
                        :on-improve (lambda (solution) (push solution seen))))
         (one (advance run))
         (two (advance run))
         (three (advance run)))
    (ok (eq one (first seen)))
    (ok (eq two one))
    ;; a tighter bound and no new incumbent: the same point, a fresh answer
    (ok (not (eq three one)))
    (ok (equal (solution-values three) '((x . 2) (y . 1))))
    (ok (eql (solution-bound one) 14))
    (ok (eql (solution-bound three) 12))
    (ok (eq (run-solution run) three))
    (ok (= (length seen) 1))))

;;; The nearest point

(deftest the-nearest-point-of-a-run-without-an-incumbent
  (let* ((run (make-run (whole-problem)
                        :backend (puppet (lambda (run)
                                           (report-nearest run '((y . 2) (x . 4))))
                                         (pausing)
                                         (lambda (run) (report-nearest run '((x . 5) (y . 5))))
                                         (pausing)
                                         (reporting 1 1)
                                         (pausing)
                                         (lambda (run) (report-nearest run '((x . 4) (y . 0)))))
                        :on-improve #'identity))
         (one (multiple-value-list (advance run))))
    ;; no incumbent: the answer is :BUDGET, and the nearest point says
    ;; where the search is and which rows it breaks, in row order
    (ok (eq (second one) :budget))
    (ok (eq (solution-status (first one)) :budget))
    (ok (null (solution-values (first one))))
    (ok (equal (multiple-value-list (run-nearest run))
               '(((x . 4) (y . 2)) (c d))))
    ;; the last one reported
    (advance run)
    (ok (equal (multiple-value-list (run-nearest run))
               '(((x . 5) (y . 5)) (c d))))
    ;; fresh lists
    (ok (not (eq (run-nearest run) (run-nearest run))))
    ;; once there is an incumbent there is no nearest point
    (advance run)
    (ok (equal (multiple-value-list (run-nearest run)) '(nil nil)))
    (advance run)
    (ok (equal (multiple-value-list (run-nearest run)) '(nil nil)))
    (ok (eql (solution-objective (run-solution run)) 5))))

(deftest the-nearest-point-names-every-variable
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run) (report-nearest run '((x . 4)))))
                       :on-improve #'identity)))
    (ok (signals (setf *heuristic-sink* (advance run)) 'optimize-error))))

(deftest a-bound-row-can-be-what-the-nearest-point-breaks
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run)
                                          (report-nearest run '((x . 6) (y . -1)))))
                       :on-improve #'identity)))
    (advance run)
    (ok (equal (nth-value 1 (run-nearest run)) '(c d (:upper x) (:lower y))))))

;;; Budget, time, and a run with no end

(deftest the-budget-of-an-advance-is-the-backend-s-steps
  (let ((run (make-run (whole-problem) :backend (climber) :seed 3)))
    (ok (eq (nth-value 1 (advance run :budget 7)) :budget))
    (ok (eql (run-steps run) 7))
    (ok (eq (run-reason run) :budget))
    (ok (eq (nth-value 1 (advance run :budget 5)) :budget))
    (ok (eql (run-steps run) 12))
    ;; none
    (ok (eq (nth-value 1 (advance run :budget 0)) :budget))
    (ok (eql (run-steps run) 12))))

(deftest the-budget-signal-of-an-anytime-backend-reaches-the-caller
  (let ((run (make-run (whole-problem) :backend (climber) :seed 3))
        (seen '()))
    (ok (eq (nth-value 1 (handler-bind ((optimize-budget-exceeded
                                          (lambda (condition)
                                            (push (optimize-budget-exceeded-budget condition)
                                                  seen)
                                            (when (null (rest seen))
                                              (store-value 5 condition)))))
                           (advance run :budget 7)))
            :budget))
    ;; asked at 7, given 5 more, asked again
    (ok (equal seen '(7 7)))
    (ok (eql (run-steps run) 12))))

(deftest an-advance-with-no-end-is-refused
  (let* ((backend (climber))
         (run (make-run (whole-problem) :backend backend))
         (seen nil))
    (block refused
      (handler-bind ((optimize-unlimited-run
                       (lambda (condition)
                         (setf seen (list (optimize-unlimited-run-run condition)
                                          (typep condition 'optimize-error)
                                          (and (find-restart 'store-value condition) t)))
                         (return-from refused))))
        (advance run)))
    (ok (equal seen (list run t t)))
    (ok (eql (run-steps run) 0))
    ;; STORE-VALUE gives the advance a budget
    (ok (eq (nth-value 1 (handler-bind ((optimize-unlimited-run
                                          (lambda (condition) (store-value 9 condition))))
                           (advance run)))
            :budget))
    (ok (eql (run-steps run) 9))
    ;; a budget, a timeout, a test or an observer is an end
    (ok (eq (nth-value 1 (advance run :budget 1)) :budget))
    (ok (eq (nth-value 1 (advance run :timeout 0)) :timeout))
    (ok (eq (nth-value 1 (advance run :until (constantly t))) :accepted))
    (ok (eql (run-steps run) 10))
    ;; the same from SOLVE
    (ok (signals (setf *heuristic-sink* (solve (whole-problem) :backend backend))
            'optimize-unlimited-run))
    ;; a one-shot run ends by itself
    (ok (eq (nth-value 1 (advance (make-run (whole-problem) :backend (reference))))
            :finished))))

(deftest an-observer-is-an-end
  (let ((run (make-run (whole-problem) :backend (climber)
                                       :on-improve (lambda (solution)
                                                     (declare (ignore solution))
                                                     (stop-run)))))
    (ok (eq (nth-value 1 (advance run)) :stopped))
    (ok (eql (run-improvements run) 1))))

(defun ticking-clock (&optional (start 0))
  "A clock for *RUN-CLOCK*: START, START + 1, ... one more at each reading;
and the function that says how often it was read."
  (let ((now (1- start))
        (readings 0))
    (values (lambda () (incf readings) (incf now))
            (lambda () readings))))

(deftest-parametrize a-timeout-is-read-from-the-clock
    ((timeout steps readings)
     ;; the clock reads 0 when the advance starts, then one more each time
     ;; the backend asks: the deadline TIMEOUT has passed when the clock
     ;; reads it or more
     :rows '((3 2 4)
             (1 0 2)
             (5/2 2 4)
             (2.5d0 2 4)
             (10 9 11)))
  (multiple-value-bind (clock read) (ticking-clock)
    (let* ((run (make-run (whole-problem) :backend (climber) :seed 3))
           (reason (let ((*run-clock* clock))
                     (nth-value 1 (advance run :timeout timeout)))))
      (ok (eq reason :timeout))
      (ok (eq (run-reason run) :timeout))
      (ok (eql (run-steps run) steps))
      (ok (eql (funcall read) readings)))))

(deftest a-timeout-starts-at-each-advance
  (multiple-value-bind (clock read) (ticking-clock 100)
    (let ((*run-clock* clock)
          (run (make-run (whole-problem) :backend (climber) :seed 3)))
      (advance run :timeout 3)
      (advance run :timeout 3)
      (ok (eql (run-steps run) 4))
      (ok (eql (funcall read) 8))
      ;; the budget comes first when it is the smaller
      (ok (eq (nth-value 1 (advance run :timeout 50 :budget 3)) :budget))
      (ok (eql (run-steps run) 7))
      ;; one reading at the start, one before each of three steps
      (ok (eql (funcall read) 12))
      (ok (eq (nth-value 1 (advance run :timeout 2 :budget 30)) :timeout))
      (ok (eql (run-steps run) 8)))))

(deftest the-clock-is-not-read-without-a-timeout
  ;; the clock there is: a real number of seconds that does not go back
  (let ((now (funcall *run-clock*)))
    (ok (realp now))
    (ok (<= now (funcall *run-clock*))))
  (multiple-value-bind (clock read) (ticking-clock)
    (let ((*run-clock* clock)
          (run (make-run (whole-problem) :backend (climber) :seed 3)))
      (advance run :budget 20)
      (ok (eql (funcall read) 0))
      ;; nor for a timeout of zero
      (ok (eq (nth-value 1 (advance run :timeout 0)) :timeout))
      (ok (eql (funcall read) 0))
      (ok (eql (run-steps run) 20))
      ;; outside an advance no deadline has passed
      (ok (null (run-deadline-passed-p run)))
      (ok (eql (funcall read) 0)))))

(deftest a-finished-anytime-run-stays-finished
  (let* ((run (make-run (whole-problem) :backend (puppet (reporting 2 1) (reporting 3 1))
                                        :on-improve #'identity))
         (solution (advance run :budget 50)))
    (ok (eq (run-reason run) :finished))
    (dolist (keys (list '() '(:budget 5) '(:timeout 0) (list :until (constantly t))))
      (ok (equal (multiple-value-list (apply #'advance run keys))
                 (list solution :finished))))
    ;; the backend was not asked again
    (ok (equal (puppet-run-advances run) '(50)))
    (ok (eql (run-steps run) 2))))

;;; The laws of a search that keeps its state in the run

(deftest-parametrize going-on-equals-one-longer-advance
    ((seed budgets)
     :rows '((0 (1 59)) (0 (30 30)) (0 (59 1)) (0 (7 13 40)) (0 (1 1 1 1 56))
             (1 (20 40)) (5 (2 58)) (11 (33 27)) (11 (0 60 0))))
  (dolist (problem (list (whole-problem) (moves-problem) (no-point-problem) (black-bowl-problem)))
    (multiple-value-bind (objectives whole) (trail problem :seed seed :budget 60)
      (let* ((seen '())
             (run (make-run problem :backend (climber) :seed seed
                                    :on-improve (lambda (solution)
                                                  (push (solution-objective solution) seen)))))
        (dolist (budget budgets)
          (advance run :budget budget))
        (ok (equal (run-state run) (run-state whole)))
        (ok (equal (reverse seen) objectives))))))

(deftest-parametrize stopping-and-going-on-changes-nothing
    ((seed) :rows '((0) (1) (5) (11)))
  ;; a run stopped at each incumbent, or made to stop by the clock after
  ;; each step, arrives where one advance does
  (dolist (problem (list (whole-problem) (moves-problem) (black-bowl-problem)))
    (multiple-value-bind (objectives whole) (trail problem :seed seed :budget 60)
      (let* ((seen '())
             (stopped (make-run problem :backend (climber) :seed seed
                                        :on-improve (lambda (solution)
                                                      (push (solution-objective solution) seen)
                                                      (stop-run)))))
        (loop for taken = (run-steps stopped)
              while (< taken 60)
              do (advance stopped :budget (- 60 taken)))
        (ok (equal (run-state stopped) (run-state whole)))
        (ok (equal (reverse seen) objectives)))
      (let ((timed (make-run problem :backend (climber) :seed seed)))
        (let ((*run-clock* (ticking-clock)))
          ;; a timeout of 2: one step per advance
          (loop while (< (run-steps timed) 60)
                do (advance timed :timeout 2)))
        (ok (equal (run-state timed) (run-state whole)))))))

(deftest-parametrize a-seed-is-the-whole-of-the-randomness
    ((seed) :rows '((0) (1) (2) (99) (18446744073709551616)))
  (dolist (problem (list (whole-problem) (moves-problem) (black-bowl-problem)))
    (multiple-value-bind (first-objectives first-run) (trail problem :seed seed :budget 80)
      (multiple-value-bind (second-objectives second-run)
          ;; another backend object, another run
          (trail problem :seed seed :budget 80)
        (ok (equal first-objectives second-objectives))
        (ok (equal (run-state first-run) (run-state second-run)))))))

(deftest no-seed-is-the-seed-zero
  (ok (equal (run-state (nth-value 1 (trail (moves-problem) :budget 80)))
             (run-state (nth-value 1 (trail (moves-problem) :seed 0 :budget 80)))))
  ;; and seeds differ: of these six, not all the trails are one trail
  (ok (< 1 (length (remove-duplicates
                    (loop for seed below 6
                          collect (trail (moves-problem) :seed seed :budget 80))
                    :test #'equal)))))

(deftest-parametrize a-larger-budget-is-never-worse
    ((seed) :rows '((0) (1) (2) (3) (4) (5)))
  ;; maximising: the objective after more steps is at least what it was
  (dolist (problem (list (whole-problem) (moves-problem)))
    (let ((objectives (loop for budget in '(1 2 5 10 20 40 80 160)
                            collect (solution-objective
                                     (solve problem :backend (climber) :seed seed
                                                    :budget budget)))))
      (ok (every #'realp objectives))
      (ok (apply #'<= objectives)))))

(deftest the-incumbents-of-a-run-only-improve
  (dolist (seed '(0 1 2 3))
    (let ((objectives (trail (moves-problem) :seed seed :budget 200)))
      (ok (consp objectives))
      (ok (apply #'< objectives)))
    ;; the bowl is minimised
    (let ((objectives (trail (black-bowl-problem) :seed seed :budget 200)))
      (ok (apply #'> objectives)))))

(deftest a-hint-is-where-the-climber-starts
  ;; the first step looks at the hint: a feasible hint is the first
  ;; incumbent, and the answer is never worse than it
  (dolist (seed '(0 1 2))
    (multiple-value-bind (objectives run)
        (trail (whole-problem) :seed seed :budget 1 :hint '((x . 2) (y . 2)))
      (ok (equal objectives '(10)))
      (ok (equal (solution-values (run-solution run)) '((x . 2) (y . 2)))))
    (ok (>= (solution-objective (solve (whole-problem) :backend (climber) :seed seed
                                                       :budget 40
                                                       :hint '((x . 2) (y . 2))))
            10)))
  ;; an infeasible hint is a start and no incumbent
  (multiple-value-bind (objectives run)
      (trail (whole-problem) :budget 1 :hint '((x . 5) (y . 5)))
    (ok (null objectives))
    (ok (equal (multiple-value-list (run-nearest run)) '(((x . 5) (y . 5)) (c d))))))

(deftest the-climber-finds-the-optimum-of-small-problems
  (dolist (seed '(0 1 2 3 4 5 6 7))
    (ok (eql (solution-objective (solve (whole-problem) :backend (climber) :seed seed
                                                        :budget 300))
             11))
    (ok (eql (solution-objective (solve (black-bowl-problem) :backend (climber) :seed seed
                                                       :budget 300))
             2))))

(deftest an-answer-of-the-climber-is-honest
  (dolist (seed '(0 1 2))
    (let ((solution (solve (whole-problem) :backend (climber) :seed seed :budget 100
                                           :bound 11)))
      ;; the optimum, and with the bound the caller knew, no gap: still not
      ;; called proven
      (ok (eq (solution-status solution) :feasible))
      (ok (not (solution-proven-p solution)))
      (ok (eql (solution-gap solution) 0))
      (ok (eq (check-certificate (whole-problem) (solution-certificate solution)) t)))))

(deftest a-problem-without-a-point-has-no-incumbent
  (multiple-value-bind (objectives run reason) (trail (no-point-problem) :seed 2 :budget 200)
    (ok (null objectives))
    (ok (eq reason :budget))
    (let ((solution (run-solution run)))
      ;; never :INFEASIBLE: a search that found nothing has proved nothing
      (ok (eq (solution-status solution) :budget))
      (ok (null (solution-values solution))))
    ;; x between 3 and 5 breaks one of the two rows by as little as can be
    (multiple-value-bind (nearest broken) (run-nearest run)
      (ok (<= 3 (cdr (assoc 'x nearest)) 5))
      (ok (member broken '((lo) (hi) (lo hi)) :test #'equal)))))

;;; SOLVE on an anytime backend

(deftest solve-on-an-anytime-backend-is-one-advance
  (dolist (seed '(0 4))
    (let* ((backend (climber))
           (events '())
           (values (multiple-value-list
                    (solve (moves-problem) :backend backend :seed seed :budget 50
                                           :bound 100
                                           :hint '((n . 1))
                                           :moves '(:flip :step :nudge :swap)
                                           :on-improve (lambda (solution)
                                                         (push (solution-objective solution)
                                                               events)))))
           (seen '())
           (run (make-run (moves-problem) :backend (climber) :seed seed :bound 100
                                          :hint '((n . 1))
                                          :moves '(:flip :step :nudge :swap)
                                          :on-improve (lambda (solution)
                                                        (push (solution-objective solution)
                                                              seen))))
           (solution (advance run :budget 50)))
      ;; one value: the answer
      (ok (= (length values) 1))
      (ok (equal (solution-values (first values)) (solution-values solution)))
      (ok (eql (solution-bound (first values)) 100))
      (ok (equal events seen))
      (ok (equal (first (climber-made backend))
                 (list (first (first (climber-made backend))) seed '((n . 1))
                       '(:flip :step :nudge :swap)))))))

(deftest solve-with-until-on-an-anytime-backend
  (let ((solution (solve (whole-problem) :backend (climber) :seed 1
                                         :until (lambda (solution)
                                                  (>= (solution-objective solution) 10)))))
    (ok (>= (solution-objective solution) 10))
    (ok (eq (solution-status solution) :feasible)))
  ;; and with a timeout of zero: nothing
  (let ((backend (climber)))
    (ok (eq (solution-status (solve (whole-problem) :backend backend :timeout 0)) :budget))))

;;; What an anytime backend is not

(deftest-parametrize region-operations-refuse-the-climber
    ((index) :rows '((0) (1) (2)))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    (let* ((backend (climber))
           (seen nil)
           (values (handler-bind ((optimize-unsupported
                                    (lambda (condition)
                                      (setf seen
                                            (list (optimize-unsupported-backend condition)
                                                  (optimize-unsupported-missing condition)))
                                      (use-backend (reference) condition))))
                     (funcall operation (kite-problem) :backend backend))))
      ;; an answer about every point of a region needs a proof
      (ok (equal seen (list backend '(:exact))))
      (ok (null (climber-made backend)))
      ;; while a run of it on the same problem is made, and proves nothing
      (ok (not (solution-proven-p
                (solve (kite-problem) :backend backend :budget 5 :seed index))))
      (ok (= (length (climber-made backend)) 1))
      (ok (equal values expected)))))
