(in-package #:optimize-protocol/tests)

;;; 0.7.0, runs on the backends of 0.6.0: MAKE-RUN and its checks, the
;;; one-shot run (the first advance is the solve, an answer with values is
;;; one incumbent, the run is then finished), the reasons, the observers,
;;; the bound, and SOLVE, which is a run and with no new key is the SOLVE of
;;; 0.6.0. The laws of an :ANYTIME backend are in tests/anytime.lisp.
;;;
;;; The problem is the whole numbers of tests/feasible.lisp: maximise
;;; 3x + 2y over integers in [0, 5] on c: x + y <= 4, d: x <= 3: 11 at (3 1).

(defclass scripted-backend ()
  ((capabilities :initarg :capabilities :initform (list :linear :integer)
                 :reader scripted-backend-capabilities)
   (script :initarg :script :initform '((:budget)) :accessor scripted-backend-script)
   (calls :initform '() :accessor scripted-backend-calls)
   (answers :initform '() :accessor scripted-backend-answers))
  (:documentation "Solves nothing: answers with (make-solution problem
status . keys) for the next (status . keys) of its script, the last one for
ever, and records (problem budget) per call and each answer, newest first."))

(defmethod backend-capabilities ((backend scripted-backend))
  (scripted-backend-capabilities backend))

(defmethod backend-solve ((backend scripted-backend) problem &key budget)
  (push (list problem budget) (scripted-backend-calls backend))
  (let* ((script (scripted-backend-script backend))
         (entry (first script)))
    (when (rest script)
      (setf (scripted-backend-script backend) (rest script)))
    (let ((answer (apply #'make-solution problem entry)))
      (push answer (scripted-backend-answers backend))
      answer)))

(defun scripted (&rest script)
  "A scripted backend; with no script it answers :BUDGET for ever."
  (make-instance 'scripted-backend :script (or script (list (list :budget)))))

(defun optimum-entry ()
  (list :optimal :values '((x . 3) (y . 1))))

(defun point-entry (&rest keys)
  "A :FEASIBLE answer at (2 1), where 3x + 2y is 8."
  (list* :feasible :values '((x . 2) (y . 1)) keys))

(defclass asking-backend (scripted-backend)
  ()
  (:documentation "A backend that runs out of any budget it is given once:
it signals as a backend does and answers :BUDGET unless it is allowed more
steps, then the optimum."))

(defmethod backend-solve ((backend asking-backend) problem &key budget)
  (push (list problem budget) (scripted-backend-calls backend))
  (if (and budget (null (signal-budget-exceeded budget)))
      (make-solution problem :budget)
      (apply #'make-solution problem (optimum-entry))))

(defun budgets (backend)
  "The budgets BACKEND was called with, in order."
  (reverse (mapcar #'second (scripted-backend-calls backend))))

;;; MAKE-RUN

(deftest make-run-searches-nothing
  (let* ((backend (scripted (optimum-entry)))
         (problem (whole-problem))
         (run (make-run problem :backend backend)))
    (ok (typep run 'anytime-run))
    (ok (null (scripted-backend-calls backend)))
    (ok (eq (run-problem run) problem))
    (ok (eq (run-backend run) backend))
    (ok (null (run-reason run)))
    (ok (eql (run-steps run) 0))
    (ok (eql (run-improvements run) 0))
    (ok (equal (multiple-value-list (run-nearest run)) '(nil nil)))
    ;; the answer as it stands: none yet
    (let ((solution (run-solution run)))
      (ok (eq (solution-status solution) :budget))
      (ok (eq (solution-problem solution) problem))
      (ok (null (solution-values solution)))
      (ok (null (solution-bound solution))))
    (ok (null (scripted-backend-calls backend)))))

(deftest-parametrize the-seed-and-the-bound-of-a-run
    ((keys seed bound)
     :rows '((() 0 nil)
             ((:seed nil :bound nil) 0 nil)
             ((:seed 0) 0 nil)
             ((:seed 7) 7 nil)
             ((:seed 18446744073709551617) 18446744073709551617 nil)
             ((:bound 11) 0 11)
             ((:bound 10.5d0) 0 21/2)
             ((:seed 3 :bound -1/3) 3 -1/3)))
  (let ((run (apply #'make-run (whole-problem) :backend (scripted) keys)))
    (ok (eql (run-seed run) seed))
    (ok (eql (run-bound run) bound))
    ;; with no answer yet, the answer as it stands carries the bound
    (ok (eql (solution-bound (run-solution run)) bound))))

(deftest make-run-uses-the-default-backend
  (let* ((backend (scripted))
         (run (let ((*optimize-backend* backend))
                (make-run (whole-problem)))))
    (ok (eq (run-backend run) backend))))

(deftest make-run-checks-the-backend-as-solve-does
  ;; none
  (ok (signals (let ((*optimize-backend* nil))
                 (setf *heuristic-sink* (make-run (whole-problem))))
          'optimize-no-backend))
  (let* ((capable (scripted))
         (run (let ((*optimize-backend* nil))
                (handler-bind ((optimize-no-backend
                                 (lambda (condition) (use-backend capable condition))))
                  (make-run (whole-problem))))))
    (ok (eq (run-backend run) capable)))
  ;; one that lacks a capability: refused before anything runs, and the
  ;; backend USE-BACKEND gives is checked again
  (let* ((linear (make-instance 'scripted-backend :capabilities (list :linear)))
         (also-linear (make-instance 'scripted-backend :capabilities (list :linear :duals)))
         (capable (scripted))
         (seen '())
         (run (handler-bind ((optimize-unsupported
                               (lambda (condition)
                                 (push (list (optimize-unsupported-backend condition)
                                             (optimize-unsupported-missing condition))
                                       seen)
                                 (use-backend (if (rest seen) capable also-linear)
                                              condition))))
                (make-run (whole-problem) :backend linear))))
    (ok (equal (reverse seen) (list (list linear '(:integer)) (list also-linear '(:integer)))))
    (ok (eq (run-backend run) capable))
    (ok (null (scripted-backend-calls linear)))
    (ok (null (scripted-backend-calls capable)))))

(deftest-parametrize make-run-reads-its-arguments
    ((keys)
     :rows '(((:seed -1)) ((:seed 3/2)) ((:seed 1.0d0)) ((:seed :seven))
             ((:bound :eleven)) ((:bound #c(1 1)))
             ((:on-improve 7)) ((:until "until"))
             ((:moves :flip)) ((:moves 3))))
  (ok (signals (setf *heuristic-sink*
                     (apply #'make-run (whole-problem) :backend (scripted) keys))
          'type-error))
  ;; before a backend is looked for
  (ok (signals (let ((*optimize-backend* nil))
                 (setf *heuristic-sink* (apply #'make-run (whole-problem) keys)))
          'type-error)))

(deftest make-run-wants-a-problem
  (ok (signals (setf *heuristic-sink* (make-run '(x y) :backend (scripted))) 'type-error)))

(deftest-parametrize a-hint-is-read
    ((hint)
     :rows '((nil)
             (((x . 2) (y . 1)))
             ;; some of the variables, in any order, floats
             (((y . 1)))
             (((y . 1.0d0) (x . 2)))
             ;; a start, not a constraint: it need not be a point of the problem
             (((x . 40) (y . -7/2)))))
  (let* ((backend (scripted (optimum-entry)))
         (run (make-run (whole-problem) :backend backend :hint hint)))
    ;; the one-shot run has no use for it
    (ok (eql (solution-objective (advance run)) 11))
    (ok (= (length (scripted-backend-calls backend)) 1))))

(deftest a-solution-is-a-hint
  (let ((problem (whole-problem)))
    (dolist (hint (list (make-solution problem :feasible :values '((x . 2) (y . 1)))
                        (make-solution problem :optimal :values '((x . 3) (y . 1)))
                        ;; one without values hints nothing
                        (make-solution problem :budget)
                        (make-solution problem :infeasible)))
      (ok (typep (make-run problem :backend (scripted) :hint hint) 'anytime-run)))))

(deftest-parametrize what-is-not-a-hint
    ((hint form)
     ;; FORM: the form of the error where it is pinned
     :rows '((((x . 2) (q . 1)) q)
             (((q . 1)) q)
             (((x . :two)) nil)
             (((x . 2) (x . 3)) nil)
             (((x 2)) nil)
             ((x y) nil)
             (5 nil)
             (:start nil)))
  (let ((seen :none))
    (handler-case (let ((*optimize-backend* nil))
                    ;; before a backend is looked for
                    (setf *heuristic-sink* (make-run (whole-problem) :hint hint)))
      (optimize-syntax-error (condition)
        (setf seen (optimize-syntax-error-form condition))))
    (ok (not (eq seen :none)))
    (when form
      (ok (eq seen form)))))

(deftest moves-need-a-backend-that-declares-them
  (let* ((plain (scripted))
         (linear (make-instance 'scripted-backend :capabilities (list :linear)))
         (movable (make-instance 'scripted-backend
                                 :capabilities (list :linear :integer :moves)
                                 :script (list (optimum-entry))))
         (seen '()))
    (flet ((missing (backend &rest keys)
             (block refused
               (handler-bind ((optimize-unsupported
                                (lambda (condition)
                                  (return-from refused
                                    (list (optimize-unsupported-backend condition)
                                          (optimize-unsupported-missing condition)
                                          (and (find-restart 'use-backend condition) t))))))
                 (apply #'make-run (whole-problem) :backend backend keys)
                 :accepted))))
      (ok (equal (missing plain :moves '(:step)) (list plain '(:moves) t)))
      ;; after what the problem requires
      (ok (equal (missing linear :moves '(:step)) (list linear '(:integer :moves) t)))
      ;; NIL asks for nothing
      (ok (eq (missing plain :moves nil) :accepted))
      (ok (eq (missing plain) :accepted))
      (ok (eq (missing movable :moves '(:step :swap)) :accepted)))
    ;; USE-BACKEND gives one that is checked again
    (let ((run (handler-bind ((optimize-unsupported
                                (lambda (condition)
                                  (push (optimize-unsupported-missing condition) seen)
                                  (use-backend movable condition))))
                 (make-run (whole-problem) :backend plain :moves (list :step)))))
      (ok (equal seen '((:moves))))
      (ok (eq (run-backend run) movable))
      (ok (eql (solution-objective (advance run)) 11)))
    ;; the same from SOLVE
    (ok (signals (setf *heuristic-sink*
                       (solve (whole-problem) :backend plain :moves (list :step)))
            'optimize-unsupported))
    (ok (null (scripted-backend-calls plain)))))

;;; The one-shot run: the first advance is the solve

(deftest the-first-advance-of-a-one-shot-run-solves
  (let* ((run (make-run (whole-problem) :backend (reference)))
         (values (multiple-value-list (advance run)))
         (solution (first values)))
    (ok (= (length values) 2))
    (ok (eq (second values) :finished))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 3) (y . 1))))
    (ok (eql (solution-objective solution) 11))
    (ok (solution-proven-p solution))
    (ok (eq (run-solution run) solution))
    (ok (eq (run-reason run) :finished))
    ;; the step of a one-shot run is one solve; its answer is one incumbent
    (ok (eql (run-steps run) 1))
    (ok (eql (run-improvements run) 1))
    (ok (equal (multiple-value-list (run-nearest run)) '(nil nil)))))

(deftest the-answer-of-a-one-shot-run-is-the-backend-s
  (let* ((backend (scripted (optimum-entry)))
         (problem (whole-problem))
         (run (make-run problem :backend backend))
         (solution (advance run :budget 7)))
    ;; one call, with the problem and the budget; its value as it is
    (ok (equal (scripted-backend-calls backend) (list (list problem 7))))
    (ok (eq solution (first (scripted-backend-answers backend))))
    (ok (eq (run-solution run) solution))))

(deftest a-finished-run-stays-finished
  (let* ((backend (scripted (optimum-entry)))
         (improved 0)
         (run (make-run (whole-problem) :backend backend
                                        :on-improve (lambda (solution)
                                                      (declare (ignore solution))
                                                      (incf improved))))
         (solution (advance run)))
    (dolist (keys '(() (:budget 100) (:timeout 5) (:timeout 0) (:budget 0)))
      (let ((values (multiple-value-list (apply #'advance run keys))))
        (ok (eq (first values) solution))
        (ok (eq (second values) :finished))))
    (ok (equal (multiple-value-list (advance run :until (constantly t)))
               (list solution :finished)))
    (ok (eq (run-reason run) :finished))
    ;; nothing ran again
    (ok (= (length (scripted-backend-calls backend)) 1))
    (ok (eql (run-steps run) 1))
    (ok (eql (run-improvements run) 1))
    (ok (eql improved 1))))

(deftest-parametrize a-proof-without-values-finishes-the-run
    ((entry status)
     :rows '(((:infeasible) :infeasible)
             ((:infeasible :multipliers (((:upper x) . 1))) :infeasible)
             ((:unbounded) :unbounded)))
  (let* ((backend (scripted entry))
         (seen '())
         (run (make-run (whole-problem)
                        :backend backend
                        :on-improve (lambda (solution) (push solution seen))
                        :until (lambda (solution) (push solution seen) t)))
         (values (multiple-value-list (advance run))))
    (ok (eq (solution-status (first values)) status))
    (ok (eq (first values) (first (scripted-backend-answers backend))))
    (ok (eq (second values) :finished))
    (ok (solution-proven-p (first values)))
    ;; no incumbent: the observers saw nothing
    (ok (null seen))
    (ok (eql (run-improvements run) 0))
    (ok (eql (run-steps run) 1))
    (ok (eq (nth-value 1 (advance run)) :finished))
    (ok (= (length (scripted-backend-calls backend)) 1))))

(deftest the-reference-backend-proves-infeasibility-through-a-run
  (let* ((run (make-run (whole-problem :constraints '((>= x 9))) :backend (reference)))
         (values (multiple-value-list (advance run))))
    (ok (eq (solution-status (first values)) :infeasible))
    (ok (eq (second values) :finished))
    (ok (eql (run-improvements run) 0))
    (ok (equal (multiple-value-list (run-nearest run)) '(nil nil)))))

;;; The observers

(deftest on-improve-then-until-once
  (let* ((backend (scripted (optimum-entry)))
         (events '())
         (run (make-run (whole-problem)
                        :backend backend
                        :on-improve (lambda (solution) (push (list :improve solution) events))
                        :until (lambda (solution) (push (list :until solution) events) nil)))
         (values (multiple-value-list (advance run)))
         (answer (first (scripted-backend-answers backend))))
    ;; each once, ON-IMPROVE first, with the solution as the backend gave it
    (ok (equal (reverse events) (list (list :improve answer) (list :until answer))))
    (ok (eq (first values) answer))
    (ok (eq (second values) :finished))))

(deftest until-accepts-the-answer-of-a-one-shot-run
  (let* ((backend (scripted (optimum-entry)))
         (run (make-run (whole-problem) :backend backend :until (constantly t)))
         (values (multiple-value-list (advance run))))
    (ok (eq (second values) :accepted))
    (ok (eq (run-reason run) :accepted))
    (ok (eql (solution-objective (first values)) 11))
    ;; the run is finished all the same: there is nothing to go on with
    (ok (equal (multiple-value-list (advance run)) (list (first values) :finished)))
    (ok (= (length (scripted-backend-calls backend)) 1))))

(deftest-parametrize the-until-of-an-advance-replaces-the-run-s
    ((of-run of-advance reason)
     ;; :NONE: the key is not given
     :rows '((nil :none :finished)
             (t :none :accepted)
             (nil t :accepted)
             (t nil :finished)
             (t :false :finished)
             (nil :false :finished)))
  (flet ((test (which)
           (ecase which
             ((nil) nil)
             ((t) (constantly t))
             (:false (constantly nil)))))
    (let ((run (make-run (whole-problem) :backend (scripted (optimum-entry))
                                         :until (test of-run))))
      (ok (eq (nth-value 1 (if (eq of-advance :none)
                               (advance run)
                               (advance run :until (test of-advance))))
              reason)))))

(deftest stop-run-stops-a-one-shot-run
  (let* ((backend (scripted (optimum-entry)))
         (available '())
         (run (make-run (whole-problem)
                        :backend backend
                        :on-improve (lambda (solution)
                                      (declare (ignore solution))
                                      (push (and (find-restart 'stop-run) t) available)
                                      (stop-run)
                                      (push :not-reached available))
                        ;; a stopped advance is not also accepted
                        :until (lambda (solution)
                                 (declare (ignore solution))
                                 (push :until available)
                                 t)))
         (values (multiple-value-list (advance run))))
    (ok (equal available '(t)))
    (ok (eq (second values) :stopped))
    (ok (eq (run-reason run) :stopped))
    ;; after the incumbent was recorded
    (ok (eql (solution-objective (first values)) 11))
    (ok (eq (run-solution run) (first values)))
    (ok (eql (run-improvements run) 1))
    (ok (eq (nth-value 1 (advance run)) :finished))
    (ok (= (length (scripted-backend-calls backend)) 1))))

(deftest stop-run-without-the-restart
  ;; as CL:CONTINUE: NIL when no such restart is active
  (ok (null (stop-run)))
  (ok (null (find-restart 'stop-run))))

(define-condition observer-broke (error) ())

(deftest an-error-of-on-improve-passes-through
  (let* ((backend (scripted (optimum-entry)))
         (run (make-run (whole-problem)
                        :backend backend
                        :on-improve (lambda (solution)
                                      (declare (ignore solution))
                                      (error 'observer-broke)))))
    (ok (signals (setf *heuristic-sink* (advance run)) 'observer-broke))
    ;; the run stays usable: the answer was recorded before the observer
    ;; was called, and a one-shot run that has its answer is finished
    (ok (eql (solution-objective (run-solution run)) 11))
    (ok (eq (run-solution run) (first (scripted-backend-answers backend))))
    (ok (eql (run-improvements run) 1))
    (ok (eq (nth-value 1 (advance run)) :finished))
    (ok (= (length (scripted-backend-calls backend)) 1))))

;;; Budget and timeout

(deftest a-one-shot-run-out-of-budget-solves-again
  (let* ((backend (scripted '(:budget) '(:budget :bound 12) (optimum-entry)))
         (improved 0)
         (run (make-run (whole-problem) :backend backend
                                        :on-improve (lambda (solution)
                                                      (declare (ignore solution))
                                                      (incf improved))))
         (one (multiple-value-list (advance run :budget 3))))
    (ok (eq (second one) :budget))
    (ok (eq (solution-status (first one)) :budget))
    (ok (eq (first one) (first (scripted-backend-answers backend))))
    (ok (eq (run-reason run) :budget))
    (ok (eql (run-steps run) 1))
    (ok (eql (run-improvements run) 0))
    ;; again, with the budget of this advance; a :BUDGET answer is the
    ;; backend's, its bound included
    (let ((two (multiple-value-list (advance run :budget 9))))
      (ok (eq (second two) :budget))
      (ok (eql (solution-bound (first two)) 12))
      (ok (eq (first two) (first (scripted-backend-answers backend)))))
    (let ((three (multiple-value-list (advance run))))
      (ok (eq (second three) :finished))
      (ok (eql (solution-objective (first three)) 11)))
    (ok (equal (budgets backend) '(3 9 nil)))
    (ok (eql (run-steps run) 3))
    (ok (eql (run-improvements run) 1))
    (ok (eql improved 1))
    (ok (eq (nth-value 1 (advance run :budget 1)) :finished))
    (ok (equal (budgets backend) '(3 9 nil)))))

(deftest the-budget-signal-of-the-backend-reaches-the-caller
  (let* ((backend (make-instance 'asking-backend))
         (run (make-run (whole-problem) :backend backend))
         (seen '()))
    ;; unhandled: the advance returns
    (ok (eq (nth-value 1 (advance run :budget 2)) :budget))
    ;; STORE-VALUE goes on
    (let ((values (multiple-value-list
                   (handler-bind ((optimize-budget-exceeded
                                    (lambda (condition)
                                      (push (optimize-budget-exceeded-budget condition) seen)
                                      (store-value 5 condition))))
                     (advance run :budget 4)))))
      (ok (equal seen '(4)))
      (ok (eq (second values) :finished))
      (ok (eql (solution-objective (first values)) 11)))
    (ok (equal (budgets backend) '(2 4)))))

(deftest a-timeout-of-zero-takes-no-step
  (let* ((backend (scripted (optimum-entry)))
         (run (make-run (whole-problem) :backend backend :bound 12))
         (values (multiple-value-list (advance run :timeout 0))))
    (ok (eq (second values) :timeout))
    (ok (eq (run-reason run) :timeout))
    (ok (eq (solution-status (first values)) :budget))
    (ok (eql (solution-bound (first values)) 12))
    (ok (null (scripted-backend-calls backend)))
    (ok (eql (run-steps run) 0))
    ;; a float zero is zero
    (ok (eq (nth-value 1 (advance run :timeout 0.0d0)) :timeout))
    (ok (null (scripted-backend-calls backend)))
    ;; the run goes on when it is given time; the solve of a one-shot run
    ;; is not interrupted
    (ok (eq (nth-value 1 (advance run :timeout 1/1000)) :finished))
    (ok (= (length (scripted-backend-calls backend)) 1))))

(deftest-parametrize advance-reads-its-arguments
    ((keys)
     :rows '(((:budget -1)) ((:budget 3/2)) ((:budget :all))
             ((:timeout -1)) ((:timeout :soon)) ((:timeout #c(0 1)))
             ((:until 7)) ((:until "until"))))
  (let* ((backend (scripted (optimum-entry)))
         (run (make-run (whole-problem) :backend backend)))
    (ok (signals (setf *heuristic-sink* (apply #'advance run keys)) 'type-error))
    (ok (null (scripted-backend-calls backend)))))

(deftest advance-wants-a-run
  (ok (signals (setf *heuristic-sink* (advance (whole-problem))) 'type-error))
  (ok (signals (setf *heuristic-sink* (run-solution :run)) 'type-error))
  (ok (signals (setf *heuristic-sink* (run-reason nil)) 'type-error)))

;;; An answer that is not proven

(deftest a-feasible-answer-of-a-one-shot-backend-is-its-incumbent
  (let* ((backend (scripted (point-entry :bound 12) (optimum-entry)))
         (seen '())
         (run (make-run (whole-problem) :backend backend
                                        :on-improve (lambda (solution) (push solution seen))))
         (values (multiple-value-list (advance run :budget 5)))
         (answer (first (scripted-backend-answers backend))))
    (ok (eq (first values) answer))
    (ok (eq (solution-status answer) :feasible))
    (ok (not (solution-proven-p answer)))
    (ok (equal seen (list answer)))
    ;; the run is finished whatever the status, except after :BUDGET
    (ok (eq (second values) :finished))
    (ok (eq (nth-value 1 (advance run :budget 50)) :finished))
    (ok (= (length (scripted-backend-calls backend)) 1))))

;;; The bound of a run

(deftest-parametrize the-bound-of-a-run-on-a-one-shot-answer
    ((entry given bound same)
     ;; maximising: an upper bound, the smaller the tighter. SAME: the
     ;; answer is the backend's own object
     :rows '(;; an answer without a bound gets the run's
             ((:feasible :values ((x . 2) (y . 1))) 11 11 nil)
             ((:feasible :values ((x . 2) (y . 1))) 23/2 23/2 nil)
             ((:feasible :values ((x . 2) (y . 1))) 11.5d0 23/2 nil)
             ;; the tighter of the two
             ((:feasible :values ((x . 2) (y . 1)) :bound 12) 11 11 nil)
             ((:feasible :values ((x . 2) (y . 1)) :bound 11) 12 11 t)
             ((:feasible :values ((x . 2) (y . 1)) :bound 11) 11 11 t)
             ;; no bound given: the answer as it is
             ((:feasible :values ((x . 2) (y . 1))) nil nil t)
             ((:feasible :values ((x . 2) (y . 1)) :bound 12) nil 12 t)
             ;; a proven optimum has its objective for a bound
             ((:optimal :values ((x . 3) (y . 1))) 12 11 t)
             ((:optimal :values ((x . 3) (y . 1))) 10 11 t)
             ;; an answer without values
             ((:budget) 11 11 nil)
             ((:budget :bound 12) 11 11 nil)
             ((:budget :bound 10) 11 10 t)
             ((:infeasible) 11 nil t)))
  (let* ((backend (scripted entry))
         (seen '())
         (run (make-run (whole-problem) :backend backend :bound given
                                        :on-improve (lambda (solution) (push solution seen))))
         (solution (advance run))
         (answer (first (scripted-backend-answers backend))))
    (ok (eql (solution-bound solution) bound))
    (ok (eq (eq solution answer) same))
    (ok (eq (solution-status solution) (first entry)))
    (ok (equal (solution-values solution) (solution-values answer)))
    (ok (eq (run-solution run) solution))
    ;; what ON-IMPROVE sees is the answer of the run
    (when (solution-values solution)
      (ok (equal seen (list solution))))))

(deftest the-tighter-bound-of-a-minimisation-is-the-larger
  (flet ((bound-after (own given)
           (let* ((problem (whole-problem :objective '(:minimize (+ x y))))
                  (backend (scripted (list :feasible :values '((x . 2) (y . 1)) :bound own))))
             (solution-bound (advance (make-run problem :backend backend :bound given))))))
    (ok (eql (bound-after nil 1) 1))
    (ok (eql (bound-after 1 2) 2))
    (ok (eql (bound-after 2 1) 2))
    (ok (eql (bound-after 2 nil) 2))))

;;; Stages

(deftest a-one-shot-run-solves-by-stages
  ;; a soft row on a backend without :STRENGTHS: the run's one step is the
  ;; staged solve of SOLVE
  (let* ((problem (whole-problem :constraints '((:constraint wish (= y 3) :strength :weak))))
         (run (make-run problem :backend (reference)))
         (values (multiple-value-list (advance run)))
         (plain (solve problem :backend (reference))))
    (ok (eq (second values) :finished))
    (ok (eq (solution-status (first values)) (solution-status plain)))
    (ok (equal (solution-values (first values)) (solution-values plain)))
    (ok (equal (solution-values plain) '((x . 1) (y . 3))))
    (ok (eql (run-steps run) 1))))

;;; SOLVE is a run

(deftest solve-with-no-new-key-is-the-solve-of-0-6-0
  (let* ((backend (scripted (optimum-entry)))
         (problem (whole-problem))
         (solution (solve problem :backend backend :budget 7)))
    ;; exactly one call, with the problem and the budget; its value as it is
    (ok (equal (scripted-backend-calls backend) (list (list problem 7))))
    (ok (eq solution (first (scripted-backend-answers backend)))))
  ;; and so it is with every new key given as NIL
  (let* ((backend (scripted (optimum-entry)))
         (problem (whole-problem))
         (solution (solve problem :backend backend :budget 7 :timeout nil :seed nil
                                  :hint nil :bound nil :moves nil :on-improve nil
                                  :until nil)))
    (ok (equal (scripted-backend-calls backend) (list (list problem 7))))
    (ok (eq solution (first (scripted-backend-answers backend))))))

(deftest-parametrize solve-calls-the-backend-once-whatever-the-answer
    ((entry)
     :rows '(((:optimal :values ((x . 3) (y . 1))))
             ((:feasible :values ((x . 2) (y . 1)) :bound 12))
             ((:infeasible))
             ((:unbounded))
             ((:budget))
             ((:budget :bound 12))))
  (let* ((backend (scripted entry))
         (seen 0)
         (solution (solve (whole-problem) :backend backend :seed 5
                                          :on-improve (lambda (solution)
                                                        (declare (ignore solution))
                                                        (incf seen)))))
    (ok (= (length (scripted-backend-calls backend)) 1))
    (ok (eq solution (first (scripted-backend-answers backend))))
    (ok (eql seen (if (solution-values solution) 1 0)))))

(deftest solve-takes-the-keys-of-a-run
  (let ((problem (whole-problem)))
    ;; the observers
    (let* ((backend (scripted (optimum-entry)))
           (events '())
           (solution (solve problem :backend backend
                                    :on-improve (lambda (solution)
                                                  (push (solution-objective solution) events))
                                    :until (lambda (solution)
                                             (push (solution-status solution) events)
                                             t))))
      (ok (equal (reverse events) '(11 :optimal)))
      (ok (eq solution (first (scripted-backend-answers backend)))))
    ;; the bound
    (let ((solution (solve problem :backend (scripted (point-entry)) :bound 11)))
      (ok (eq (solution-status solution) :feasible))
      (ok (eql (solution-bound solution) 11))
      (ok (eql (solution-gap solution) 3)))
    ;; a timeout of zero: no step, no answer
    (let* ((backend (scripted (optimum-entry)))
           (solution (solve problem :backend backend :timeout 0)))
      (ok (eq (solution-status solution) :budget))
      (ok (eq (solution-problem solution) problem))
      (ok (null (scripted-backend-calls backend))))
    ;; a seed and a hint are never refused
    (let ((solution (solve problem :backend (reference) :seed 99
                                   :hint '((x . 1) (y . 1)))))
      (ok (eq (solution-status solution) :optimal))
      (ok (eql (solution-objective solution) 11)))))

(deftest-parametrize solve-reads-the-keys-of-a-run
    ((keys condition)
     :rows '(((:timeout -1) type-error)
             ((:timeout :soon) type-error)
             ((:seed -1) type-error)
             ((:bound :eleven) type-error)
             ((:on-improve 7) type-error)
             ((:until 7) type-error)
             ((:hint ((q . 1))) optimize-syntax-error)))
  (let ((backend (scripted (optimum-entry))))
    (ok (signals (setf *heuristic-sink*
                       (apply #'solve (whole-problem) :backend backend keys))
            condition))
    (ok (null (scripted-backend-calls backend)))))
