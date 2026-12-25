(in-package #:optimize-protocol/tests)

;;; 0.7.0, after the independent review: the edges of a run. The clock may
;;; give any real; BACKEND-RUN gives a run of the backend's own that no
;;; other MAKE-RUN has taken; a point with a float in it is inexact; the
;;; restart STOP-RUN belongs to the innermost advance, around ON-IMPROVE and
;;; around UNTIL; REPORT-INCUMBENT and REPORT-NEAREST are for the advance in
;;; progress of their run; a backend may give the objective it already has;
;;; the reason of an advance that was left by an error is NIL.

;;; The clock

(deftest a-clock-may-give-floats
  ;; 0.5, 1.5, ...: with a timeout of 3 the run takes two steps, as with a
  ;; clock of integers
  (let* ((time 0.5d0)
         (*run-clock* (lambda () (prog1 time (incf time 1.0d0))))
         (run (make-run (whole-problem) :backend (climber))))
    (ok (eq (nth-value 1 (advance run :timeout 3)) :timeout))
    (ok (eql (run-steps run) 2))
    ;; single floats too, and a float timeout
    (let* ((time 0.25f0)
           (*run-clock* (lambda () (prog1 time (incf time 1.0f0)))))
      (ok (eq (nth-value 1 (advance run :timeout 3.0d0)) :timeout))
      (ok (eql (run-steps run) 4)))))

(deftest a-clock-that-gives-no-real-is-a-type-error
  (let ((run (make-run (whole-problem) :backend (climber))))
    (let* ((*run-clock* (constantly :noon))
           (condition (signalled (lambda () (advance run :timeout 3)))))
      (ok (typep condition 'type-error))
      (ok (eq (type-error-datum condition) :noon))
      (ok (eql (run-steps run) 0)))
    ;; at a later reading as well
    (let* ((readings (list 0 #c(1 1)))
           (*run-clock* (lambda () (pop readings)))
           (condition (signalled (lambda () (advance run :timeout 3)))))
      (ok (typep condition 'type-error))
      (ok (eql (type-error-datum condition) #c(1 1))))))

;;; What BACKEND-RUN may give

(defclass lending-backend ()
  ((run :initarg :run :reader lent-run))
  (:documentation "Declares :ANYTIME and gives the run it was made with."))

(defmethod backend-capabilities ((backend lending-backend))
  (list :linear :integer :anytime))

(defmethod backend-run ((backend lending-backend) problem &key seed hint moves)
  (declare (ignore problem seed hint moves))
  (lent-run backend))

(deftest a-bare-anytime-run-is-not-a-backend-s-run
  ;; the class itself has no search: nothing could advance it
  (let ((condition (signalled
                    (lambda ()
                      (make-run (whole-problem)
                                :backend (make-instance 'lending-backend
                                                        :run (make-instance 'anytime-run)))))))
    (ok (typep condition 'type-error))
    (ok (typep (type-error-datum condition) 'anytime-run))))

(deftest a-run-make-run-has-taken-is-refused
  (let* ((shared (make-instance 'puppet-run :script (list (reporting 1 1) (pausing))))
         (backend (make-instance 'lending-backend :run shared))
         (first (make-run (whole-problem) :backend backend :bound 20)))
    (advance first :budget 5)
    (let ((condition (signalled (lambda () (make-run (whole-problem) :backend backend)))))
      (ok (typep condition 'optimize-error))
      (ok (not (typep condition 'type-error))))
    ;; the run in use is as it was
    (ok (eql (run-bound first) 20))
    (ok (eql (run-improvements first) 1))
    (ok (eql (solution-objective (run-solution first)) 5))
    (ok (eq (run-reason first) :budget))))

;;; Floats in a point

(deftest-parametrize a-point-with-a-float-is-inexact
    ((point keys)
     :rows '((((x . 1.0d0) (y . 2.0d0)) ())
             (((x . 1) (y . 2.0f0)) ())
             (((x . 1.0d0) (y . 2)) (:exact-p t))
             (((x . 1.0d0) (y . 2.0d0)) (:exact-p t :accuracy 1/1000))))
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run)
                                          (apply #'report-incumbent run point keys)
                                          nil)))))
    (advance run :budget 5)
    (let ((solution (run-solution run)))
      (ok (eq (solution-status solution) :feasible))
      (ok (not (solution-exact-p solution)))
      (ok (equal (solution-values solution) point))
      (ok (eql (solution-accuracy solution) (getf keys :accuracy))))))

(deftest a-point-of-rationals-is-exact
  (let ((run (make-run (whole-problem) :backend (puppet (reporting-point 1 2)))))
    (advance run :budget 5)
    (ok (solution-exact-p (run-solution run)))))

(deftest a-point-with-a-float-refutes-no-bound
  ;; 7.0 at (1 2) against a bound of 6: the point is inexact, so not compared
  (let ((run (make-run (whole-problem)
                       :backend (puppet (lambda (run)
                                          (report-incumbent run '((x . 1.0d0) (y . 2.0d0)))
                                          nil))
                       :bound 6)))
    (ok (null (signalled (lambda () (advance run :budget 5)))))
    (ok (eql (run-bound run) 6))))

;;; STOP-RUN

(deftest stop-run-from-until-stops-the-advance
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 1 1) (reporting 2 1) (reporting 3 1)))))
    (multiple-value-bind (solution reason)
        (advance run :budget 5
                     :until (lambda (solution)
                              (when (= (solution-objective solution) 8)
                                (stop-run))
                              nil))
      (ok (eq reason :stopped))
      (ok (eql (run-steps run) 2))
      (ok (eql (solution-objective solution) 8)))
    ;; and the run goes on
    (ok (eq (nth-value 1 (advance run :budget 5)) :finished))
    (ok (eql (solution-objective (run-solution run)) 11))))

(deftest stop-run-from-the-until-asked-before-the-search
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 1 1) (pausing) (reporting 2 1)))))
    (advance run :budget 5)
    ;; there is an incumbent: UNTIL is asked about it before any step
    (ok (eq (nth-value 1 (advance run :budget 5
                                      :until (lambda (solution)
                                               (declare (ignore solution))
                                               (stop-run)
                                               nil)))
            :stopped))
    (ok (eql (run-steps run) 2))))

(deftest stop-run-stops-the-innermost-advance
  ;; an observer advances the run it watches; the UNTIL of that advance
  ;; calls STOP-RUN, which is its own advance's and not the outer one's
  (let* ((run nil)
         (inner '())
         (seen '()))
    (setf run (make-run (whole-problem)
                        :backend (puppet (reporting 1 1) (reporting 2 1) (reporting 2 2)
                                         (reporting 3 1))
                        :on-improve
                        (lambda (solution)
                          (push (solution-objective solution) seen)
                          (when (= (solution-objective solution) 8)
                            (push (nth-value 1 (advance run
                                                        :budget 5
                                                        :until (lambda (solution)
                                                                 (declare (ignore solution))
                                                                 (stop-run)
                                                                 nil)))
                                  inner)))))
    (ok (eq (nth-value 1 (advance run :budget 5)) :finished))
    (ok (equal inner '(:stopped)))
    (ok (equal (reverse seen) '(5 8 10 11)))
    (ok (eql (run-steps run) 4))))

(deftest stop-run-of-one-run-does-not-stop-another
  (let* ((other (make-run (whole-problem) :backend (puppet (reporting 1 1) (reporting 2 1))))
         (inner '())
         (run (make-run (whole-problem)
                        :backend (puppet (reporting 1 1) (reporting 2 1) (reporting 3 1))
                        :on-improve
                        (lambda (solution)
                          (when (= (solution-objective solution) 5)
                            (push (nth-value 1 (advance other
                                                        :budget 5
                                                        :until (lambda (solution)
                                                                 (declare (ignore solution))
                                                                 (stop-run)
                                                                 nil)))
                                  inner))))))
    (ok (eq (nth-value 1 (advance run :budget 5)) :finished))
    (ok (equal inner '(:stopped)))
    (ok (eql (run-steps other) 1))
    (ok (eql (run-steps run) 3))))

;;; Reports are for the advance in progress

(deftest an-incumbent-is-reported-inside-an-advance-of-its-run
  (flet ((refused-p (thunk)
           (let ((condition (signalled thunk)))
             (and (typep condition 'optimize-error)
                  (not (typep condition 'type-error))))))
    ;; a one-shot run has no search to report from
    (let ((run (make-run (whole-problem) :backend (reference))))
      (ok (refused-p (lambda () (report-incumbent run (at 1 1)))))
      (ok (refused-p (lambda () (report-nearest run (at 4 2)))))
      (ok (eql (run-improvements run) 0))
      (ok (eq (solution-status (run-solution run)) :budget))
      (advance run)
      (ok (refused-p (lambda () (report-incumbent run (at 1 1)))))
      (ok (eql (run-improvements run) 1)))
    ;; a backend's own run: before its first advance, between two, and
    ;; once it has finished
    (let ((run (make-run (whole-problem)
                         :backend (puppet (reporting 1 1) (pausing) (reporting 2 1)))))
      (ok (refused-p (lambda () (report-incumbent run (at 2 2)))))
      (ok (refused-p (lambda () (report-nearest run (at 4 2)))))
      (ok (eql (run-improvements run) 0))
      (ok (null (run-nearest run)))
      (advance run :budget 5)
      (ok (refused-p (lambda () (report-incumbent run (at 2 2)))))
      (ok (eql (solution-objective (run-solution run)) 5))
      (ok (eq (nth-value 1 (advance run :budget 5)) :finished))
      (ok (refused-p (lambda () (report-incumbent run (at 3 1)))))
      (ok (eql (solution-objective (run-solution run)) 8))
      (ok (eql (run-improvements run) 2)))))

(deftest a-report-is-for-the-run-that-is-advanced
  ;; from the advance of another run
  (let* ((other (make-run (whole-problem) :backend (puppet (reporting 1 1))))
         (run (make-run (whole-problem)
                        :backend (puppet (lambda (run)
                                           (declare (ignore run))
                                           (report-incumbent other (at 1 1)))))))
    (let ((condition (signalled (lambda () (advance run :budget 5)))))
      (ok (typep condition 'optimize-error))
      (ok (not (typep condition 'type-error))))
    (ok (eql (run-improvements other) 0))
    (ok (eql (run-improvements run) 0))))

(deftest the-arguments-of-a-report-are-read-first
  ;; as before the review: a type error, also outside an advance
  (let ((run (make-run (whole-problem) :backend (puppet))))
    (ok (typep (signalled (lambda () (report-incumbent run (at 2 1) :bound :twelve)))
               'type-error))
    (ok (typep (signalled (lambda () (report-incumbent run (at 2 1) :objective :eight)))
               'type-error))))

;;; The objective a backend already has

(deftest the-objective-a-backend-gives-is-not-evaluated-again
  (let* ((calls 0)
         (problem (black-bowl-problem :function (lambda (x y) (incf calls) (bowl x y))))
         ;; BOWL is 3 at (2 1) and 2 at (3 1)
         (run (make-run problem
                        :backend (puppet (lambda (run)
                                           (report-incumbent run (at 2 1) :objective 3)
                                           nil)
                                         (lambda (run)
                                           (report-incumbent run (at 3 1) :objective 2.0d0)
                                           nil)))))
    (advance run :budget 5)
    (ok (eql calls 0))
    (ok (eql (solution-objective (run-solution run)) 2))
    (ok (eql (run-improvements run) 2))
    (ok (solution-exact-p (run-solution run)))))

(deftest without-an-objective-given-the-protocol-evaluates-once
  (let* ((calls 0)
         (problem (black-bowl-problem :function (lambda (x y) (incf calls) (bowl x y))))
         (run (make-run problem :backend (puppet (reporting-point 2 1)))))
    (advance run :budget 5)
    (ok (eql calls 1))
    (ok (eql (solution-objective (run-solution run)) 3))))

(deftest the-objective-given-is-the-backend-s-word
  ;; it ranks the points, as the protocol's own value would: 3x + 2y is 5
  ;; at (1 1) and 8 at (2 1), and the backend says 100 and 50
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting-point 1 1 :objective 100)
                                        (reporting-point 2 1 :objective 50)))))
    (advance run :budget 5)
    (ok (eql (solution-objective (run-solution run)) 100))
    (ok (equal (solution-values (run-solution run)) (at 1 1)))
    (ok (eql (run-improvements run) 1)))
  ;; a problem without an objective has none to give
  (let ((run (make-run (whole-problem :objective nil)
                       :backend (puppet (reporting-point 1 1 :objective 100)))))
    (advance run :budget 5)
    (ok (null (solution-objective (run-solution run))))))

;;; The reason of an advance that was left

(deftest the-reason-of-an-advance-left-by-an-error-is-nil
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 1 1) (pausing) (reporting 2 1) (pausing)
                                        (reporting 3 1))
                       :on-improve (lambda (solution)
                                     (when (= (solution-objective solution) 8)
                                       (error 'observer-broke))))))
    (advance run :budget 5)
    (ok (eq (run-reason run) :budget))
    (ok (typep (signalled (lambda () (advance run :budget 5))) 'observer-broke))
    (ok (null (run-reason run)))
    ;; the next advance has a reason again
    (advance run :budget 5)
    (ok (eq (run-reason run) :budget))))

(deftest the-reason-of-an-advance-left-by-a-throw-is-nil
  (let ((run (make-run (whole-problem)
                       :backend (puppet (reporting 1 1) (pausing) (reporting 2 1))
                       :on-improve (lambda (solution)
                                     (when (= (solution-objective solution) 8)
                                       (throw 'out :thrown))))))
    (advance run :budget 5)
    (ok (eq (run-reason run) :budget))
    (ok (eq (catch 'out (advance run :budget 5)) :thrown))
    (ok (null (run-reason run)))
    (ok (eql (solution-objective (run-solution run)) 8))))
