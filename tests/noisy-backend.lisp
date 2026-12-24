(in-package #:optimize-protocol/tests)

;;; A stand-in for a float backend, for the accepted suite: the reference
;;; backend's answer with every value moved by NOISE, relative to
;;; max(1, |value|), up for one variable and down for the next. It declares
;;; no :EXACT and states ACCURACY. With the noise inside the accuracy it is
;;; an honest inexact backend; with the noise beyond it, a wrong one.

(defclass noisy-backend ()
  ((noise :initarg :noise :reader noisy-backend-noise)
   (accuracy :initarg :accuracy :reader noisy-backend-accuracy)
   (inner :initform (make-instance 'reference-backend) :reader noisy-backend-inner)))

(defmethod backend-capabilities ((backend noisy-backend))
  '(:linear :quadratic))

(defmethod backend-solve ((backend noisy-backend) problem &key budget)
  (let ((exact (backend-solve (noisy-backend-inner backend) problem :budget budget))
        (noise (noisy-backend-noise backend))
        (accuracy (noisy-backend-accuracy backend)))
    (if (eq (solution-status exact) :optimal)
        (make-solution problem :optimal
                               :values (loop for (name . value) in (solution-values exact)
                                             for sign = 1 then (- sign)
                                             collect (cons name
                                                           (+ value
                                                              (* sign noise
                                                                 (max 1 (abs value))))))
                               :exact-p nil :accuracy accuracy)
        (make-solution problem (solution-status exact)
                       :exact-p nil :accuracy accuracy))))

(defun honest-backend ()
  "Noise 1/10000000 under a stated accuracy of 1/1000000."
  (make-instance 'noisy-backend :noise 1/10000000 :accuracy 1/1000000))

(defun wrong-backend ()
  "Noise 1/100 under a stated accuracy of 1/1000000: its answers are not
within what it states."
  (make-instance 'noisy-backend :noise 1/100 :accuracy 1/1000000))

(defun coarse-backend ()
  "Noise 1/100 under a stated accuracy of 1/10: honest, and coarser than
the accepted suite's limit of 1/1000."
  (make-instance 'noisy-backend :noise 1/100 :accuracy 1/10))

(deftest the-noisy-backend-answers-inexactly
  (let* ((problem (plan-problem))
         (solution (solve problem :backend (honest-backend))))
    (ok (eq (solution-status solution) :optimal))
    (ok (not (solution-exact-p solution)))
    (ok (eql 1/1000000 (solution-accuracy solution)))
    (ok (equal (solution-values solution)
               '((x . 30000003/10000000) (y . 9999999/10000000))))
    ;; not exactly feasible: x is above its upper bound 3
    (ok (not (problem-satisfied-p problem (solution-values solution))))
    ;; and accepted: within its stated accuracy nothing is contradicted
    (ok (eq t (judgement-accepted-p (judge solution))))
    (ok (eq t (judgement-accepted-p
               (judge solution :facts '((:at-least :objective 0 11)
                                        (:at-most :objective 0 11)))))))
  (let ((solution (solve (plan-problem) :backend (wrong-backend))))
    (ok (null (judgement-accepted-p (judge solution)))))
  (let ((solution (solve (plan-problem) :backend (coarse-backend))))
    (ok (eq t (judgement-accepted-p (judge solution))))
    (ok (null (judgement-accepted-p (judge solution :facts '((:accuracy-limit 1/1000))))))))

(deftest the-default-suite-follows-the-capabilities
  ;; RUN-CONFORMANCE takes :SUITE, one of :EXACT, :ACCEPTED and :BOTH
  (ok (signals (setf *acceptance-sink*
                     (run-conformance (honest-backend) :suite :neither))
               'type-error))
  (ok (not (member :exact (backend-capabilities (honest-backend)))))
  (ok (member :exact (backend-capabilities (make-instance 'reference-backend)))))
