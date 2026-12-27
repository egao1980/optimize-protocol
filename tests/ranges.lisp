(in-package #:optimize-protocol/tests)

;;; SOLVE-RANGE at the protocol: which backend is asked, and what comes back.

(defclass ranging-backend ()
  ((asked :initform '() :accessor asked)
   (capabilities :initarg :capabilities :reader backend-capabilities
                 :initform '(:linear :exact :strengths :lex :ranges)))
  (:documentation "Answers X = 1 and keeps what it was asked."))

(defmethod backend-solve ((backend ranging-backend) problem &key budget)
  (push (list :solve budget) (asked backend))
  ;; a stage has variables of its own, how far a soft row is missed
  (make-solution problem :optimal
                 :values (loop for variable in (problem-variables problem)
                               for name = (variable-name variable)
                               collect (cons name (if (eq name 'x) 1 0)))))

(defmethod backend-solve-range ((backend ranging-backend) problem id &key budget)
  (push (list :range id budget) (asked backend))
  (values (make-solution problem :optimal :values '((x . 1)))
          '(:low -1 :high nil :slopes ((x . 1)))))

(defun one-variable-problem (&rest options)
  (make-problem :variables '((x :lower 0))
                :constraints `((:constraint is (= x 1) ,@options))))

(deftest solve-range-asks-the-backend
  (let ((backend (make-instance 'ranging-backend)))
    (multiple-value-bind (solution range)
        (solve-range (one-variable-problem) 'is :backend backend :budget 7)
      (ok (equal '((x . 1)) (solution-values solution)))
      (ok (equal '(:low -1 :high nil :slopes ((x . 1))) range)))
    (ok (equal '((:range is 7)) (asked backend)))
    (testing "a bound is a row too, and a soft row"
      (ok (nth-value 1 (solve-range (one-variable-problem) '(:lower x) :backend backend)))
      (ok (nth-value 1 (solve-range (one-variable-problem :strength :weak) 'is
                                    :backend backend))))))

(deftest solve-range-by-stages-knows-no-range
  (let ((backend (make-instance 'ranging-backend :capabilities '(:linear :exact :ranges))))
    (multiple-value-bind (solution range)
        (solve-range (one-variable-problem :strength :weak) 'is :backend backend)
      (ok (eq :optimal (solution-status solution)))
      (ok (null range)))
    (ok (every (lambda (call) (eq :solve (first call))) (asked backend)))))

(deftest solve-range-checks-its-arguments
  (let ((backend (make-instance 'ranging-backend)))
    (ok (signals (solve-range (one-variable-problem) 'other :backend backend)
                 'optimize-syntax-error))
    (ok (signals (solve-range (one-variable-problem) 'is :backend backend :budget -1)
                 'type-error))
    (ok (null (asked backend))))
  (let ((backend (make-instance 'ranging-backend :capabilities '())))
    (ok (signals (solve-range (one-variable-problem) 'is :backend backend)
                 'optimize-unsupported))))
