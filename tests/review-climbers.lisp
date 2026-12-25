(in-package #:optimize-protocol/tests)

;;; 0.7.0, after the independent review: three more wrong stand-ins. Each
;;; passed the heuristic suite as it was sealed and must fail the laws added
;;; to it (tests/conformance/heuristic-laws.lisp), for its own reason:
;;;
;;; TARDY     its state is not complete when it reports: told to stop at an
;;;           incumbent, it has not moved to the point it reported.
;;; CRIBBING  keeps the best point of each problem in the backend object and
;;;           starts every later run of an equal problem there.
;;; PICKY     uses a hint only when it is a whole point of the problem.
;;;
;;; They are the honest CLIMBER of tests/climber.lisp with one method each,
;;; written with the public interface only. RUN-WITH-REFERENCE-BACKEND runs
;;; the suite on them.
;;;
;;; And the suite's own demand: it needs :LINEAR and :INTEGER, and says so
;;; once, before any test.

;;; TARDY

(defclass tardy-run (climber-run)
  ;; (current score idle) as the step in progress found them
  ((before :initform nil :accessor tardy-before)))

(defmethod climb-finished-p :before ((run tardy-run))
  ;; asked once before each step: where the search stands
  (setf (tardy-before run)
        (list (climb-current run) (climb-score run) (climb-idle run))))

(defmethod climb-consider :around ((run tardy-run) point score)
  (declare (ignore point score))
  ;; the move belongs after the report; when the report says stop, it is
  ;; never made
  (let ((stop (call-next-method)))
    (when stop
      (destructuring-bind (current score idle) (tardy-before run)
        (setf (climb-current run) current
              (climb-score run) score
              (climb-idle run) idle)))
    stop))

(defun tardy-climber ()
  "Reports before its state is complete."
  (make-instance 'climber :run-class 'tardy-run))

;;; CRIBBING

(defclass cribbing-climber (climber)
  ;; the best point reported so far, by the form of the problem
  ((crib :initform (make-hash-table :test 'equal) :reader climber-crib)))

(defclass cribbing-run (climber-run) ())

(defmethod backend-run ((backend cribbing-climber) problem &key seed hint moves)
  (call-next-method backend problem
                    :seed seed
                    :hint (or (gethash (problem-form problem) (climber-crib backend))
                              hint)
                    :moves moves))

(defmethod climb-consider :around ((run cribbing-run) point score)
  (destructuring-bind (violation . cost) score
    (when (and (zerop violation)
               (or (null (climb-best run)) (< cost (climb-best run))))
      (setf (gethash (problem-form (climb-problem run))
                     (climber-crib (climb-backend run)))
            point)))
  (call-next-method))

(defun cribbing-climber ()
  "Keeps what its runs found in the backend object."
  (make-instance 'cribbing-climber :run-class 'cribbing-run))

;;; PICKY

(defclass picky-climber (climber) ())

(defmethod backend-run ((backend picky-climber) problem &key seed hint moves)
  (call-next-method backend problem
                    :seed seed
                    :hint (and (= (length hint) (length (problem-variables problem)))
                               (problem-satisfied-p problem hint)
                               (problem-integral-p problem hint)
                               hint)
                    :moves moves))

(defun picky-climber ()
  "Uses a hint only when it is a whole point of the problem."
  (make-instance 'picky-climber))

;;; What the suite needs

(defclass real-climber (climber) ()
  (:documentation "The climber, without :INTEGER."))

(defmethod backend-capabilities ((backend real-climber))
  (list :linear :anytime :moves :heuristic))

(defclass counting-climber (climber) ()
  (:documentation "The climber, without :LINEAR: no backend at all."))

(defmethod backend-capabilities ((backend counting-climber))
  (list :anytime :heuristic))

(deftest-parametrize the-heuristic-suite-says-what-it-needs
    ((class missing)
     :rows '((real-climber (:integer))
             (counting-climber (:linear :integer))))
  (let* ((backend (make-instance class))
         ;; a suite that ran would print its failures: keep them out of the
         ;; report of this test
         (condition (let ((*standard-output* (make-broadcast-stream))
                          (*error-output* (make-broadcast-stream)))
                      (signalled (lambda () (run-conformance backend :suite :heuristic))))))
    (ok (typep condition 'optimize-unsupported))
    (when (typep condition 'optimize-unsupported)
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) missing)))
    ;; no run was asked of it
    (ok (null (climber-made backend)))))

(deftest the-default-suite-of-a-heuristic-backend-says-what-it-needs
  (ok (typep (let ((*standard-output* (make-broadcast-stream))
                   (*error-output* (make-broadcast-stream)))
               (signalled (lambda () (run-conformance (make-instance 'real-climber)))))
             'optimize-unsupported)))
