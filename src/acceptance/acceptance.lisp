(in-package #:optimize-protocol/acceptance)

;;; Stubs of the 0.4.0 contract (optimize.md, "Acceptance contract"): the
;;; names exist so that the tests load, and nothing is built. The slice
;;; replaces this file.

(defconstant +default-accuracy+ 1/1000000
  "The accuracy the facts of an inexact answer are read with when neither
the caller nor the solution states one.")

(defun not-built (name)
  (error "optimize-protocol/acceptance: ~S is not built yet." name))

(defclass criteria () ())

(defclass judgement () ())

(defvar *default-criteria* nil)

(define-condition optimize-not-accepted (optimize-error)
  ((judgement :initarg :judgement :reader optimize-not-accepted-judgement)))

(defun answer-facts (solution &key accuracy)
  (declare (ignore solution accuracy))
  (not-built 'answer-facts))

(defun make-criteria (&key rules facts goal)
  (declare (ignore rules facts goal))
  (not-built 'make-criteria))

(defun criteria-rules (criteria)
  (declare (ignore criteria))
  (not-built 'criteria-rules))

(defun criteria-facts (criteria)
  (declare (ignore criteria))
  (not-built 'criteria-facts))

(defun criteria-goal (criteria)
  (declare (ignore criteria))
  (not-built 'criteria-goal))

(defun extend-criteria (criteria &key rules facts goal)
  (declare (ignore criteria rules facts goal))
  (not-built 'extend-criteria))

(defun judge (solution &key criteria accuracy facts)
  (declare (ignore solution criteria accuracy facts))
  (not-built 'judge))

(defun judgement-accepted-p (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-accepted-p))

(defun judgement-solution (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-solution))

(defun judgement-status (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-status))

(defun judgement-criteria (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-criteria))

(defun judgement-facts (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-facts))

(defun judgement-results (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-results))

(defun judgement-query (judgement pattern)
  (declare (ignore judgement pattern))
  (not-built 'judgement-query))

(defun judgement-explanation (judgement)
  (declare (ignore judgement))
  (not-built 'judgement-explanation))

(defun explain-judgement (judgement &optional (stream *standard-output*))
  (declare (ignore judgement stream))
  (not-built 'explain-judgement))

(defun accept (solution &key criteria accuracy facts)
  (declare (ignore solution criteria accuracy facts))
  (not-built 'accept))
