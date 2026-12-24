(defpackage #:optimize-protocol/tests
  (:use #:cl #:rove #:optimize-protocol #:optimize-protocol/acceptance)
  (:import-from #:optimize-protocol/conformance
                #:reference-backend
                #:run-conformance
                #:random-problem
                #:random-soft-problem
                #:random-session-script
                #:run-session-script
                #:random-quadratic-problem
                #:random-squared-problem
                #:random-integer-problem)
  (:import-from #:optimize-protocol/sat/tests
                #:run-bridge-tests)
  (:export #:run-with-reference-backend))
(in-package #:optimize-protocol/tests)

;;; Helpers shared by the test files. Handlers sit outside Rove's OK, which
;;; binds its own innermost handler: values are computed first, then
;;; asserted.

(defun syntax-error-from (thunk)
  "The OPTIMIZE-SYNTAX-ERROR that calling THUNK signals, or NIL when it
returns."
  (handler-case (progn (funcall thunk) nil)
    (optimize-syntax-error (condition) condition)))

(defun values-of (thunk)
  (multiple-value-list (funcall thunk)))
