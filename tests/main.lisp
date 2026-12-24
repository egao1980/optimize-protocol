(in-package #:optimize-protocol/tests)

(defun run-with-reference-backend ()
  "Run the protocol's own tests, then the conformance suite on the reference
backend (both suites: it is exact), then the accepted suite on stand-ins for
a float backend: an honest one must pass it, one whose answers are not
within its stated accuracy and one coarser than the suite's limit must fail
it (their failures are not printed). True only when all of that held. The
test-op of optimize-protocol/tests calls this: ROVE:RUN-SUITE returns NIL on
failure and does not signal."
  (flet ((quietly (backend)
           (let ((*standard-output* (make-broadcast-stream))
                 (*error-output* (make-broadcast-stream)))
             (run-conformance backend))))
    (let* ((own (rove:run-suite '#:optimize-protocol/tests))
           (conformance (run-conformance (make-instance 'reference-backend)))
           (honest (run-conformance (honest-backend)))
           (wrong (quietly (wrong-backend)))
           (coarse (quietly (coarse-backend))))
      (format t "~&own tests: ~:[FAILED~;passed~]~%~
                 conformance, reference backend: ~:[FAILED~;passed~]~%~
                 accepted suite, honest inexact backend: ~:[FAILED~;passed~]~%~
                 accepted suite, wrong backend: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 accepted suite, coarse backend: ~:[refused, as it must be~;PASSED, and must not~]~%"
              own conformance honest wrong coarse)
      (and own conformance honest (not wrong) (not coarse) t))))
