(in-package #:optimize-protocol/tests)

(defun run-with-reference-backend ()
  "Run the protocol's own tests, then the conformance suite on the reference
backend (both suites: it is exact), then the accepted suite on stand-ins for
a float backend: an honest one must pass it, one whose answers are not
within its stated accuracy and one coarser than the suite's limit must fail
it (their failures are not printed); the same on stand-ins that declare
:INTEGER: an honest one must pass, one that is 2/5 off on an integer
variable must fail. Then the tests of the SAT bridge. True only when all of
that held. The test-op of optimize-protocol/tests calls this:
ROVE:RUN-SUITE returns NIL on failure and does not signal."
  (flet ((quietly (backend)
           (let ((*standard-output* (make-broadcast-stream))
                 (*error-output* (make-broadcast-stream)))
             (run-conformance backend))))
    (let* ((own (rove:run-suite '#:optimize-protocol/tests))
           (conformance (run-conformance (make-instance 'reference-backend)))
           (honest (run-conformance (honest-backend)))
           (wrong (quietly (wrong-backend)))
           (coarse (quietly (coarse-backend)))
           (integer-honest (run-conformance (honest-integer-backend)))
           (integer-off (quietly (off-integer-backend)))
           (bridge (run-bridge-tests)))
      (format t "~&own tests: ~:[FAILED~;passed~]~%~
                 conformance, reference backend: ~:[FAILED~;passed~]~%~
                 accepted suite, honest inexact backend: ~:[FAILED~;passed~]~%~
                 accepted suite, wrong backend: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 accepted suite, coarse backend: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 accepted suite, honest inexact integer backend: ~:[FAILED~;passed~]~%~
                 accepted suite, integer backend 2/5 off: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 SAT bridge: ~:[FAILED~;passed~]~%"
              own conformance honest wrong coarse integer-honest integer-off bridge)
      (and own conformance honest (not wrong) (not coarse)
           integer-honest (not integer-off) bridge t))))
