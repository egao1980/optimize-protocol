(in-package #:optimize-protocol/tests)

(defun run-with-reference-backend ()
  "Run the protocol's own tests, then the conformance suite on the reference
backend (both suites: it is exact), then the accepted suite on stand-ins for
a float backend: an honest one must pass it, one whose answers are not
within its stated accuracy and one coarser than the suite's limit must fail
it (their failures are not printed); the same on stand-ins that declare
:INTEGER: an honest one must pass, one that is 2/5 off on an integer
variable must fail. Then the heuristic suite (0.7.0) on the stand-ins of
tests/climber.lisp: the climber must pass it, and each wrong one must fail
it: one that reports a point the problem refuses, one that ignores the
seed, one that says :OPTIMAL without a proof, one that loses its state
between advances, one that stops at the first point and one that ignores
the hint; and, after the review, the three of tests/review-climbers.lisp:
one that reports before its state is complete, one that keeps state in the
backend object and one that uses a hint only when it is a whole point.
Then the tests of the SAT bridge. True only when all of that held. The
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
           (coarse (quietly (coarse-backend)))
           (integer-honest (run-conformance (honest-integer-backend)))
           (integer-off (quietly (off-integer-backend)))
           (climber (run-conformance (climber)))
           (sloppy (quietly (sloppy-climber)))
           (seedless (quietly (seedless-climber)))
           (boastful (quietly (boastful-backend)))
           (forgetful (quietly (forgetful-climber)))
           (hasty (quietly (hasty-climber)))
           (deaf (quietly (deaf-climber)))
           (tardy (quietly (tardy-climber)))
           (cribbing (quietly (cribbing-climber)))
           (picky (quietly (picky-climber)))
           (bridge (run-bridge-tests)))
      (format t "~&own tests: ~:[FAILED~;passed~]~%~
                 conformance, reference backend: ~:[FAILED~;passed~]~%~
                 accepted suite, honest inexact backend: ~:[FAILED~;passed~]~%~
                 accepted suite, wrong backend: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 accepted suite, coarse backend: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 accepted suite, honest inexact integer backend: ~:[FAILED~;passed~]~%~
                 accepted suite, integer backend 2/5 off: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, climber: ~:[FAILED~;passed~]~%~
                 heuristic suite, infeasible incumbent: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, seed ignored: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, optimal without a proof: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, state lost between advances: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, stops at the first point: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, hint ignored: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, state not complete before a report: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, state kept in the backend: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 heuristic suite, hint used only when a whole point: ~:[refused, as it must be~;PASSED, and must not~]~%~
                 SAT bridge: ~:[FAILED~;passed~]~%"
              own conformance honest wrong coarse integer-honest integer-off
              climber sloppy seedless boastful forgetful hasty deaf
              tardy cribbing picky bridge)
      (and own conformance honest (not wrong) (not coarse)
           integer-honest (not integer-off)
           climber (not sloppy) (not seedless) (not boastful) (not forgetful)
           (not hasty) (not deaf)
           (not tardy) (not cribbing) (not picky)
           bridge t))))
