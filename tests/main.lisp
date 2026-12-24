(in-package #:optimize-protocol/tests)

(defun run-with-reference-backend ()
  "Run the protocol's own tests, then the conformance suite on the reference
backend. True only when both passed. The test-op of optimize-protocol/tests
calls this: ROVE:RUN-SUITE returns NIL on failure and does not signal."
  (let ((own (rove:run-suite '#:optimize-protocol/tests))
        (conformance (run-conformance (make-instance 'reference-backend))))
    (and own conformance t)))
