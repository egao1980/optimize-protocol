(in-package #:optimize-protocol/acceptance)

;;; ACCEPT: the answer, or a condition with restarts (CLHS 9). The
;;; restarts are established by RESTART-CASE around the ERROR form, so they
;;; are associated with the condition.

(define-condition optimize-not-accepted (optimize-error)
  ((judgement :initarg :judgement :reader optimize-not-accepted-judgement
              :documentation "The judgement that says not accepted."))
  (:report (lambda (condition stream)
             (write-string (judgement-explanation
                            (optimize-not-accepted-judgement condition))
                           stream)))
  (:documentation "ACCEPT judged an answer and its criteria do not hold.
The report is the explanation of the judgement. Restarts: CONTINUE accepts
the answer as it is, USE-VALUE judges another solution in its place,
USE-BACKEND solves the problem again on another backend and judges that
answer."))

(defun read-evaluated (prompt)
  "The argument list of a restart that takes one object, asked of the user."
  (format *query-io* "~&~A: " prompt)
  (force-output *query-io*)
  (list (eval (read *query-io*))))

(defun accept (solution &rest keys &key criteria accuracy facts)
  "Judge SOLUTION with the keys of JUDGE. Two values, the solution and its
judgement, when it is accepted. Otherwise signals OPTIMIZE-NOT-ACCEPTED
with the restarts CONTINUE (return the solution and its judgement, which
says not accepted), USE-VALUE (judge another solution in its place) and
USE-BACKEND (solve the solution's problem on another backend and judge that
answer). A replacement is judged with the same keys and signalled in its
turn when it fails them."
  (declare (ignore criteria accuracy facts))
  (loop
    (let ((judgement (apply #'judge solution keys)))
      (when (judgement-accepted-p judgement)
        (return (values solution judgement)))
      (restart-case (error 'optimize-not-accepted :judgement judgement)
        (continue ()
          :report "Accept the answer as it is."
          (return (values solution judgement)))
        (use-value (other)
          :report "Judge another solution in its place."
          :interactive (lambda () (read-evaluated "A form that evaluates to a solution"))
          (setf solution other))
        (use-backend (backend)
          :report "Solve the problem on another backend and judge that answer."
          :interactive (lambda () (read-evaluated "A form that evaluates to a backend"))
          (setf solution (solve (solution-problem solution) :backend backend)))))))
