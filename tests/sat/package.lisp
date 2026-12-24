(defpackage #:optimize-protocol/sat/tests
  (:use #:cl #:rove #:optimize-protocol #:optimize-protocol/sat)
  (:local-nicknames (#:sat #:sat-protocol)
                    (#:cdcl #:sat-backend-cdcl))
  (:import-from #:optimize-protocol/conformance
                #:reference-backend
                #:random-zero-one-problem)
  (:export #:run-bridge-tests))

(in-package #:optimize-protocol/sat/tests)

;;; The tests of optimize-protocol/sat, in a package of their own:
;;; sat-protocol and optimize-protocol both export SOLVE, MINIMIZE and
;;; USE-BACKEND. Only exports are used, of every system.

(defvar *sink* nil
  "Where a test puts the value of a call that must signal, so that the
compiler cannot drop the call.")

(defun run-bridge-tests ()
  "Run the tests of the bridge. True when every one passed."
  (and (rove:run-suite '#:optimize-protocol/sat/tests) t))

(defun bridge ()
  (make-instance 'sat-bridge-backend))

(defun reference ()
  (make-instance 'reference-backend))

(defun names-of (problem)
  (mapcar #'variable-name (problem-variables problem)))

(defun assignments (names)
  "Every assignment of NAMES, as ((name . boolean) ...) each."
  (if (null names)
      (list '())
      (loop for rest in (assignments (rest names))
            collect (acons (first names) nil rest)
            collect (acons (first names) t rest))))

(defun values-of-assignment (problem assignment)
  "((name . 0|1) ...) in declaration order."
  (loop for name in (names-of problem)
        collect (cons name (if (cdr (assoc name assignment)) 1 0))))

(defun objective-at (problem values)
  (solution-objective (make-solution problem :feasible :values values)))

(defun row-holds-p (row values)
  (destructuring-bind (id relation terms rhs) row
    (declare (ignore id))
    (let ((lhs (loop for (name . coefficient) in terms
                     sum (* coefficient (cdr (assoc name values))))))
      (ecase relation
        (<= (<= lhs rhs))
        (>= (>= lhs rhs))
        (= (= lhs rhs))))))

(defun sat-cost (objective assignment)
  "The cost sat-protocol gives ASSIGNMENT under ((weight . literal) ...)."
  (loop for (weight . literal) in objective
        when (sat:formula-eval literal assignment)
          sum weight))

(defun best-objective (problem)
  "The best objective of the 0-1 problem PROBLEM, which maximises, over
every assignment that satisfies it; NIL when none does. For problems too
large for the reference backend, whose relaxation is a vertex enumeration."
  (let ((best nil))
    (dolist (assignment (assignments (names-of problem)) best)
      (let ((values (values-of-assignment problem assignment)))
        (when (eq t (values (problem-satisfied-p problem values)))
          (let ((objective (objective-at problem values)))
            (when (or (null best) (> objective best))
              (setf best objective))))))))
