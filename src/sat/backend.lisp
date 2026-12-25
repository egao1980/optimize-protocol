(in-package #:optimize-protocol/sat)

;;; The bridge as a backend: every search is sat-protocol's.

(defmethod backend-capabilities ((backend sat-bridge-backend))
  (copy-list *capabilities*))

(defun run-sat (backend pseudo-boolean budget hint)
  "One run of sat-protocol with BUDGET decisions, NIL for no limit, starting
from the model HINT unless it is NIL. Three values: :OPTIMAL (a plain SOLVE
has nothing to improve), :INCUMBENT, :UNSAT, or :NO-ANSWER when the budget ran
out before the first model; the model; and its cost."
  (let ((formula (pseudo-boolean-formula pseudo-boolean))
        (objective (pseudo-boolean-objective pseudo-boolean))
        (sat-backend (sat-bridge-backend-sat-backend backend))
        (strategy (sat-bridge-backend-strategy backend)))
    ;; The restarts of this condition cannot grant a given number of
    ;; decisions, so the run is given up: SOLVE-ZERO-ONE offers STORE-VALUE.
    (handler-case
        (if objective
            (multiple-value-bind (model cost optimal-p)
                (apply #'sat:minimize formula objective
                       :backend sat-backend :budget budget
                       (append (and strategy (list :strategy strategy))
                               (and hint (list :hint hint))))
              ;; the model of a formula without variables is NIL too
              (cond ((null cost) (values :unsat nil nil))
                    (optimal-p (values :optimal model cost))
                    (t (values :incumbent model cost))))
            (multiple-value-bind (model satisfiable-p)
                (sat:solve formula :backend sat-backend :budget budget)
              (if satisfiable-p
                  (values :optimal model 0)
                  (values :unsat nil nil))))
      (sat:sat-budget-exceeded ()
        (values :no-answer nil nil)))))

(defun better-cost-p (cost other)
  "True when COST is less than OTHER; lists, the costs of a :lex objective,
are compared at the first place they differ."
  (if (listp cost)
      (loop for left in cost
            for right in other
            unless (= left right)
              return (< left right))
      (< cost other)))

(defun solve-zero-one (problem backend budget)
  "The solution of the 0-1 problem PROBLEM. A run of MINIMIZE that is out of
budget cannot be resumed, so STORE-VALUE starts another with the whole
allowance so far and the best model as its hint. That model is kept here: a
hint does not make sat-protocol return it."
  (let ((pseudo-boolean (problem-pseudo-boolean problem))
        (allowance budget)
        (best nil)
        (best-cost nil))
    (loop
      (multiple-value-bind (outcome model cost)
          (run-sat backend pseudo-boolean allowance best)
        (ecase outcome
          (:optimal
           (return (make-solution problem :optimal
                                  :values (pseudo-boolean-values pseudo-boolean model))))
          (:unsat
           (return (make-solution problem :infeasible)))
          (:incumbent
           (when (or (null best-cost) (better-cost-p cost best-cost))
             (setf best model
                   best-cost cost)))
          (:no-answer)))
      (let ((steps (signal-budget-exceeded allowance)))
        (cond (steps
               (incf allowance steps))
              (best-cost
               ;; The bound that needs no search: no literal of the cost true.
               (return (make-solution
                        problem :feasible
                        :values (pseudo-boolean-values pseudo-boolean best)
                        :bound (unless (lex-objective-p pseudo-boolean)
                                 (pseudo-boolean-cost pseudo-boolean 0)))))
              (t
               (return (make-solution problem :budget))))))))

(defun read-other-backend ()
  "The argument list of the restart USE-BACKEND, asked of the user."
  (format *query-io* "~&A form that evaluates to a backend: ")
  (force-output *query-io*)
  (list (eval (read *query-io*))))

(defmethod backend-solve ((backend sat-bridge-backend) problem &key budget)
  (multiple-value-bind (variable reason) (first-not-zero-one problem)
    (if variable
        (restart-case (error 'optimize-not-zero-one :backend backend :missing nil
                                                    :variable variable :reason reason)
          (use-backend (other)
            :report "Solve the problem with another backend."
            :interactive read-other-backend
            (solve problem :backend other :budget budget)))
        (solve-zero-one problem backend budget))))

(defmethod backend-infeasible-core ((backend sat-bridge-backend) problem &key minimal)
  ;; The range of a :BOOLEAN is no row of a core. That of an :INTEGER is two
  ;; rows a core may need, and a SAT variable cannot be without it.
  (let ((other (find :boolean (problem-variables problem)
                     :key #'variable-kind :test-not #'eq)))
    (when other
      (error 'optimize-not-zero-one
             :backend backend :missing nil :variable (variable-name other)
             :reason (format nil "is ~S, and a core is found for :BOOLEAN variables only"
                             (variable-kind other)))))
  ;; A row that every assignment meets is in no core.
  (let ((named (remove :true (pseudo-boolean-named (problem-pseudo-boolean problem))
                       :key (lambda (entry) (sat:formula-operator (cdr entry))))))
    (multiple-value-bind (core found-p)
        (sat:unsat-core (sat:sat-true) :named named :minimal minimal
                                       :backend (sat-bridge-backend-sat-backend backend))
      (if found-p
          (values (loop for (id) in named
                        when (member id core :test #'equal)
                          collect id)
                  t)
          (values nil nil)))))
