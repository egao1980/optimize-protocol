(in-package #:optimize-protocol)

;;; SOLVE by stages: a problem with soft rows or a :lex objective on a
;;; backend that does not declare :STRENGTHS or :LEX. The backend is asked a
;;; sequence of problems that require neither: the required rows; then one
;;; per level that has soft rows, strongest first, minimising the weighted
;;; errors of its rows; then one per objective. Each stage holds the ones
;;; before it at their optimum, so the last answer is a lexicographic
;;; optimum of the original problem. Everything is built as forms and read
;;; by MAKE-PROBLEM: a stage problem is data like any other. The names of
;;; the error variables and the ids of the added rows are uninterned
;;; symbols: they cannot clash with the caller's.

(define-condition inconsistent-stage (optimize-error)
  ((backend :initarg :backend :reader inconsistent-stage-backend)
   (stage :initarg :stage :reader inconsistent-stage-stage)
   (status :initarg :status :reader inconsistent-stage-status))
  (:report (lambda (condition stream)
             (format stream "The backend ~S answered ~S at the stage ~S of a solve by stages, ~
                             which contradicts its answer to the stage before."
                     (inconsistent-stage-backend condition)
                     (inconsistent-stage-status condition)
                     (inconsistent-stage-stage condition))))
  (:documentation "What SOLVE signals, as an OPTIMIZE-ERROR, when a backend's
answer to a stage cannot be: a stage after the first is feasible, because
the point of the stage before satisfies it, and the errors of a level are
bounded below by 0. It is not a status of the caller's problem."))

(defun terms-expression (terms)
  "TERMS, ((name . coefficient) ...), as an expression of the grammar."
  (cons '+ (loop for (name . coefficient) in terms
                 collect (list '* coefficient name))))

(defun terms-value (terms values)
  "The sum of TERMS at VALUES, an alist with every name of TERMS."
  (loop for (name . coefficient) in terms
        sum (* coefficient (cdr (assoc name values)))))

(defun row-form (relation terms rhs)
  "The required constraint \"sum of TERMS RELATION RHS\" under a fresh id."
  (list :constraint (make-symbol "ROW")
        (list relation (terms-expression terms) rhs)))

(defun elastic-forms (rows)
  "Three values for ROWS, the soft rows of one level: the variable forms of
their error variables (two for an = row, one for an inequality, each at
least 0), the constraint forms that tie each row to its errors, and the
terms of the level's total: weight times error."
  (let ((variables '())
        (constraints '())
        (cost '()))
    (loop for (nil relation terms rhs nil weight) in rows
          do (flet ((an-error (coefficient)
                      (let ((name (make-symbol "ERROR")))
                        (push (list name :lower 0) variables)
                        (push (cons name weight) cost)
                        (cons name coefficient))))
               (push (row-form relation
                               (append terms
                                       (ecase relation
                                         ;; a.x - over + under = b
                                         (= (list (an-error -1) (an-error 1)))
                                         ;; a.x - over <= b
                                         (<= (list (an-error -1)))
                                         ;; a.x + under >= b
                                         (>= (list (an-error 1)))))
                               rhs)
                     constraints)))
    (values (nreverse variables) (nreverse constraints) (nreverse cost))))

(defun solve-by-stages (backend problem budget)
  "A solution of PROBLEM from the answers of BACKEND to its stages; see the
top of this file. BUDGET goes to every stage, and a stage that answers
:BUDGET ends the solve. The solution is exact when every answer was."
  (let ((variables (%problem-variables problem))
        (constraints (required-constraint-forms problem))
        (exact-p t)
        (point '()))
    (labels ((answer (status &rest keys)
               (return-from solve-by-stages
                 (apply #'make-solution problem status :exact-p exact-p keys)))
             (run (objective)
               ;; One stage. Keeps the point of an :OPTIMAL answer.
               (let ((solution (backend-solve backend
                                              (make-problem :variables variables
                                                            :constraints constraints
                                                            :objective objective)
                                              :budget budget)))
                 (setf exact-p (and exact-p (solution-exact-p solution)))
                 (case (solution-status solution)
                   (:optimal (setf point (solution-values solution)))
                   (:budget (answer :budget)))
                 solution))
             (hold (terms)
               ;; From here on TERMS keep the value they have at the point.
               (setf constraints
                     (append constraints
                             (list (row-form '= terms (terms-value terms point))))))
             (inconsistent (stage solution)
               (error 'inconsistent-stage :backend backend :stage stage
                                          :status (solution-status solution))))
      ;; The required rows. Their ids are the caller's, so a Farkas
      ;; certificate of this stage is one of PROBLEM.
      (let ((solution (run nil)))
        (when (eq (solution-status solution) :infeasible)
          (let ((certificate (solution-certificate solution)))
            (if (and (consp certificate) (eq (first certificate) :infeasible))
                (answer :infeasible :multipliers (getf (rest certificate) :multipliers))
                (answer :infeasible)))))
      ;; The levels, strongest first.
      (dolist (level (%problem-levels problem))
        (let ((rows (remove level (%problem-soft-rows problem)
                            :key #'fifth :test-not #'eq)))
          (when rows
            (multiple-value-bind (error-variables error-constraints cost)
                (elastic-forms rows)
              (let ((variables-before variables)
                    (constraints-before constraints))
                (setf variables (append variables error-variables)
                      constraints (append constraints error-constraints))
                (let ((solution (run (list :minimize (terms-expression cost)))))
                  (unless (eq (solution-status solution) :optimal)
                    (inconsistent level solution)))
                (if (zerop (terms-value cost point))
                    ;; Every row of the level holds: from here on they are
                    ;; required rows, and their error variables are gone.
                    (setf variables variables-before
                          constraints (append constraints-before
                                              (loop for (nil relation terms rhs) in rows
                                                    collect (row-form relation terms rhs))))
                    (hold cost)))))))
      ;; The objectives, in order.
      (loop for ((sense terms) . more) on (%problem-stages problem)
            do (let ((solution (run (list sense (terms-expression terms)))))
                 (ecase (solution-status solution)
                   (:optimal (when (and more terms)
                               (hold terms)))
                   (:unbounded (answer :unbounded))
                   (:infeasible (inconsistent sense solution)))))
      (answer :optimal :values (loop for name in (problem-names problem)
                                     collect (assoc name point))))))
