(in-package #:optimize-protocol)

;;; SOLVE by stages: a problem with soft rows or a :lex objective on a
;;; backend that does not declare :STRENGTHS or :LEX. The backend is asked a
;;; sequence of problems that require neither: the required rows; then one
;;; per level that has soft rows, strongest first, minimising the weighted
;;; errors of its rows, or their weighted squares when the level is
;;; squared; then one per objective. Each stage holds the ones before it at
;;; their optimum, so the last answer is a lexicographic optimum of the
;;; original problem. Everything is built as forms and read by
;;; MAKE-PROBLEM: a stage problem is data like any other. The names of the
;;; error variables and the ids of the added rows are uninterned symbols:
;;; they cannot clash with the caller's.
;;;
;;; A stage is held by linear rows only, whatever it minimised, so the
;;; stages after a quadratic one are no harder than before.
;;;
;;;   A linear total or objective c.x: the row c.x = c.x*.
;;;
;;;   A convex objective, the sum of d.(L.x)^2 over its squares plus c.x:
;;;   the squares are strictly convex in the values L.x, so two optimal
;;;   points with different values of some L.x would have a better point
;;;   between them. Every L.x, and then c.x, is the same at every optimal
;;;   point, and a feasible point with those values has the optimal value:
;;;   the rows L.x = L.x* per square and c.x = c.x*.
;;;
;;;   A squared level, the sum of weight.amount^2 over its rows: for the
;;;   same reason the amount of every row is the same at every optimal
;;;   point, and a point whose amounts are no greater is optimal. Each row
;;;   becomes a required row on its own terms: a.x = a.x* for an = row,
;;;   a.x <= max(b, a.x*) for a <= row, a.x >= min(b, a.x*) for a >= row.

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

(defun squared-forms (rows)
  "Three values for ROWS, the soft rows of one squared level: the variable
forms of their error variables, the constraint forms that tie a row to its
error, and the level's total as an expression of the grammar. An = row
needs no error variable: it costs weight times (square (- a.x b)) in the
problem's own variables. An inequality has one error variable, at least 0,
and costs weight times its square."
  (let ((variables '())
        (constraints '())
        (cost '()))
    (loop for (nil relation terms rhs nil weight) in rows
          do (if (eq relation '=)
                 (push (list '* weight
                             (list 'square (list '- (terms-expression terms) rhs)))
                       cost)
                 (let ((name (make-symbol "ERROR")))
                   (push (list name :lower 0) variables)
                   (push (row-form relation
                                   (append terms
                                           ;; a.x - over <= b, a.x + under >= b
                                           (list (cons name (if (eq relation '<=) -1 1))))
                                   rhs)
                         constraints)
                   (push (list '* weight (list 'square name)) cost))))
    (values (nreverse variables) (nreverse constraints) (cons '+ (nreverse cost)))))

(defun held-forms (rows point)
  "The required constraint forms that hold ROWS, the soft rows of one
squared level, at the amounts they have at POINT: see the top of this
file. A row that holds at POINT is the row itself, required."
  (loop for (nil relation terms rhs) in rows
        for value = (terms-value terms point)
        collect (row-form relation terms (ecase relation
                                           (= value)
                                           (<= (max rhs value))
                                           (>= (min rhs value))))))

(defun objective-singles (problem)
  "The objectives of PROBLEM as the caller wrote them, one per stage."
  (let ((objective (%problem-objective problem)))
    (cond ((null objective) '())
          ((eq (first objective) :lex) (rest objective))
          (t (list objective)))))

(defun coarser-accuracy (left right)
  "The coarser of LEFT and RIGHT, two values of SOLUTION-ACCURACY: the
larger; NIL when either is NIL, an inexact answer that stated none."
  (and left right (max left right)))

(defun solve-by-stages (backend problem budget)
  "A solution of PROBLEM from the answers of BACKEND to its stages; see the
top of this file. BUDGET goes to every stage. A stage that answers :BUDGET
ends the solve with it, and so does one that answers :FEASIBLE, with its
values. The solution is exact when every answer was. Its accuracy is the
coarsest an answer stated, and NIL when an inexact answer stated none.
Signals OPTIMIZE-UNSUPPORTED, missing (:lex), before the backend runs, for
an objective that is not convex and is not the last: no linear rows hold it,
so the stages cannot serve it."
  (let ((variables (%problem-variables problem))
        (constraints (required-constraint-forms problem))
        (exact-p t)
        (accuracy 0)
        (point '()))
    (when (member :nonconvex (butlast (%problem-curvatures problem)))
      (error 'optimize-unsupported :backend backend :missing (list :lex)))
    (labels ((answer (status &rest keys)
               (return-from solve-by-stages
                 (apply #'make-solution problem status :exact-p exact-p :accuracy accuracy keys)))
             (caller-values (values)
               ;; VALUES without the error variables of a stage.
               (loop for name in (problem-names problem)
                     collect (assoc name values)))
             (run (objective)
               ;; One stage. Keeps the point of an :OPTIMAL answer. A :FEASIBLE one
               ;; satisfies the required rows but is not proven, so no later stage
               ;; may hold it: the solve ends with it. Its bound is the stage's and
               ;; not the problem's.
               (let ((solution (backend-solve backend
                                              (make-problem :variables variables
                                                            :constraints constraints
                                                            :objective objective)
                                              :budget budget)))
                 ;; Every answer counts, the one that ends the solve too.
                 (setf exact-p (and exact-p (solution-exact-p solution))
                       accuracy (coarser-accuracy accuracy (solution-accuracy solution)))
                 (case (solution-status solution)
                   (:optimal (setf point (solution-values solution)))
                   (:feasible (answer :feasible
                                      :values (caller-values (solution-values solution))))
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
      (loop for (level . kind) in (%problem-kinds problem)
            do (let ((rows (remove level (%problem-soft-rows problem)
                                   :key #'fifth :test-not #'eq))
                     (variables-before variables)
                     (constraints-before constraints))
                 (cond
                   ((null rows))
                   ((eq kind :squared)
                    (multiple-value-bind (error-variables error-constraints cost)
                        (squared-forms rows)
                      (setf variables (append variables error-variables)
                            constraints (append constraints error-constraints))
                      (let ((solution (run (list :minimize cost))))
                        (unless (eq (solution-status solution) :optimal)
                          (inconsistent level solution)))
                      ;; The amounts of the rows are those of every optimal
                      ;; point: each row is held on its own terms, and the
                      ;; error variables are gone.
                      (setf variables variables-before
                            constraints (append constraints-before
                                                (held-forms rows point)))))
                   (t
                    (multiple-value-bind (error-variables error-constraints cost)
                        (elastic-forms rows)
                      (setf variables (append variables error-variables)
                            constraints (append constraints error-constraints))
                      (let ((solution (run (list :minimize (terms-expression cost)))))
                        (unless (eq (solution-status solution) :optimal)
                          (inconsistent level solution)))
                      (if (zerop (terms-value cost point))
                          ;; Every row of the level holds: from here on they
                          ;; are required rows, and their error variables
                          ;; are gone.
                          (setf variables variables-before
                                constraints (append constraints-before
                                                    (loop for (nil relation terms rhs) in rows
                                                          collect (row-form relation terms rhs))))
                          (hold cost)))))))
      ;; The objectives, in order. One with quadratic terms is given as the
      ;; caller wrote it, which MAKE-PROBLEM reads to the same normal form.
      (loop for ((sense terms nil quadratic) . more) on (%problem-stages problem)
            for single in (objective-singles problem)
            for squares in (%problem-curvatures problem)
            do (let ((solution (run (if quadratic
                                        single
                                        (list sense (terms-expression terms))))))
                 (ecase (solution-status solution)
                   (:optimal (when more
                               (when quadratic
                                 (loop for (nil . factor) in squares
                                       do (hold factor)))
                               (when terms
                                 (hold terms))))
                   (:unbounded (answer :unbounded))
                   (:infeasible (inconsistent sense solution)))))
      (answer :optimal :values (caller-values point)))))
