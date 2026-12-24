(in-package #:optimize-protocol/conformance)

;;; The reference backend: the oracle of the conformance suite.
;;;
;;; Brute force over exact rationals, written to be obviously right, not
;;; fast. Every question becomes a system in standard form (equations over
;;; non-negative unknowns: a free unknown is split in two, x = x+ - x-, an
;;; inequality gets a slack) and is answered by enumerating its basic
;;; solutions with Gaussian elimination:
;;;
;;;   feasible?    a basic feasible solution of the rows
;;;   optimum      the best basic feasible solution
;;;   unbounded?   a basic solution of the recession cone, normalised to
;;;                improve the objective by exactly 1
;;;   duals        a basic solution of the dual system
;;;   infeasible   a basic solution of the Farkas system
;;;
;;; A non-empty set {z >= 0 : A z = b} has a basic feasible solution, and a
;;; linear objective that is bounded on it attains its minimum at one. The
;;; cost is exponential: this is for problems of a few variables.
;;;
;;; Only the exports of optimize-protocol are used.

(defclass reference-backend ()
  ()
  (:documentation "The oracle: enumerates basic solutions, for a quadratic
objective sets of active rows, and for integer variables every integer
assignment inside their bounds, in exact rational arithmetic. Capabilities
(:linear :quadratic :integer :exact :duals :certificate). One budget step
per candidate examined: a basis, or a set of active rows."))

(defmethod backend-capabilities ((backend reference-backend))
  (list :linear :quadratic :integer :exact :duals :certificate))

(defvar *meter* nil
  "NIL, or a function of no arguments that counts one budget step for a
solve that is part of a larger one: the integer enumeration (0.5.0) binds
it around the continuous problems it solves, so that one budget covers
them all.")

;;; Gaussian elimination

(defun row-reduce (rows width)
  "The reduced row echelon form of ROWS, vectors of WIDTH + 1 rationals: the
coefficients of an equation and its right-hand side. Two values: the
non-zero rows, and the pivot column of each. The right-hand side is reduced
as one more column, so an inconsistent system shows as a pivot in column
WIDTH (a row that reads 0 = 1)."
  (let ((pending (mapcar #'copy-seq rows))
        (reduced '())
        (pivots '()))
    (dotimes (column (1+ width))
      (let ((pivot (find-if (lambda (row) (/= 0 (svref row column))) pending)))
        (when pivot
          (setf pending (remove pivot pending :test #'eq))
          (let ((scale (svref pivot column)))
            (dotimes (i (1+ width))
              (setf (svref pivot i) (/ (svref pivot i) scale))))
          (dolist (row (append pending reduced))
            (let ((factor (svref row column)))
              (unless (zerop factor)
                (dotimes (i (1+ width))
                  (decf (svref row i) (* factor (svref pivot i)))))))
          (push pivot reduced)
          (push column pivots))))
    (values (nreverse reduced) (nreverse pivots))))

;;; Basic solutions of a system in standard form

(defun standard-columns (signs)
  "The columns of the standard form for unknowns with SIGNS, a list of
:NON-NEGATIVE, :NON-POSITIVE and :FREE: (unknown . factor) per column, the
unknown being factor times the column's non-negative variable. A free
unknown has two columns, factors 1 and -1."
  (loop for sign in signs
        for unknown from 0
        append (ecase sign
                 (:non-negative (list (cons unknown 1)))
                 (:non-positive (list (cons unknown -1)))
                 (:free (list (cons unknown 1) (cons unknown -1))))))

(defun map-basic-solutions (function equations signs count-step)
  "Call FUNCTION with every basic feasible solution of EQUATIONS under
SIGNS, as a vector over the unknowns. EQUATIONS is a list of vectors: one
coefficient per unknown, then the right-hand side. COUNT-STEP is called
before each candidate basis is examined."
  (let* ((columns (standard-columns signs))
         (width (length columns))
         (unknowns (length signs))
         (rows (loop for equation in equations
                     collect (let ((row (make-array (1+ width))))
                               (loop for (unknown . factor) in columns
                                     for i from 0
                                     do (setf (svref row i)
                                              (* factor (svref equation unknown))))
                               (setf (svref row width) (svref equation unknowns))
                               row))))
    (multiple-value-bind (system pivots) (row-reduce rows width)
      ;; SYSTEM has the solutions of ROWS and full row rank, unless it is
      ;; inconsistent, and then there is nothing to enumerate.
      (unless (member width pivots)
        (let ((size (length system)))
          (labels ((examine (basis)
                     ;; BASIS: SIZE column indexes, ascending. Restricted to
                     ;; them the system is square; it has one solution when
                     ;; every column gets a pivot.
                     (funcall count-step)
                     (multiple-value-bind (solved solved-pivots)
                         (row-reduce (loop for row in system
                                           collect (let ((short (make-array (1+ size))))
                                                     (loop for column in basis
                                                           for i from 0
                                                           do (setf (svref short i)
                                                                    (svref row column)))
                                                     (setf (svref short size)
                                                           (svref row width))
                                                     short))
                                     size)
                       (when (and (= (length solved-pivots) size)
                                  (not (member size solved-pivots))
                                  (every (lambda (row) (>= (svref row size) 0)) solved))
                         (let ((solution (make-array unknowns :initial-element 0)))
                           (loop for row in solved
                                 for pivot in solved-pivots
                                 do (destructuring-bind (unknown . factor)
                                        (nth (nth pivot basis) columns)
                                      (incf (svref solution unknown)
                                            (* factor (svref row size)))))
                           (funcall function solution)))))
                   (twin-chosen-p (column chosen)
                     ;; The two columns of a free unknown are opposite: no
                     ;; basis holds both.
                     (find (car (nth column columns)) chosen
                           :key (lambda (other) (car (nth other columns)))))
                   (choose (from chosen needed)
                     (cond ((zerop needed) (examine (reverse chosen)))
                           ((< (- width from) needed))
                           (t (unless (twin-chosen-p from chosen)
                                (choose (1+ from) (cons from chosen) (1- needed)))
                              (choose (1+ from) chosen needed)))))
            (choose 0 '() size)))))))

(defun first-basic-solution (equations signs count-step)
  "A basic feasible solution of EQUATIONS under SIGNS, or NIL."
  (map-basic-solutions (lambda (solution)
                         (return-from first-basic-solution solution))
                       equations signs count-step)
  nil)

;;; The systems

(defun dot (coefficients vector)
  (loop for c across coefficients
        for i from 0
        sum (* c (svref vector i))))

(defun slack-system (variables matrix relations right-hand-sides)
  "Equations and signs of the rows  a . x REL b  over VARIABLES free x and one
non-negative slack per inequality:  a . x + s = b  for <=,  a . x - s = b
for >=."
  (let ((slacks (count-if-not (lambda (relation) (eq relation '=)) relations))
        (slack 0))
    (values
     (loop for coefficients in matrix
           for relation in relations
           for b in right-hand-sides
           collect (let ((equation (make-array (+ variables slacks 1) :initial-element 0)))
                     (replace equation coefficients)
                     (unless (eq relation '=)
                       (setf (svref equation (+ variables slack))
                             (if (eq relation '<=) 1 -1))
                       (incf slack))
                     (setf (svref equation (+ variables slacks)) b)
                     equation))
     (append (make-list variables :initial-element :free)
             (make-list slacks :initial-element :non-negative)))))

(defun multiplier-equations (matrix right-hand-sides targets target)
  "The equations over one multiplier y per row:  sum y_i a_ij = TARGETS_j  for
every variable j, and  sum y_i b_i = TARGET."
  (let ((rows (length matrix)))
    (append
     (loop for j from 0 below (length targets)
           collect (let ((equation (make-array (1+ rows))))
                     (loop for coefficients in matrix
                           for i from 0
                           do (setf (svref equation i) (svref coefficients j)))
                     (setf (svref equation rows) (svref targets j))
                     equation))
     (list (let ((equation (make-array (1+ rows))))
             (replace equation right-hand-sides)
             (setf (svref equation rows) target)
             equation)))))

;;; The backend

(defmethod backend-solve ((backend reference-backend) problem &key budget)
  (let* ((names (mapcar #'variable-name (problem-variables problem)))
         (variables (length names))
         (rows (problem-rows problem))
         (ids (mapcar #'first rows))
         (relations (mapcar #'second rows))
         (matrix (loop for (nil nil terms nil) in rows
                       collect (let ((coefficients (make-array variables :initial-element 0)))
                                 (loop for (name . coefficient) in terms
                                       do (setf (svref coefficients (position name names))
                                                coefficient))
                                 coefficients)))
         (right-hand-sides (mapcar #'fourth rows))
         (steps 0)
         (allowed budget))
    (multiple-value-bind (sense terms) (problem-objective-terms problem)
      (let* ((sign (if (eq sense :maximize) -1 1))
             ;; The objective to minimise: the problem's own, negated under
             ;; :maximize, zero without one.
             (objective (let ((coefficients (make-array variables :initial-element 0)))
                          (loop for (name . coefficient) in terms
                                do (setf (svref coefficients (position name names))
                                         (* sign coefficient)))
                          coefficients))
             (zeros (make-array variables :initial-element 0)))
        (flet ((count-step ()
                 (cond (*meter*
                        (funcall *meter*))
                       (t
                        (when (and allowed (>= steps allowed))
                          (let ((more (signal-budget-exceeded budget)))
                            (if more
                                (incf allowed more)
                                (return-from backend-solve (make-solution problem :budget)))))))
                 (incf steps))
               (by-name (vector) (loop for name in names
                                       for i from 0
                                       collect (cons name (svref vector i))))
               (by-row (vector factor) (loop for id in ids
                                             for i from 0
                                             collect (cons id (* factor (svref vector i))))))
          (let ((answer
                  (let ((best nil))
                    ;; 1. The best basic feasible solution of the rows.
                    (multiple-value-bind (equations signs)
                        (slack-system variables matrix relations right-hand-sides)
                      (map-basic-solutions
                       (lambda (solution)
                         (when (or (null best) (< (dot objective solution) (dot objective best)))
                           (setf best solution)))
                       equations signs #'count-step))
                    (cond
                      ((null best)
                       ;; 2. Infeasible. Farkas: y >= 0 on <= rows, y <= 0 on
                       ;; >= rows, sum y a = 0, sum y b = -1.
                       (let ((multipliers
                               (first-basic-solution
                                (multiplier-equations matrix right-hand-sides zeros -1)
                                (loop for relation in relations
                                      collect (ecase relation
                                                (<= :non-negative)
                                                (>= :non-positive)
                                                (= :free)))
                                #'count-step)))
                         (unless multipliers
                           (error "reference-backend: no Farkas multipliers for an infeasible problem"))
                         (make-solution problem :infeasible
                                                :multipliers (by-row multipliers 1))))
                      (t
                       ;; 3. Feasible. A ray d of the recession cone (the rows
                       ;; with right-hand side 0) with objective . d = -1?
                       (let ((ray
                               (multiple-value-bind (equations signs)
                                   (slack-system variables matrix relations
                                                 (make-list (length rows) :initial-element 0))
                                 (first-basic-solution
                                  (append equations
                                          (list (let ((equation (make-array (1+ (length signs))
                                                                            :initial-element 0)))
                                                  (replace equation objective)
                                                  (setf (svref equation (length signs)) -1)
                                                  equation)))
                                  signs #'count-step))))
                         (if ray
                             (make-solution problem :unbounded
                                                    :values (by-name best)
                                                    :ray (by-name ray))
                             ;; 4. Optimal. Duals of the minimisation: y <= 0
                             ;; on <= rows, y >= 0 on >= rows, sum y a = c,
                             ;; sum y b = c . x. Under :maximize the
                             ;; problem's own duals are their negatives.
                             (let ((duals
                                     (first-basic-solution
                                      (multiplier-equations matrix right-hand-sides objective
                                                            (dot objective best))
                                      (loop for relation in relations
                                            collect (ecase relation
                                                      (<= :non-positive)
                                                      (>= :non-negative)
                                                      (= :free)))
                                      #'count-step)))
                               (unless duals
                                 (error "reference-backend: no duals for an optimal answer"))
                               (make-solution problem :optimal
                                                      :values (by-name best)
                                                      :duals (by-row duals sign))))))))))
            ;; Every solve takes at least one step.
            (when (zerop steps) (count-step))
            answer))))))

;;; Convex quadratic objectives (0.3.0)
;;;
;;; Minimise  1/2 x.Hx + c.x  on the rows, H positive semidefinite (the
;;; protocol refuses anything else before a backend runs). The problem's own
;;; objective under :minimize, its negative under :maximize; H_xx is twice
;;; the coefficient of x.x and H_xy the coefficient of x.y.
;;;
;;;   feasible?    a basic feasible solution of the rows, as above
;;;   infeasible   a basic solution of the Farkas system, as above
;;;   unbounded?   a ray d of the recession cone with H d = 0 and c.d = -1.
;;;                A convex quadratic that is bounded below on a non-empty
;;;                polyhedron attains its minimum (Frank and Wolfe), and it
;;;                is unbounded exactly when such a ray exists
;;;   optimum      every set W of at most n inequality rows is taken as
;;;                equalities, with the equality rows. The KKT system
;;;                    H x - sum_i l_i a_i = -c,   a_i . x = b_i  (i in W)
;;;                is solved exactly; any solution minimises the objective on
;;;                the rows of W held as equalities. A solution that
;;;                satisfies every row is a candidate, and the best candidate
;;;                is the optimum: at an optimal point of a smallest face of
;;;                the optimal set, the active rows (a linearly independent
;;;                choice of them, so at most n) give a system all of whose
;;;                solutions are optimal points
;;;   duals        a basic solution of the dual system with the gradient
;;;                g = c + H x in the place of c:  sum y_i a_i = g,
;;;                sum y_i b_i = g . x.  With the feasible x these are the KKT
;;;                conditions

(defun kkt-point (hessian linear rows right-hand-sides variables)
  "A point that minimises 1/2 x.Hx + LINEAR.x on  a . x = b  for the ROWS
(coefficient vectors) and RIGHT-HAND-SIDES, as a vector over the VARIABLES
unknowns; NIL when there is none. HESSIAN is a list of row vectors."
  (let* ((active (length rows))
         (width (+ variables active))
         (equations
           (append
            ;; H x - sum l_i a_i = -c
            (loop for row in hessian
                  for j from 0
                  collect (let ((equation (make-array (1+ width) :initial-element 0)))
                            (replace equation row)
                            (loop for coefficients in rows
                                  for i from variables
                                  do (setf (svref equation i) (- (svref coefficients j))))
                            (setf (svref equation width) (- (svref linear j)))
                            equation))
            ;; a_i . x = b_i
            (loop for coefficients in rows
                  for b in right-hand-sides
                  collect (let ((equation (make-array (1+ width) :initial-element 0)))
                            (replace equation coefficients)
                            (setf (svref equation width) b)
                            equation)))))
    (multiple-value-bind (reduced pivots) (row-reduce equations width)
      (unless (member width pivots)
        ;; Every unknown without a pivot is taken as 0: the pivot unknowns
        ;; are then the right-hand sides.
        (let ((point (make-array variables :initial-element 0)))
          (loop for row in reduced
                for pivot in pivots
                when (< pivot variables)
                  do (setf (svref point pivot) (svref row width)))
          point)))))

(defun map-subsets (function items limit)
  "Call FUNCTION with every subset of ITEMS of at most LIMIT elements, in the
order of ITEMS; the smaller of two nested subsets first."
  (labels ((choose (rest chosen room)
             (funcall function (reverse chosen))
             (when (plusp room)
               (loop for (item . more) on rest
                     do (choose more (cons item chosen) (1- room))))))
    (choose items '() limit)))

(defun solve-quadratic (problem budget)
  "The answer of the reference backend to PROBLEM, whose objective has a
quadratic part and is convex; see above."
  (let* ((names (mapcar #'variable-name (problem-variables problem)))
         (variables (length names))
         (rows (problem-rows problem))
         (ids (mapcar #'first rows))
         (relations (mapcar #'second rows))
         (matrix (loop for (nil nil terms nil) in rows
                       collect (let ((coefficients (make-array variables :initial-element 0)))
                                 (loop for (name . coefficient) in terms
                                       do (setf (svref coefficients (position name names))
                                                coefficient))
                                 coefficients)))
         (right-hand-sides (mapcar #'fourth rows))
         (steps 0)
         (allowed budget))
    (multiple-value-bind (sense terms constant quadratic) (problem-objective-terms problem)
      (declare (ignore constant))
      (let* ((sign (if (eq sense :maximize) -1 1))
             (linear (let ((coefficients (make-array variables :initial-element 0)))
                       (loop for (name . coefficient) in terms
                             do (setf (svref coefficients (position name names))
                                      (* sign coefficient)))
                       coefficients))
             (hessian (let ((matrix (loop repeat variables
                                          collect (make-array variables :initial-element 0))))
                        (loop for ((first . second) . coefficient) in quadratic
                              for i = (position first names)
                              for j = (position second names)
                              do (cond ((= i j)
                                        (incf (svref (nth i matrix) i) (* 2 sign coefficient)))
                                       (t
                                        (incf (svref (nth i matrix) j) (* sign coefficient))
                                        (incf (svref (nth j matrix) i) (* sign coefficient)))))
                        matrix))
             (zeros (make-array variables :initial-element 0)))
        (labels ((count-step ()
                   (cond (*meter*
                          (funcall *meter*))
                         (t
                          (when (and allowed (>= steps allowed))
                            (let ((more (signal-budget-exceeded budget)))
                              (if more
                                  (incf allowed more)
                                  (return-from solve-quadratic (make-solution problem :budget)))))))
                   (incf steps))
                 (by-name (vector) (loop for name in names
                                         for i from 0
                                         collect (cons name (svref vector i))))
                 (by-row (vector factor) (loop for id in ids
                                               for i from 0
                                               collect (cons id (* factor (svref vector i)))))
                 (gradient (point)
                   (let ((gradient (copy-seq linear)))
                     (loop for row in hessian
                           for i from 0
                           do (incf (svref gradient i) (dot row point)))
                     gradient))
                 (value (point)
                   ;; 1/2 x.Hx + c.x = 1/2 (g + c) . x
                   (/ (+ (dot (gradient point) point) (dot linear point)) 2))
                 (feasible-p (point)
                   (loop for coefficients in matrix
                         for relation in relations
                         for b in right-hand-sides
                         always (let ((left (dot coefficients point)))
                                  (ecase relation
                                    (<= (<= left b))
                                    (>= (>= left b))
                                    (= (= left b)))))))
          (let ((answer
                  ;; 1. A feasible point.
                  (let ((feasible
                          (multiple-value-bind (equations signs)
                              (slack-system variables matrix relations right-hand-sides)
                            (first-basic-solution equations signs #'count-step))))
                    (cond
                      ((null feasible)
                       ;; 2. Infeasible: Farkas, as for a linear objective.
                       (let ((multipliers
                               (first-basic-solution
                                (multiplier-equations matrix right-hand-sides zeros -1)
                                (loop for relation in relations
                                      collect (ecase relation
                                                (<= :non-negative)
                                                (>= :non-positive)
                                                (= :free)))
                                #'count-step)))
                         (unless multipliers
                           (error "reference-backend: no Farkas multipliers for an infeasible problem"))
                         (make-solution problem :infeasible
                                        :multipliers (by-row multipliers 1))))
                      (t
                       ;; 3. A ray of the recession cone without curvature
                       ;; along which the linear part improves by 1?
                       (let ((ray
                               (multiple-value-bind (equations signs)
                                   (slack-system variables matrix relations
                                                 (make-list (length rows) :initial-element 0))
                                 (flet ((equation (coefficients right)
                                          (let ((equation (make-array (1+ (length signs))
                                                                      :initial-element 0)))
                                            (replace equation coefficients)
                                            (setf (svref equation (length signs)) right)
                                            equation)))
                                   (first-basic-solution
                                    (append equations
                                            (loop for row in hessian
                                                  collect (equation row 0))
                                            (list (equation linear -1)))
                                    signs #'count-step)))))
                         (if ray
                             (make-solution problem :unbounded
                                            :values (by-name feasible)
                                            :ray (by-name ray))
                             ;; 4. The best KKT point over the sets of rows
                             ;; taken as equalities.
                             (let ((equalities '())
                                   (inequalities '())
                                   (best nil))
                               (loop for coefficients in matrix
                                     for relation in relations
                                     for b in right-hand-sides
                                     do (if (eq relation '=)
                                            (push (cons coefficients b) equalities)
                                            (push (cons coefficients b) inequalities)))
                               (setf equalities (nreverse equalities)
                                     inequalities (nreverse inequalities))
                               (map-subsets
                                (lambda (chosen)
                                  (count-step)
                                  (let* ((active (append equalities chosen))
                                         (point (kkt-point hessian linear
                                                           (mapcar #'car active)
                                                           (mapcar #'cdr active)
                                                           variables)))
                                    (when (and point
                                               (feasible-p point)
                                               (or (null best) (< (value point) (value best))))
                                      (setf best point))))
                                inequalities variables)
                               (unless best
                                 (error "reference-backend: no KKT point for a bounded convex problem"))
                               ;; 5. Duals of the minimisation, with the
                               ;; gradient at the optimum as the objective.
                               (let* ((gradient (gradient best))
                                      (duals
                                        (first-basic-solution
                                         (multiplier-equations matrix right-hand-sides gradient
                                                               (dot gradient best))
                                         (loop for relation in relations
                                               collect (ecase relation
                                                         (<= :non-positive)
                                                         (>= :non-negative)
                                                         (= :free)))
                                         #'count-step)))
                                 (unless duals
                                   (error "reference-backend: no duals for an optimal answer"))
                                 (make-solution problem :optimal
                                                :values (by-name best)
                                                :duals (by-row duals sign)))))))))))
            ;; Every solve takes at least one step.
            (when (zerop steps) (count-step))
            answer))))))

;;; Integer variables (0.5.0)
;;;
;;; Every integer assignment inside the bounds is tried: the integer
;;; variables are replaced by their values in the relations and the
;;; objective, and what is left, a problem over the real variables, is
;;; answered as above. The best of those answers is the optimum. Before
;;; that the relaxation (every variable real, within its bounds) is solved
;;; once: infeasible, it gives the Farkas certificate; optimal at an integral
;;; point, it is the answer, with its duals; and its objective is the bound
;;; of an answer the budget cut short. Every integer variable must be bounded
;;; both ways.

(define-condition unbounded-integer (optimize-error)
  ((variable :initarg :variable :reader unbounded-integer-variable))
  (:report (lambda (condition stream)
             (format stream "reference-backend: the integer variable ~S is not bounded both ways"
                     (unbounded-integer-variable condition))))
  (:documentation "The reference backend enumerates integer assignments: an
integer variable without a lower or an upper bound has too many."))

(defun integer-variable-p (variable)
  (not (eq (variable-kind variable) :real)))

(defun integral-point-p (problem values)
  "True when every integer variable of PROBLEM has an integer in VALUES."
  (loop for variable in (problem-variables problem)
        always (or (not (integer-variable-p variable))
                   (integerp (rational (cdr (assoc (variable-name variable) values)))))))

(defun problem-with-variables (problem variables &optional (rewrite #'identity))
  "PROBLEM with the variable forms VARIABLES in place of its own, and its
relations and objective passed through REWRITE."
  (let ((form (problem-form problem)))
    (make-problem
     :variables variables
     :constraints (loop for constraint in (problem-constraints problem)
                        collect (if (eq (first constraint) :constraint)
                                    (list* :constraint (second constraint)
                                           (funcall rewrite (third constraint))
                                           (cdddr constraint))
                                    (funcall rewrite constraint)))
     :objective (funcall rewrite (problem-objective problem))
     :levels (getf (rest form) :levels)
     :violation (getf (rest form) :violation))))

(defun relaxation (problem)
  "PROBLEM with every integer variable real, within its bounds: the same
rows under the same ids."
  (problem-with-variables
   problem
   (loop for variable in (problem-variables problem)
         collect (if (integer-variable-p variable)
                     (list (variable-name variable)
                           :lower (variable-lower variable)
                           :upper (variable-upper variable))
                     variable))))

(defun problem-at (problem assignment)
  "PROBLEM over its real variables alone, its integer variables replaced
by their values in ASSIGNMENT, ((name . integer) ...)."
  (problem-with-variables
   problem
   (remove-if #'integer-variable-p (problem-variables problem))
   (lambda (form) (sublis assignment form))))

(defun map-assignments (function ranges)
  "Call FUNCTION with every assignment ((name . integer) ...) of RANGES,
((name lower upper) ...): the first name varies slowest, each from its
lower end up."
  (labels ((walk (ranges assignment)
             (if (null ranges)
                 (funcall function (reverse assignment))
                 (destructuring-bind (name lower upper) (first ranges)
                   (loop for value from lower to upper
                         do (walk (rest ranges) (acons name value assignment)))))))
    (walk ranges '())))

(defun solve-integer (backend problem budget)
  "The answer of the reference backend to PROBLEM, which has integer
variables."
  (let* ((names (mapcar #'variable-name (problem-variables problem)))
         (ranges (loop for variable in (problem-variables problem)
                       when (integer-variable-p variable)
                         collect (let ((lower (variable-lower variable))
                                       (upper (variable-upper variable)))
                                   (unless (and lower upper)
                                     (error 'unbounded-integer
                                            :variable (variable-name variable)))
                                   (list (variable-name variable)
                                         (ceiling lower) (floor upper)))))
         (sense (problem-objective-terms problem))
         (steps 0)
         (allowed budget)
         (bound nil)
         (best nil)
         (best-objective nil))
    (labels ((count-step ()
               ;; One budget over the relaxation and every assignment. Out of
               ;; it: the best answer so far, not proven, or none.
               (when (and allowed (>= steps allowed))
                 (let ((more (signal-budget-exceeded budget)))
                   (if more
                       (incf allowed more)
                       (return-from solve-integer
                         (if best
                             (make-solution problem :feasible :values best :bound bound)
                             (make-solution problem :budget :bound bound))))))
               (incf steps))
             (continuous (problem)
               (let ((*meter* #'count-step))
                 (backend-solve backend problem)))
             (better-p (objective)
               (and sense
                    (if (eq sense :maximize)
                        (> objective best-objective)
                        (< objective best-objective)))))
      ;; 1. The relaxation.
      (let ((root (continuous (relaxation problem))))
        (ecase (solution-status root)
          (:infeasible
           (return-from solve-integer
             (make-solution problem :infeasible
                            :multipliers (getf (rest (solution-certificate root))
                                               :multipliers))))
          (:optimal
           (setf bound (solution-objective root))
           (when (integral-point-p problem (solution-values root))
             (return-from solve-integer
               (make-solution problem :optimal
                              :values (solution-values root)
                              :duals (solution-duals root)))))
          (:unbounded)))
      ;; 2. Every assignment of the integer variables.
      (map-assignments
       (lambda (assignment)
         (let ((answer (continuous (problem-at problem assignment))))
           (flet ((everywhere (values)
                    ;; values of the real variables, with the assignment
                    (loop for name in names
                          collect (or (assoc name assignment)
                                      (assoc name values)
                                      (cons name 0)))))
             (ecase (solution-status answer)
               (:infeasible)
               (:unbounded
                (let ((certificate (rest (solution-certificate answer))))
                  (return-from solve-integer
                    (make-solution problem :unbounded
                                   :values (everywhere (getf certificate :values))
                                   :ray (getf certificate :ray)))))
               (:optimal
                (let ((objective (solution-objective answer)))
                  (when (or (null best) (better-p objective))
                    (setf best (everywhere (solution-values answer))
                          best-objective objective))))))))
       ranges)
      ;; 3. The best of them: proven by the enumeration, which is no small
      ;; certificate. Without duals MAKE-SOLUTION builds the :FEASIBLE one.
      (if best
          (make-solution problem :optimal :values best)
          (make-solution problem :infeasible)))))

(defmethod backend-solve :around ((backend reference-backend) problem &key budget)
  (cond ((member :integer (problem-requirements problem))
         (solve-integer backend problem budget))
        ;; A linear objective, or none, is answered as in 0.2.0.
        ((nth-value 3 (problem-objective-terms problem))
         (solve-quadratic problem budget))
        (t
         (call-next-method))))
