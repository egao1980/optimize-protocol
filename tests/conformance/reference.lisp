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
  (:documentation "The oracle: enumerates basic solutions in exact rational
arithmetic. Capabilities (:linear :exact :duals :certificate). One budget
step per candidate basis examined."))

(defmethod backend-capabilities ((backend reference-backend))
  (list :linear :exact :duals :certificate))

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
                 (when (and allowed (>= steps allowed))
                   (let ((more (signal-budget-exceeded budget)))
                     (if more
                         (incf allowed more)
                         (return-from backend-solve (make-solution problem :budget)))))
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
