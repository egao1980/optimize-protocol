(in-package #:optimize-protocol/tests)

;;; What a projection costs (0.6.0), in measures that are the same on every
;;; machine: the rows the elimination makes by pairing, which :BUDGET bounds,
;;; and the questions it asks through BACKEND-IMPLIED-BOUNDS. The reference
;;; backend enumerates sets of rows and is too slow for these problems, so
;;; the questions are answered by a small exact simplex method. The expected
;;; forms were recorded with optimize-backend-simplex 0.2.0 on an elimination
;;; that removed redundant rows only at its end.

(defun pivot-tableau (tableau nonbasic basic row column)
  "Exchange the basic variable of ROW with the nonbasic one of COLUMN."
  (destructuring-bind (height width) (array-dimensions tableau)
    (let ((pivot (aref tableau row column)))
      (dotimes (j width)
        (setf (aref tableau row j)
              (/ (if (= j column) 1 (aref tableau row j)) pivot)))
      (dotimes (i height)
        (let ((factor (aref tableau i column)))
          (unless (or (= i row) (zerop factor))
            (setf (aref tableau i column) 0)
            (dotimes (j width)
              (decf (aref tableau i j) (* factor (aref tableau row j)))))))
      (rotatef (svref nonbasic column) (svref basic row)))))

(defun climb-tableau (tableau nonbasic basic objective)
  "Pivot by Bland's rule until the row OBJECTIVE is at its greatest value: T,
or NIL when it has none."
  (let ((constant (length nonbasic)))
    (flet ((earliest (indices variables)
             (when indices
               (reduce (lambda (a b) (if (< (svref variables a) (svref variables b)) a b))
                       indices))))
      (loop
        (let ((column (earliest (loop for j below constant
                                      when (minusp (aref tableau objective j)) collect j)
                                nonbasic)))
          (unless column
            (return t))
          (let* ((rows (loop for i below (length basic)
                             when (plusp (aref tableau i column)) collect i))
                 (ratio (lambda (i) (/ (aref tableau i constant) (aref tableau i column))))
                 (tight (and rows (reduce #'min rows :key ratio)))
                 (row (earliest (remove tight rows :key ratio :test-not #'eql) basic)))
            (unless row
              (return nil))
            (pivot-tableau tableau nonbasic basic row column)))))))

(defun greatest-value (rows names terms)
  "Two values: the greatest value of TERMS, ((name . coefficient) ...), on
ROWS, rows as PROBLEM-ROWS gives them over the real variables NAMES, NIL when
there is none; and true when ROWS have a point."
  (let* ((rows (loop for (nil relation left right) in rows
                     unless (eq relation '>=) collect (list 1 left right)
                     unless (eq relation '<=) collect (list -1 left right)))
         (height (length rows))
         (artificial (* 2 (length names))) ; a variable is a difference of two
         (constant (1+ artificial))
         (phase (1+ height))
         (tableau (make-array (list (+ height 2) (+ artificial 2)) :initial-element 0))
         (nonbasic (coerce (loop for j to artificial collect j) 'simple-vector))
         (basic (coerce (loop for i below height collect (+ constant i)) 'simple-vector)))
    (flet ((fill-row (i sign terms)
             (loop for (name . coefficient) in terms
                   for j = (* 2 (position name names))
                   do (setf (aref tableau i j) (* sign coefficient)
                            (aref tableau i (1+ j)) (- (* sign coefficient))))))
      (loop for (sign left right) in rows
            for i from 0
            do (fill-row i sign left)
               (setf (aref tableau i artificial) -1
                     (aref tableau i constant) (* sign right)))
      (fill-row height -1 terms))
    (setf (aref tableau phase artificial) 1)
    (let ((lowest (loop with best = nil
                        for i below height
                        when (and (minusp (aref tableau i constant))
                                  (or (null best)
                                      (< (aref tableau i constant) (aref tableau best constant))))
                          do (setf best i)
                        finally (return best))))
      (when lowest
        (pivot-tableau tableau nonbasic basic lowest artificial)
        (climb-tableau tableau nonbasic basic phase)
        (when (minusp (aref tableau phase constant))
          (return-from greatest-value (values nil nil)))
        (let* ((row (position artificial basic))
               (column (and row (loop for j below constant
                                      unless (zerop (aref tableau row j)) return j))))
          (when column
            (pivot-tableau tableau nonbasic basic row column)))))
    (let ((column (position artificial nonbasic)))
      (when column
        (dotimes (i (+ height 2))
          (setf (aref tableau i column) 0))))
    (values (and (climb-tableau tableau nonbasic basic height)
                 (aref tableau height constant))
            t)))

(defclass counting-bounds-backend ()
  ((questions :initform 0 :accessor counting-bounds-backend-questions))
  (:documentation "A backend with its own BACKEND-IMPLIED-BOUNDS, which counts
its calls and never runs out of budget: only the rows of the elimination
can. It has no BACKEND-SOLVE."))

(defmethod backend-capabilities ((backend counting-bounds-backend))
  (list :linear :exact :bounds))

(defmethod backend-implied-bounds ((backend counting-bounds-backend) problem expression
                                   &key budget)
  (declare (ignore budget))
  (incf (counting-bounds-backend-questions backend))
  (let ((rows (problem-rows problem))
        (names (mapcar #'variable-name (problem-variables problem))))
    (multiple-value-bind (terms constant) (linear-form expression)
      (multiple-value-bind (upper feasible-p) (greatest-value rows names terms)
        (if feasible-p
            (let ((lower (greatest-value rows names
                                         (loop for (name . coefficient) in terms
                                               collect (cons name (- coefficient))))))
              (values (and lower (- constant lower)) (and upper (+ constant upper)) :bounds))
            (values nil nil :infeasible))))))

(deftest-parametrize the-counting-backend-is-exact
    ((seed) :rows (loop for seed from 300 below 320 collect (list seed)))
  (let* ((problem (random-problem seed))
         (names (mapcar #'variable-name (problem-variables problem)))
         (backend (make-instance 'counting-bounds-backend)))
    (dolist (expression (list* (list '+ 1 (first names) (list '* -2 (second names))) names))
      (ok (equal (multiple-value-list (implied-bounds problem expression :backend backend))
                 (multiple-value-list (implied-bounds problem expression
                                                      :backend (reference))))))))

;;; Rows multiply when nothing between two eliminations removes the rows the
;;; others imply

(defun dense-problem (variables constraints box)
  "VARIABLES variables V0, V1, ... in [-BOX, BOX] and CONSTRAINTS rows that
each mention all of them."
  (let ((names (loop for i below variables
                     collect (intern (format nil "V~D" i) :optimize-protocol/tests))))
    (make-problem
     :variables (loop for name in names
                      collect (list name :lower (- box) :upper box))
     :constraints
     (loop for r below constraints
           collect (list '<=
                         (cons '+ (loop for name in names
                                        for v from 0
                                        for c = (- (mod (+ (* r 7) (* v 13) (* r v) 3) 11) 5)
                                        collect (list '* (if (zerop c) 1 c) name)))
                         (+ 5 (mod (* r 3) 20)))))))

(deftest-parametrize a-dense-projection-stays-small
    ;; pruned only at the end these took 331, 1319, 14639 and 265 rows and
    ;; 241, 977, 13079 and 198 questions; the 8x8 one ran out of memory
    ((variables constraints box rows questions written)
     (6 6 10 80 80 ())
     (6 8 10 180 150 ())
     (7 7 10 150 150 ())
     (8 8 10 340 300 ())
     (5 9 100 130 130 (quote
                       ((<= (+ (* -110 v0) (* 95 v1)) 17061)
                        (<= (+ (* -22 v0) (* 45 v1)) 5687)
                        (<= (+ (* 14 v0) (* -17 v1)) 3062)))))
  (let ((backend (make-instance 'counting-bounds-backend)))
    ;; more than ROWS paired rows would answer :BUDGET
    (multiple-value-bind (result status)
        (project (dense-problem variables constraints box) '(v0 v1)
                 :backend backend :budget rows)
      (ok (eq status :projected))
      (ok (and result
               (equal (problem-form result)
                      (list :problem
                            :variables (list (list 'v0 :lower (- box) :upper box)
                                             (list 'v1 :lower (- box) :upper box))
                            :constraints written :objective nil)))))
    (ok (<= (counting-bounds-backend-questions backend) questions))))

;;; A backend whose answers contradict each other

(defclass contradicting-backend (own-bounds-backend)
  ()
  (:documentation "It answers the first question about bounds, and says of
every later one that the system has no point."))

(defmethod backend-implied-bounds ((backend contradicting-backend) problem expression
                                   &key budget)
  (declare (ignore problem expression budget))
  (if (own-bounds-backend-bounds-calls backend)
      (values nil nil :infeasible)
      (call-next-method)))

(deftest an-impossible-answer-is-an-optimize-error
  (let ((condition (handler-case (project (kite-problem) '(x)
                                          :backend (make-instance 'contradicting-backend))
                     (error (condition) condition))))
    (ok (typep condition 'optimize-error))
    ;; the report says what was answered
    (ok (search ":INFEASIBLE" (princ-to-string condition)))))
