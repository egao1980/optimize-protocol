(in-package #:optimize-protocol)

;;; Convexity: is a quadratic part positive semidefinite? One symmetric
;;; elimination over rationals answers it, with no backend, no tolerance
;;; and no floats, and either way it leaves something anyone can check by
;;; one sum:
;;;
;;;   yes: the quadratic part as a sum of squares of linear forms,
;;;        sum of q.x.y = sum of d.(L.x)^2 with every d > 0;
;;;   no:  a direction along which it is negative.
;;;
;;; The squares are what SOLVE by stages holds a quadratic objective with:
;;; at every optimal point each L.x has the same value.

(defun quadratic-matrix (quadratic names sign)
  "The symmetric matrix M of SIGN times QUADRATIC over NAMES, so that the
sum of SIGN.q.x.y is x'Mx: q on the diagonal, half of q on each side of it."
  (let* ((size (length names))
         (matrix (make-array (list size size) :initial-element 0)))
    (loop for ((first . second) . coefficient) in quadratic
          for row = (position first names)
          for column = (position second names)
          do (cond ((= row column)
                    (incf (aref matrix row row) (* sign coefficient)))
                   (t
                    (incf (aref matrix row column) (* sign coefficient 1/2))
                    (incf (aref matrix column row) (* sign coefficient 1/2)))))
    matrix))

(defun curvature-squares (quadratic variables sign)
  "Whether SIGN times QUADRATIC, (((x . y) . coefficient) ...), is positive
semidefinite; SIGN is 1 or -1 and VARIABLES are the names of the problem in
declaration order. Two values.
  T and the squares ((d . terms) ...), every d > 0, with
    SIGN . sum of q.x.y = sum of d . (terms . x)^2;
  NIL and a direction ((name . d) ...), no zeros, in the order of VARIABLES,
    with SIGN . sum of q.d.d < 0.
The elimination takes a variable whose diagonal entry is positive as the
pivot and goes on with the Schur complement; a negative diagonal entry, or
an entry off a diagonal that is all zeros, gives the direction, which is
carried back through the pivots without changing its value."
  (let* ((names (remove-if-not (lambda (name)
                                 (find-if (lambda (pair)
                                            (or (eq (car pair) name)
                                                (eq (cdr pair) name)))
                                          quadratic :key #'car))
                               variables))
         (matrix (quadratic-matrix quadratic names sign))
         (active (loop for index below (length names) collect index))
         ;; ((index d (index . factor) ...) ...), the latest first: x'Mx is
         ;; d (x_index + sum of factor x_other)^2 plus the complement
         (pivots '()))
    (flet ((direction (entries)
             ;; ENTRIES, ((index . d) ...), is a direction of the complement
             ;; as it stands. Each pivot takes the value that makes its
             ;; square zero.
             (let ((vector (make-array (length names) :initial-element 0)))
               (loop for (index . d) in entries
                     do (setf (aref vector index) d))
               (loop for (index nil . factors) in pivots
                     do (setf (aref vector index)
                              (- (loop for (other . factor) in factors
                                       sum (* factor (aref vector other))))))
               (return-from curvature-squares
                 (values nil
                         (loop for name in names
                               for d across vector
                               unless (zerop d)
                                 collect (cons name d)))))))
      (loop
        (let ((negative (find-if (lambda (index)
                                   (minusp (aref matrix index index)))
                                 active))
              (positive (find-if (lambda (index)
                                   (plusp (aref matrix index index)))
                                 active)))
          (cond (negative
                 (direction (list (cons negative 1))))
                (positive
                 (let* ((d (aref matrix positive positive))
                        (others (remove positive active))
                        (factors (loop for other in others
                                       for factor = (/ (aref matrix positive other) d)
                                       unless (zerop factor)
                                         collect (cons other factor))))
                   (loop for (row . factor) in factors
                         do (dolist (column others)
                              (decf (aref matrix row column)
                                    (* factor (aref matrix positive column)))))
                   (push (list* positive d factors) pivots)
                   (setf active others)))
                (t
                 ;; Every diagonal entry left is zero. An entry m off the
                 ;; diagonal: along t e_row + e_column the value is 2 t m,
                 ;; which is -1 for t = -1 / 2m.
                 (loop for (row . columns) on active
                       do (dolist (column columns)
                            (let ((entry (aref matrix row column)))
                              (unless (zerop entry)
                                (direction (list (cons row (/ -1 (* 2 entry)))
                                                 (cons column 1)))))))
                 (return))))))
    (values t
            (loop for (index d . factors) in (reverse pivots)
                  collect (cons d
                                (cons (cons (nth index names) 1)
                                      (loop for (other . factor) in factors
                                            collect (cons (nth other names) factor))))))))
