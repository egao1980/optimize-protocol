(in-package #:optimize-protocol/tests)

;;; PROJECT (0.6.0): the region of a problem projected onto some of its
;;; variables, as a canonical problem. The oracle knows no elimination:
;;;   - forms worked by hand;
;;;   - CANONICAL-VIOLATIONS reads the forms of a result against the
;;;     canonical form the brief locks;
;;;   - every row of a result holds on the original and is reached there
;;;     (one or two solves per row);
;;;   - every inequality row and bound of a result is needed, and none is an
;;;     equality in disguise (two solves per row);
;;;   - on a grid over the kept variables, a point is in the result exactly
;;;     when the original has a point there (one solve per point).
;;; All solves are public SOLVE on the reference backend.

(defun projection-form (problem variables &rest keys)
  "(form status) of PROJECT on the reference backend; the form is NIL when
there is no result."
  (multiple-value-bind (result status)
      (apply #'project problem variables :backend (reference) keys)
    (list (and result (problem-form result)) status)))

(defun projected (variables constraints)
  "What PROJECTION-FORM returns for a projection with these forms."
  (list (list :problem :variables variables :constraints constraints :objective nil)
        :projected))

(defun empty-projection (variables)
  "What PROJECTION-FORM returns for an empty region over VARIABLES."
  (list (list :problem :variables variables :constraints '((<= 0 -1)) :objective nil)
        :infeasible))

;;; The canonical form, read from the forms

(defun written-bound (variable key)
  (and (consp variable) (getf (rest variable) key)))

(defun vector-before-p (a b)
  "True when the list of numbers A comes strictly before B, compared
element by element from the first."
  (loop for x in a
        for y in b
        do (cond ((< x y) (return t))
                 ((> x y) (return nil)))
        finally (return nil)))

(defun canonical-violations (result)
  "What keeps RESULT from the canonical form of PROJECT, as keywords; NIL
when nothing does. It reads forms only and solves nothing, so it does not
see a redundant row or an equality written as two inequalities:
EXPECT-FACETS does."
  (let* ((violations '())
         (variables (problem-variables result))
         (names (mapcar #'variable-name variables))
         (constraints (problem-constraints result))
         (well-formed t))
    (flet ((flag (keyword) (pushnew keyword violations))
           (index (name) (position name names)))
      ;; variables and constraints, nothing else
      (unless (and (null (problem-objective result))
                   (null (problem-soft-rows result))
                   (equal (problem-form result)
                          (list :problem :variables variables :constraints constraints
                                         :objective nil)))
        (flag :more-than-rows))
      ;; a variable: its name, or (name :lower L :upper U :kind K) with the
      ;; keys it needs, in that order; a kind only when it is not :real
      (dolist (variable variables)
        (unless (or (symbolp variable)
                    (and (consp variable)
                         (rest variable)
                         (evenp (length (rest variable)))
                         (let ((keys (loop for (key) on (rest variable) by #'cddr
                                           collect key)))
                           (and (equal keys (remove-if-not (lambda (key) (member key keys))
                                                           '(:lower :upper :kind)))
                                (rationalp (getf (rest variable) :lower 0))
                                (rationalp (getf (rest variable) :upper 0))
                                (member (getf (rest variable) :kind :integer)
                                        '(:integer :boolean))))))
          (flag :variable-form))
        (let ((lower (written-bound variable :lower))
              (upper (written-bound variable :upper)))
          (when (and (rationalp lower) (rationalp upper) (> lower upper))
            (flag :crossed-bounds))))
      ;; a constraint: a bare (= sum rhs) or (<= sum rhs), the sum written
      ;; (+ (* c v) (* c v) ...) with two terms or more, none zero
      (dolist (constraint constraints)
        (unless (and (consp constraint)
                     (member (first constraint) '(= <=))
                     (= (length constraint) 3)
                     (rationalp (third constraint))
                     (consp (second constraint))
                     (eq (first (second constraint)) '+)
                     (>= (length (rest (second constraint))) 2)
                     (every (lambda (term)
                              (and (consp term)
                                   (= (length term) 3)
                                   (eq (first term) '*)
                                   (rationalp (second term))
                                   (not (zerop (second term)))
                                   (index (third term))))
                            (rest (second constraint))))
          (setf well-formed nil)
          (flag :constraint-form)))
      (when well-formed
        (let* ((rows (loop for (relation sum rhs) in constraints
                           collect (list relation
                                         (loop for (nil coefficient name) in (rest sum)
                                               collect (cons name coefficient))
                                         rhs)))
               (equalities (remove '= rows :key #'first :test-not #'eq))
               (inequalities (remove '<= rows :key #'first :test-not #'eq))
               (pivots (loop for (nil terms) in equalities collect (car (first terms)))))
          ;; terms in declaration order
          (loop for (nil terms) in rows
                unless (apply #'< (mapcar (lambda (term) (index (car term))) terms))
                  do (flag :term-order))
          ;; the equalities first
          (unless (equal rows (append equalities inequalities))
            (flag :equalities-first))
          ;; the equalities in reduced row echelon form: the pivot is the
          ;; earliest variable of the row, its coefficient is 1, the pivots
          ;; go down the declaration order, a pivot is in no other row and
          ;; has no bound written
          (loop for (nil terms) in equalities
                unless (= 1 (cdr (first terms)))
                  do (flag :pivot-not-one))
          (unless (apply #'< -1 (mapcar #'index pivots))
            (flag :pivot-order))
          (dolist (pivot pivots)
            (unless (= 1 (loop for (nil terms) in rows count (assoc pivot terms)))
              (flag :pivot-in-another-row))
            (let ((variable (nth (index pivot) variables)))
              (when (or (written-bound variable :lower) (written-bound variable :upper))
                (flag :pivot-bounded))))
          ;; the inequalities: coprime integers, the right-hand side
          ;; included, in ascending order of their coefficient vectors
          (loop for (nil terms rhs) in inequalities
                unless (and (every #'integerp (cons rhs (mapcar #'cdr terms)))
                            (= 1 (apply #'gcd rhs (mapcar #'cdr terms))))
                  do (flag :not-coprime))
          (loop for (a b) on (loop for (nil terms) in inequalities
                                   collect (mapcar (lambda (name)
                                                     (or (cdr (assoc name terms)) 0))
                                                   names))
                while b
                unless (vector-before-p a b)
                  do (flag :inequality-order))
          ;; a fixed variable is in no row
          (dolist (variable variables)
            (let ((lower (written-bound variable :lower))
                  (upper (written-bound variable :upper)))
              (when (and lower upper (= lower upper)
                         (loop for (nil terms) in rows
                                 thereis (assoc (variable-name variable) terms)))
                (flag :fixed-variable-in-a-row))))))
      (reverse violations))))

;;; The oracle by solving

(defun expect-rows-of-the-original (problem result)
  "Every row of RESULT holds on the region of PROBLEM, and is reached
there: the greatest value of the left side of a <= row is its right side."
  (let ((twin (real-twin problem)))
    (loop for (nil relation terms rhs) in (problem-rows (real-twin result))
          do (ecase relation
               (<= (ok (eql (optimum twin :maximize terms) rhs)))
               (>= (ok (eql (optimum twin :minimize terms) rhs)))
               (= (ok (and (eql (optimum twin :maximize terms) rhs)
                           (eql (optimum twin :minimize terms) rhs))))))))

(defun expect-facets (result)
  "Every inequality row and every bound of RESULT is needed (without it the
left side passes the right side) and is no equality in disguise (the left
side leaves the right side somewhere). The two bounds of a fixed variable
are its equality and are not looked at."
  (let* ((twin (real-twin result))
         (rows (problem-rows twin))
         (ids (mapcar #'first rows)))
    (loop for (id relation terms rhs) in rows
          for fixed = (and (consp id)
                           (let ((variable (find (second id) (problem-variables twin)
                                                 :key #'variable-name)))
                             (eql (variable-lower variable) (variable-upper variable))))
          unless (or (eq relation '=) fixed)
            do (let* ((sense (if (eq relation '<=) :maximize :minimize))
                      (without (optimum (restrict-problem twin (remove id ids :test #'equal))
                                        sense terms))
                      (far (optimum twin (if (eq sense :maximize) :minimize :maximize) terms)))
                 (ok (or (eq without :unbounded)
                         (if (eq sense :maximize) (> without rhs) (< without rhs))))
                 (ok (or (eq far :unbounded) (/= far rhs)))))))

(defun grid-points (names values)
  (if (null names)
      (list '())
      (loop for value in values
            append (loop for point in (grid-points (rest names) values)
                         collect (acons (first names) value point)))))

(defun expect-grid (problem result
                    &optional (values '(-2 -1 -1/2 0 1/3 1/2 1 3/2 2 5/2 3 4 5 6 7)))
  "On the grid of VALUES over the variables of RESULT: a point satisfies
RESULT exactly when PROBLEM has a point with those values."
  (let ((twin (real-twin problem))
        (names (mapcar #'variable-name (problem-variables result))))
    (ok (loop for point in (grid-points names values)
              always (eq (and (problem-satisfied-p result point) t)
                         (feasible-at-p twin point))))))

(defun kept-in-order (problem variables)
  (remove-if-not (lambda (name) (member name variables))
                 (mapcar #'variable-name (problem-variables problem))))

(defun expect-projection (problem variables
                          &key (grid '(-2 -1 -1/2 0 1/3 1/2 1 3/2 2 5/2 3 4 5 6 7)))
  "PROJECT of PROBLEM, which has a point and no Boolean variable, onto
VARIABLES is :PROJECTED, canonical, and its region is the projection."
  (multiple-value-bind (result status) (project problem variables :backend (reference))
    (ok (eq status :projected))
    (ok (equal (mapcar #'variable-name (problem-variables result))
               (kept-in-order problem variables)))
    (ok (equal (canonical-violations result) '()))
    (expect-rows-of-the-original problem result)
    (expect-facets result)
    (when (and grid (<= 1 (length variables) 2))
      (expect-grid problem result grid))
    result))

;;; Fixed problems, with the projections worked by hand

(defun tent-problem ()
  "a: z <= x, b: z <= y, c: x + y + z <= 6, z >= 0. There is a z for (x y)
exactly when 0 <= min(x, y, 6 - x - y): the triangle x >= 0, y >= 0,
x + y <= 6. There are x and y for z exactly when 3z <= 6. There is a y for
(x z) exactly when z <= 6 - x - z, with z >= 0 and z <= x."
  (make-problem :variables '(x y (z :lower 0))
                :constraints '((:constraint a (<= z x))
                               (:constraint b (<= z y))
                               (:constraint c (<= (+ x y z) 6)))))

(defun shadow-problem ()
  "l1: z >= x, l2: z >= y, u1: z <= 4, u2: z <= x + y, far: x + y <= 10.
Eliminating z pairs the two lower rows with the two upper ones: x <= 4,
y <= 4, x <= x + y (y >= 0), y <= x + y (x >= 0). On that square x + y is
at most 8, so far is redundant."
  (make-problem :variables '(x y z)
                :constraints '((:constraint l1 (>= z x))
                               (:constraint l2 (>= z y))
                               (:constraint u1 (<= z 4))
                               (:constraint u2 (<= z (+ x y)))
                               (:constraint far (<= (+ x y) 10)))))

(defun slanted-problem ()
  "A band -1/4 <= x - y <= 1/2 cut by x/2 + y/3 <= 1 and 4x + 6y >= 2: a
quadrilateral, every row a facet. In coprime integers, written <=:
  x/2 + y/3 <= 1     3x + 2y <= 6
  4x + 6y >= 2      -2x - 3y <= -1
  x - y <= 1/2       2x - 2y <= 1
  x - y >= -1/4     -4x + 4y <= 1
and in ascending order of (coefficient of x, coefficient of y):
(-4 4), (-2 -3), (2 -2), (3 2)."
  (make-problem :variables '(x y)
                :constraints '((<= (+ (/ x 2) (/ y 3)) 1)
                               (>= (+ (* 4 x) (* 6 y)) 2)
                               (<= (- x y) 1/2)
                               (>= (- x y) -0.25d0))))

(defun ladder-problem (lowers uppers)
  "LOWERS variables L1, L2, ... each <= x and UPPERS variables U1, U2, ...
each >= x. Eliminating x pairs every lower row with every upper row:
LOWERS times UPPERS rows Li <= Uj, none of them redundant."
  (let ((lower-names (loop for i from 1 to lowers
                           collect (intern (format nil "L~D" i) :optimize-protocol/tests)))
        (upper-names (loop for i from 1 to uppers
                           collect (intern (format nil "U~D" i) :optimize-protocol/tests))))
    (make-problem :variables (append lower-names '(x) upper-names)
                  :constraints (append (loop for name in lower-names
                                             collect (list '<= name 'x))
                                       (loop for name in upper-names
                                             collect (list '<= 'x name))))))

(deftest-parametrize projections-of-the-kite
    ((variables expected-variables expected-constraints)
     :rows '(((x) ((x :lower 0 :upper 3)) ())
             ((y) ((y :lower 0 :upper 4)) ())
             ;; keeping everything is the canonical form of the region:
             ;; x - y <= 2 before x + y <= 4, by the coefficient of y
             ((x y) ((x :lower 0) (y :lower 0))
              ((<= (+ (* 1 x) (* -1 y)) 2) (<= (+ (* 1 x) (* 1 y)) 4)))
             ;; the order of the argument plays no part: declaration order
             ((y x) ((x :lower 0) (y :lower 0))
              ((<= (+ (* 1 x) (* -1 y)) 2) (<= (+ (* 1 x) (* 1 y)) 4)))
             ;; eliminating everything: a region with a point has the
             ;; problem with no variable and no row
             (() () ())))
  (ok (equal (projection-form (kite-problem) variables)
             (projected expected-variables expected-constraints))))

(deftest-parametrize projections-of-the-tent
    ((variables expected-variables expected-constraints)
     :rows '(((x y) ((x :lower 0) (y :lower 0)) ((<= (+ (* 1 x) (* 1 y)) 6)))
             ((x) ((x :lower 0 :upper 6)) ())
             ((z) ((z :lower 0 :upper 2)) ())
             ;; x >= 0 follows from z >= 0 and z <= x: it is no facet, so x
             ;; has no bound. (-1 1) comes before (1 2).
             ((x z) (x (z :lower 0))
              ((<= (+ (* -1 x) (* 1 z)) 0) (<= (+ (* 1 x) (* 2 z)) 6)))
             ((x y z) (x y (z :lower 0))
              ((<= (+ (* -1 x) (* 1 z)) 0)
               (<= (+ (* -1 y) (* 1 z)) 0)
               (<= (+ (* 1 x) (* 1 y) (* 1 z)) 6)))))
  (ok (equal (projection-form (tent-problem) variables)
             (projected expected-variables expected-constraints))))

(deftest redundant-rows-are-not-in-a-projection
  ;; four rows from the pairs, all single-variable: they are bounds; far
  ;; is redundant and gone
  (ok (equal (projection-form (shadow-problem) '(x y))
             (projected '((x :lower 0 :upper 4) (y :lower 0 :upper 4)) '())))
  ;; x alone: there are y and z for every x in [0, 4]
  (ok (equal (projection-form (shadow-problem) '(x))
             (projected '((x :lower 0 :upper 4)) '())))
  ;; z alone: z >= x >= 0 and z <= 4
  (ok (equal (projection-form (shadow-problem) '(z))
             (projected '((z :lower 0 :upper 4)) '()))))

(deftest inequalities-are-coprime-integers-in-order
  (ok (equal (projection-form (slanted-problem) '(x y))
             (projected '(x y)
                        '((<= (+ (* -4 x) (* 4 y)) 1)
                          (<= (+ (* -2 x) (* -3 y)) -1)
                          (<= (+ (* 2 x) (* -2 y)) 1)
                          (<= (+ (* 3 x) (* 2 y)) 6)))))
  ;; the right-hand side is scaled with the coefficients
  (ok (equal (projection-form (make-problem :variables '(x y)
                                            :constraints '((<= (+ x y) 1/2)))
                              '(x y))
             (projected '(x y) '((<= (+ (* 2 x) (* 2 y)) 1)))))
  (ok (equal (projection-form (make-problem :variables '(x y)
                                            :constraints '((>= (+ (* 6 x) (* 9 y)) 0)))
                              '(x y))
             (projected '(x y) '((<= (+ (* -2 x) (* -3 y)) 0))))))

(deftest-parametrize projections-with-exact-thirds
    ((variables expected-variables expected-constraints)
     :rows '(;; the line x = 2y is the affine hull: x is its pivot, with the
             ;; coefficient 1, and what is left is the range of y
             ((x y) (x (y :lower 0 :upper 1/3)) ((= (+ (* 1 x) (* -2 y)) 0)))
             ((x) ((x :lower 0 :upper 2/3)) ())
             ((y) ((y :lower 0 :upper 1/3)) ())))
  (ok (equal (projection-form (thirds-problem) variables)
             (projected expected-variables expected-constraints))))

;;; The affine hull

(deftest two-opposite-inequalities-are-an-equality
  (let ((problem (make-problem :variables '((x :lower 0) (y :lower 0))
                               :constraints '((<= (+ x y) 2) (>= (+ x y) 2)))))
    ;; x + y = 2 with the pivot x; then 0 <= y, and x >= 0 reads y <= 2
    (ok (equal (projection-form problem '(x y))
               (projected '(x (y :lower 0 :upper 2)) '((= (+ (* 1 x) (* 1 y)) 2)))))
    (ok (equal (projection-form problem '(x)) (projected '((x :lower 0 :upper 2)) '())))))

(deftest a-cycle-of-inequalities-is-two-equalities
  ;; x <= y <= z <= x: the line x = y = z. In reduced row echelon form
  ;; over (x y z): x - z = 0, y - z = 0.
  (let ((problem (make-problem :variables '(x y z)
                               :constraints '((<= x y) (<= y z) (<= z x)))))
    (ok (equal (projection-form problem '(x y z))
               (projected '(x y z) '((= (+ (* 1 x) (* -1 z)) 0)
                                     (= (+ (* 1 y) (* -1 z)) 0)))))
    ;; without z: x <= y is a row, y <= x comes from the pair through z
    (ok (equal (projection-form problem '(x y))
               (projected '(x y) '((= (+ (* 1 x) (* -1 y)) 0)))))
    (ok (equal (projection-form problem '(y z))
               (projected '(y z) '((= (+ (* 1 y) (* -1 z)) 0)))))
    (ok (equal (projection-form problem '(z)) (projected '(z) '())))))

(deftest an-equality-nobody-wrote
  ;; x >= 1/2, y >= 1/2 and x + y <= 1 leave the one point (1/2 1/2)
  (let ((problem (make-problem :variables '((x :lower 1/2) (y :lower 1/2))
                               :constraints '((<= (+ x y) 1)))))
    (ok (equal (projection-form problem '(x y))
               (projected '((x :lower 1/2 :upper 1/2) (y :lower 1/2 :upper 1/2)) '())))
    (ok (equal (projection-form problem '(y))
               (projected '((y :lower 1/2 :upper 1/2)) '())))))

(deftest equalities-are-in-reduced-row-echelon-form
  ;; 2x + 2y + 2z = 6 and x - y = 1, w free. Pivots x and y:
  ;; x + z/2 = 2 and y + z/2 = 1.
  (let ((problem (make-problem :variables '(x y z w)
                               :constraints '((= (+ (* 2 x) (* 2 y) (* 2 z)) 6)
                                              (= (- x y) 1)))))
    (ok (equal (projection-form problem '(x y z w))
               (projected '(x y z w) '((= (+ (* 1 x) (* 1/2 z)) 2)
                                       (= (+ (* 1 y) (* 1/2 z)) 1)))))
    ;; without x: y + z/2 = 1 is what is left
    (ok (equal (projection-form problem '(y z))
               (projected '(y z) '((= (+ (* 1 y) (* 1/2 z)) 1)))))
    ;; without z: x - y = 1
    (ok (equal (projection-form problem '(x y))
               (projected '(x y) '((= (+ (* 1 x) (* -1 y)) 1)))))))

(deftest inequalities-are-written-without-the-pivots
  ;; x + y = 4 and x <= 3, x >= 1: the pivot is x, so the range is said of
  ;; y: 1 <= 4 - y <= 3
  (let ((problem (make-problem :variables '((x :lower 1 :upper 3) y)
                               :constraints '((= (+ x y) 4)))))
    (ok (equal (projection-form problem '(x y))
               (projected '(x (y :lower 1 :upper 3)) '((= (+ (* 1 x) (* 1 y)) 4)))))))

(deftest fixed-variables-are-bounds
  ;; x + y = 3 and x - y = 1: the point (2 1)
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((= (+ x y) 3) (= (- x y) 1)))))
    (ok (equal (projection-form problem '(x y))
               (projected '((x :lower 2 :upper 2) (y :lower 1 :upper 1)) '())))
    (ok (equal (projection-form problem '(y)) (projected '((y :lower 1 :upper 1)) '()))))
  ;; 2x = 4 fixes x; x + y <= 5 is then y <= 3, and a fixed variable is in
  ;; no row
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((= (* 2 x) 4) (<= (+ x y) 5)))))
    (ok (equal (projection-form problem '(x y))
               (projected '((x :lower 2 :upper 2) (y :upper 3)) '())))))

(deftest variables-in-no-row
  (let ((problem (make-problem :variables '(x w (y :lower 0))
                               :constraints '((<= (+ x y) 1)))))
    ;; kept: a free variable, its name alone
    (ok (equal (projection-form problem '(x w)) (projected '((x :upper 1) w) '())))
    (ok (equal (projection-form problem '(w)) (projected '(w) '())))
    ;; eliminated: nothing changes
    (ok (equal (projection-form problem '(x y))
               (projected '(x (y :lower 0)) '((<= (+ (* 1 x) (* 1 y)) 1)))))))

(deftest-parametrize projections-of-an-unbounded-region
    ((variables expected-variables expected-constraints)
     :rows '(((x) ((x :lower 0)) ())
             ((y) ((y :lower 0)) ())
             ((x y) ((x :lower 0) (y :lower 0)) ((<= (+ (* 1 x) (* -1 y)) 1)))))
  (ok (equal (projection-form (wedge-problem) variables)
             (projected expected-variables expected-constraints))))

;;; An empty region: one canonical empty problem

(deftest-parametrize projections-of-an-empty-region
    ((variables)
     :rows '(((x)) ((y)) ((x y)) ((y x)) (())))
  (ok (equal (projection-form (crossed-problem) variables)
             (empty-projection (kept-in-order (crossed-problem) variables)))))

(deftest every-empty-region-has-the-same-projection
  (dolist (problem (list (crossed-problem)
                         (make-problem :variables '((x :lower 2 :upper 1) y))
                         (make-problem :variables '(x y) :constraints '((<= 1 0)))
                         (make-problem :variables '((x :lower 0) (y :lower 0))
                                       :constraints '((<= (+ x y) -1)))))
    (ok (equal (projection-form problem '(x y)) (empty-projection '(x y))))
    (ok (equal (projection-form problem '(y)) (empty-projection '(y)))))
  ;; the kinds are kept, the bounds are not
  (let ((problem (make-problem :variables '((n :kind :integer :lower 0 :upper 3)
                                            (b :kind :boolean)
                                            y)
                               :constraints '((>= n 5)))))
    (ok (equal (projection-form problem '(n b y))
               (empty-projection '((n :kind :integer) (b :kind :boolean) y))))
    (ok (equal (projection-form problem '(b)) (empty-projection '((b :kind :boolean)))))))

;;; Integer variables: the projection of the relaxation, the kinds kept

(deftest-parametrize projections-are-those-of-the-relaxation
    ((variables expected-variables)
     :rows '(;; over the integers n is 0 or 1 and b is 1; the region says
             ;; [0, 3/2] and [1/3, 1]
             ((n) ((n :lower 0 :upper 3/2 :kind :integer)))
             ((b) ((b :lower 1/3 :upper 1 :kind :boolean)))
             ((n b) ((n :lower 0 :upper 3/2 :kind :integer)
                     (b :lower 1/3 :upper 1 :kind :boolean)))))
  (ok (equal (projection-form (halves-problem) variables)
             (projected expected-variables '()))))

(deftest kinds-of-pivots-and-of-free-variables
  ;; n = 2y with 0 <= y <= 1: n is the pivot and has no bound written
  (ok (equal (projection-form (make-problem :variables '((n :kind :integer) (y :lower 0 :upper 1))
                                            :constraints '((= n (* 2 y))))
                              '(n y))
             (projected '((n :kind :integer) (y :lower 0 :upper 1))
                        '((= (+ (* 1 n) (* -2 y)) 0)))))
  ;; b = y with b a Boolean: the pivot keeps its kind, and its range is
  ;; said of y
  (ok (equal (projection-form (make-problem :variables '((b :kind :boolean) y)
                                            :constraints '((= b y)))
                              '(b y))
             (projected '((b :kind :boolean) (y :lower 0 :upper 1))
                        '((= (+ (* 1 b) (* -1 y)) 0)))))
  ;; an eliminated integer variable is eliminated as a real one: there is
  ;; a real n in [0, 3] with 2n = y for every y in [0, 6], odd ones too
  (ok (equal (projection-form (make-problem :variables '((n :kind :integer :lower 0 :upper 3) y)
                                            :constraints '((= (* 2 n) y)))
                              '(y))
             (projected '((y :lower 0 :upper 6)) '()))))

(deftest projections-ignore-soft-rows-and-the-objective
  (ok (equal (projection-form (kite-problem :soft t) '(x))
             (projected '((x :lower 0 :upper 3)) '())))
  (ok (equal (projection-form (kite-problem :soft t) '(x y))
             (projection-form (kite-problem) '(x y)))))

;;; Canonical: one projection, one problem

(defun triangle-variants ()
  "Problems over x then y, and more variables after them, whose projection
onto (x y) is the triangle x >= 0, y >= 0, x + y <= 6."
  (list (tent-problem)
        ;; said directly, scaled
        (make-problem :variables '((x :lower 0) y)
                      :constraints '((<= (+ (* 2 x) (* 2 y)) 12) (>= (* 3 y) 0)))
        ;; in another order, twice, with redundant rows
        (make-problem :variables '(x y)
                      :constraints '((>= y 0) (<= (+ y x) 6) (<= (+ x y) 6) (>= x 0)
                                     (<= (+ x y) 8) (<= x 6) (>= (+ x y) -1)
                                     (<= (* 1/2 x) 7) (<= (+ x (* 2 y)) 12)))
        ;; with floats
        (make-problem :variables '((x :lower 0.0d0) (y :lower 0))
                      :constraints '((<= (+ (* 0.5d0 x) (* 0.5d0 y)) 3)))
        ;; with names, a soft row and an objective
        (make-problem :variables '((x :lower 0) (y :lower 0))
                      :constraints '((:constraint cap (<= (+ x y) 6))
                                     (:constraint wish (= y 100) :strength :strong))
                      :objective '(:minimize x))
        ;; through two more variables: u is x + y, v is under both
        (make-problem :variables '(x y u (v :lower 0))
                      :constraints '((= u (+ x y)) (<= u 6) (<= v x) (<= v y)))
        ;; as an intersection of two half-planes more than needed
        (make-problem :variables '(x y s)
                      :constraints '((= s (- 6 x y)) (>= s 0) (>= x 0) (>= y 0)
                                     (<= (- x y) 6) (<= (- y x) 6)))))

(deftest problems-with-one-projection-give-one-problem
  (let ((expected (projected '((x :lower 0) (y :lower 0)) '((<= (+ (* 1 x) (* 1 y)) 6))))
        (rows '((0 <= ((x . 1) (y . 1)) 6)
                ((:lower x) >= ((x . 1)) 0)
                ((:lower y) >= ((y . 1)) 0))))
    (dolist (problem (triangle-variants))
      (ok (equal (projection-form problem '(x y)) expected))
      ;; PROBLEM-ROWS of the results are EQUAL: what a consumer compares
      (ok (equal (problem-rows (project problem '(x y) :backend (reference))) rows)))))

(deftest the-declaration-order-is-part-of-the-canonical-form
  ;; the same triangle with y declared first is another problem
  (ok (equal (projection-form (make-problem :variables '(y x)
                                            :constraints '((>= y 0) (>= x 0) (<= (+ x y) 6)))
                              '(x y))
             (projected '((y :lower 0) (x :lower 0)) '((<= (+ (* 1 y) (* 1 x)) 6))))))

(defun fixed-problems ()
  (list (kite-problem) (kite-problem :soft t) (thirds-problem) (wedge-problem)
        (tent-problem) (shadow-problem) (slanted-problem) (halves-problem)
        (crossed-problem) (ladder-problem 2 2)))

(deftest projecting-a-projection-onto-its-own-variables-changes-nothing
  (dolist (problem (fixed-problems))
    (let* ((names (mapcar #'variable-name (problem-variables problem)))
           (result (project problem names :backend (reference))))
      (ok (equal (projection-form result names)
                 (list (problem-form result)
                       (if (equal (problem-constraints result) '((<= 0 -1)))
                           :infeasible
                           :projected)))))))

(deftest projecting-in-two-steps-is-projecting-in-one
  (dolist (problem (list (tent-problem) (shadow-problem)))
    (let ((step (project problem '(x y) :backend (reference))))
      (ok (equal (projection-form step '(x)) (projection-form problem '(x))))
      (ok (equal (projection-form step '(y)) (projection-form problem '(y)))))))

;;; The oracle on the fixed problems: nothing here is a form worked by hand

(deftest-parametrize the-fixed-projections-are-projections
    ((name variables)
     :rows '((kite (x)) (kite (y)) (kite (x y))
             (thirds (x)) (thirds (x y))
             (wedge (x)) (wedge (x y))
             (tent (x)) (tent (z)) (tent (x y)) (tent (x z)) (tent (y z)) (tent (x y z))
             (shadow (x)) (shadow (z)) (shadow (x y)) (shadow (x z)) (shadow (x y z))
             (slanted (x)) (slanted (y)) (slanted (x y))
             (ladder (l1 u1)) (ladder (l1 l2 u1 u2))))
  (expect-projection (ecase name
                       (kite (kite-problem))
                       (thirds (thirds-problem))
                       (wedge (wedge-problem))
                       (tent (tent-problem))
                       (shadow (shadow-problem))
                       (slanted (slanted-problem))
                       (ladder (ladder-problem 2 2)))
                     variables))

;;; The budget. Each row the elimination makes by pairing counts one step,
;;; in one count over the operation; a substitution through an equality
;;; counts nothing. On UNLIMITED-BACKEND no solve ever runs out, so every
;;; report is the protocol's own.

(defun ladder-projection (lowers uppers budget allowance)
  "Two values: (form status) of the ladder projected onto everything but
x under BUDGET on the unlimited backend, and the budgets reported."
  (let* ((problem (ladder-problem lowers uppers))
         (kept (remove 'x (mapcar #'variable-name (problem-variables problem)))))
    (multiple-value-bind (values reported)
        (budget-reports (lambda ()
                          (multiple-value-bind (result status)
                              (project problem kept
                                       :backend (make-instance 'unlimited-backend)
                                       :budget budget)
                            (list (and result (problem-form result)) status)))
                        allowance)
      (values (first values) reported))))

(deftest the-ladder-without-a-budget
  ;; over (l1 l2 u1 u2) the four rows li - uj <= 0, in ascending order of
  ;; their coefficient vectors: (0 1 -1 0), (0 1 0 -1), (1 0 -1 0), (1 0 0 -1)
  (ok (equal (ladder-projection 2 2 nil nil)
             (projected '(l1 l2 u1 u2)
                        '((<= (+ (* 1 l2) (* -1 u1)) 0)
                          (<= (+ (* 1 l2) (* -1 u2)) 0)
                          (<= (+ (* 1 l1) (* -1 u1)) 0)
                          (<= (+ (* 1 l1) (* -1 u2)) 0))))))

(deftest-parametrize the-elimination-counts-the-rows-it-makes
    ((lowers uppers) :rows '((1 1) (2 1) (2 2) (3 2) (2 3)))
  (let ((rows (* lowers uppers))
        (unlimited (ladder-projection lowers uppers nil nil)))
    (ok (eq (second unlimited) :projected))
    ;; a budget of as many rows as the pairs is enough
    (multiple-value-bind (answer reported) (ladder-projection lowers uppers rows nil)
      (ok (equal answer unlimited))
      (ok (null reported)))
    ;; one less runs out, once, before the last row: unhandled, :BUDGET
    (multiple-value-bind (answer reported) (ladder-projection lowers uppers (1- rows) nil)
      (ok (equal answer '(nil :budget)))
      (ok (equal reported (list (1- rows)))))
    ;; STORE-VALUE with one more row goes on to the same answer
    (multiple-value-bind (answer reported) (ladder-projection lowers uppers (1- rows) 1)
      (ok (equal answer unlimited))
      (ok (equal reported (list (1- rows)))))
    ;; from 0, one row at a time: a report per row, each with the budget
    (multiple-value-bind (answer reported) (ladder-projection lowers uppers 0 1)
      (ok (equal answer unlimited))
      (ok (equal reported (make-list rows :initial-element 0))))))

(deftest what-the-elimination-does-not-count
  (flet ((reports (problem variables)
           (nth-value 1 (budget-reports
                         (lambda ()
                           (project problem variables
                                    :backend (make-instance 'unlimited-backend)
                                    :budget 0))
                         nil))))
    ;; a variable taken out through an equality
    (ok (null (reports (make-problem :variables '(x y z)
                                     :constraints '((= z (+ x y)) (<= z 5) (>= x 0) (>= y 0)))
                       '(x y))))
    ;; a variable bounded on one side only: no pair
    (ok (null (reports (make-problem :variables '(x y) :constraints '((<= x y) (>= x 0)))
                       '(x))))
    ;; nothing to eliminate
    (ok (null (reports (kite-problem) '(x y))))
    ;; an empty region
    (ok (null (reports (crossed-problem) '(y))))))

;;; What is refused

(deftest-parametrize variables-that-are-refused
    ((variables form)
     :rows '(;; not a variable of the problem
             ((q) q)
             ((x q) q)
             ((x y z) z)
             ;; twice
             ((x x) x)
             ((y x y) y)
             ;; not a name
             ((1) 1)
             (("x") "x")
             (((x :lower 0)) (x :lower 0))
             ;; not a list of names
             (x x)
             ((x . y) (x . y))))
  (let ((condition (syntax-error-from
                    (lambda () (project (kite-problem) variables :backend (reference))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (and condition (equal (optimize-syntax-error-form condition) form)))))

(deftest project-reads-the-variables-before-it-looks-for-a-backend
  (ok (signals (let ((*optimize-backend* nil))
                 (setf *region-sink* (project (kite-problem) '(q))))
          'optimize-syntax-error)))

;;; The backend side

(defun mixed-kinds-problem ()
  "The halves problem with a real y <= n: n is in [0, 3/2], b in [1/3, 1]."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 3) (b :kind :boolean) y)
                :constraints '((:constraint r (<= (* 2 n) 3))
                               (:constraint g (>= (* 3 b) 1))
                               (:constraint under (<= y n)))))

(deftest a-backend-s-own-project-method-is-used
  (let ((backend (make-instance 'own-project-backend))
        (problem (mixed-kinds-problem)))
    (multiple-value-bind (result status) (project problem '(b n) :backend backend :budget 11)
      (ok (eq status :projected))
      ;; the backend answered about a region of real variables; the kinds
      ;; are given back by PROJECT
      (ok (equal (problem-form result)
                 (first (projected '((n :lower 0 :upper 3/2 :kind :integer)
                                     (b :lower 1/3 :upper 1 :kind :boolean))
                                   '())))))
    (let ((calls (own-project-backend-project-calls backend)))
      (ok (= (length calls) 1))
      (destructuring-bind (region variables budget) (first calls)
        ;; it is given the region, the names in declaration order, the budget
        (ok (equal (problem-rows region) (problem-rows problem)))
        (ok (null (problem-integer-variables region)))
        (ok (equal variables '(n b)))
        (ok (eql budget 11))))
    (ok (null (recording-backend-calls backend)))))

(deftest an-empty-region-from-a-backend-s-own-method
  ;; whatever problem the backend returns with :INFEASIBLE, the answer is
  ;; the canonical empty problem over the kept variables, with their kinds
  (let ((backend (make-instance 'own-project-backend))
        (problem (make-problem :variables '((n :kind :integer :lower 0 :upper 3) y)
                               :constraints '((>= n 5)))))
    (multiple-value-bind (result status) (project problem '(n y) :backend backend)
      (ok (eq status :infeasible))
      (ok (equal (problem-form result)
                 (first (empty-projection '((n :kind :integer) y))))))))

(deftest the-default-projection-asks-backend-implied-bounds-only
  ;; so a backend with its own bounds method serves every solve of the
  ;; elimination, and its BACKEND-SOLVE is never asked
  (let ((backend (make-instance 'own-bounds-backend)))
    (ok (equal (multiple-value-bind (result status)
                   (project (shadow-problem) '(x y) :backend backend)
                 (list (and result (problem-form result)) status))
               (projected '((x :lower 0 :upper 4) (y :lower 0 :upper 4)) '())))
    (ok (plusp (length (own-bounds-backend-bounds-calls backend))))
    (ok (null (recording-backend-calls backend)))
    ;; each call is about real variables
    (ok (every (lambda (call) (null (problem-integer-variables (first call))))
               (own-bounds-backend-bounds-calls backend))))
  ;; and without one, BACKEND-SOLVE is asked, with the budget
  (let ((backend (make-instance 'recording-backend :capabilities (list :linear :exact))))
    (ok (equal (multiple-value-list (project (mixed-kinds-problem) '(n) :backend backend :budget 5))
               '(nil :budget)))
    (let ((calls (recording-backend-calls backend)))
      (ok (plusp (length calls)))
      (ok (every (lambda (call) (eql (second call) 5)) calls))
      (ok (every (lambda (call) (null (problem-integer-variables (first call)))) calls)))))

(deftest projection-on-a-backend-without-duals
  (ok (equal (multiple-value-bind (result status)
                 (project (tent-problem) '(x z) :backend (make-instance 'plain-backend))
               (list (and result (problem-form result)) status))
             (projected '(x (z :lower 0))
                        '((<= (+ (* -1 x) (* 1 z)) 0) (<= (+ (* 1 x) (* 2 z)) 6))))))

;;; The oracle: generated problems

(defun region-empty-p (problem)
  (eq (optimum (real-twin problem) :minimize '()) :infeasible))

(defun expect-generated-projection (problem variables)
  (if (region-empty-p problem)
      (ok (equal (projection-form problem variables)
                 (empty-projection (kept-in-order problem variables))))
      (expect-projection problem variables :grid '(-3 -1 0 1/2 1 2 3 5))))

(deftest-parametrize projections-of-generated-problems
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (let* ((problem (random-problem seed))
         (names (mapcar #'variable-name (problem-variables problem))))
    (expect-generated-projection problem (list (first names)))
    (expect-generated-projection problem (list (first names) (third names)))
    (expect-generated-projection problem names)))

(deftest-parametrize projections-of-generated-wider-problems
    ((seed) :rows (loop for seed from 100 below 110 collect (list seed)))
  (let* ((problem (random-problem seed :variables 4 :constraints 4))
         (names (mapcar #'variable-name (problem-variables problem))))
    (expect-generated-projection problem (list (second names) (fourth names)))
    (expect-generated-projection problem (butlast names))))

(defun scrambled (problem seed)
  "PROBLEM said another way: the constraints in reverse order without their
names, every other one scaled, one of them twice, and the sum of the first
two inequalities of one direction added (it is redundant)."
  (let* ((relations (loop for form in (problem-constraints problem)
                          collect (if (and (consp form) (eq (first form) :constraint))
                                      (third form)
                                      form)))
         (scaled (loop for (relation left right) in relations
                       for index from seed
                       collect (if (evenp index)
                                   (list relation (list '* 3 left) (list '* 3 right))
                                   (list relation left right))))
         (same (remove (first (first relations)) relations :key #'first :test-not #'eq))
         (sum (and (rest same)
                   (not (eq (first (first same)) '=))
                   (list (list (first (first same))
                               (list '+ (second (first same)) (second (second same)))
                               (list '+ (third (first same)) (third (second same))))))))
    (make-problem :variables (problem-variables problem)
                  :constraints (append sum (reverse scaled) (and scaled (list (first scaled)))))))

(deftest-parametrize a-problem-said-another-way-has-the-same-projection
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (let* ((problem (random-problem seed))
         (other (scrambled problem seed))
         (names (mapcar #'variable-name (problem-variables problem))))
    (dolist (variables (list names (butlast names) (rest names) (list (second names))))
      (ok (equal (projection-form other variables) (projection-form problem variables))))))

(deftest-parametrize projections-of-generated-integer-problems-keep-the-kinds
    ((seed) :rows (loop for seed from 0 below 10 collect (list seed)))
  (let* ((problem (random-integer-problem seed))
         (names (mapcar #'variable-name (problem-variables problem)))
         (kept (list (first names) (car (last names)))))
    (multiple-value-bind (result status) (project problem kept :backend (reference))
      (ok (member status '(:projected :infeasible)))
      (ok (eq (eq status :infeasible) (region-empty-p problem)))
      (ok (equal (mapcar #'variable-name (problem-variables result)) kept))
      (ok (equal (mapcar #'variable-kind (problem-variables result))
                 (loop for variable in (problem-variables problem)
                       when (member (variable-name variable) kept)
                         collect (variable-kind variable))))
      (when (eq status :projected)
        (ok (equal (canonical-violations result) '()))
        ;; the region of the result is the projection of the relaxation
        (expect-grid problem result '(-1 0 1/2 1 3/2 2 3 4))
        ;; and, the kinds apart, it is the projection of the problem
        ;; written with real variables
        (flet ((plain (projection)
                 (list (mapcar (lambda (variable)
                                 (list (variable-name variable)
                                       (written-bound variable :lower)
                                       (written-bound variable :upper)))
                               (problem-variables projection))
                       (problem-constraints projection))))
          (ok (equal (plain result)
                     (plain (project (real-twin problem) kept :backend (reference))))))))))
