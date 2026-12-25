(in-package #:optimize-protocol)

;;; The region of a problem (0.6.0): the points that satisfy every row of
;;; PROBLEM-ROWS, every variable read as real. IMPLIED-BOUNDS, ENTAILS-P and
;;; PROJECT ask about it; CHECK-ENTAILMENT checks the evidence of ENTAILS-P.
;;; The objective, the levels and the soft constraints play no part.
;;;
;;; Exact rationals only: there is no tolerance here. The three operations
;;; read their arguments, choose and check the backend as SOLVE does (it must
;;; also declare :EXACT) and call a generic function with the region. The
;;; default methods serve any backend: bounds and entailment by BACKEND-SOLVE,
;;; projection by the one elimination of the protocol, which asks its
;;; questions through BACKEND-IMPLIED-BOUNDS.

(defun region-variable-form (form declaration)
  "The variable form of a region for FORM, whose declaration is DECLARATION,
(name lower upper kind): FORM itself for a :REAL variable; for another kind
the name alone, or (name :lower L :upper U) with the bounds it has."
  (destructuring-bind (name lower upper kind) declaration
    (cond ((eq kind :real) form)
          ((or lower upper)
           (append (list name)
                   (and lower (list :lower lower))
                   (and upper (list :upper upper))))
          (t name))))

(defun problem-region (problem)
  "The region of PROBLEM as a problem: its variables in order with their
bounds, every one read as real (a Boolean keeps its range as bounds), its
required constraints with their ids, no soft constraints, no levels and no
objective. Its rows are the rows of PROBLEM."
  (check-type problem problem)
  (make-problem :variables (mapcar #'region-variable-form
                                   (%problem-variables problem)
                                   (%problem-declarations problem))
                :constraints (required-constraint-forms problem)))

(defgeneric backend-implied-bounds (backend problem expression &key budget)
  (:documentation "Three values for PROBLEM, a region, and the linear
EXPRESSION over its variables: the least and the greatest value EXPRESSION
takes on the region, each a rational, or NIL for none on that side, and the
status :BOUNDS, :INFEASIBLE (the region is empty; NIL and NIL) or :BUDGET
(NIL and NIL). The default method asks BACKEND-SOLVE. A backend with
:BOUNDS has its own method."))

(defgeneric backend-entails-p (backend problem constraint &key budget)
  (:documentation "Three values for PROBLEM, a region, and the relation
CONSTRAINT over its variables: true when every point of the region satisfies
CONSTRAINT; the evidence, data CHECK-ENTAILMENT accepts, or NIL when the
backend gives none; and T, or NIL when the budget ran out (then NIL, NIL,
NIL). The default method asks BACKEND-SOLVE. A backend with :BOUNDS has its
own method."))

(defgeneric backend-project (backend problem variables &key budget)
  (:documentation "Two values for PROBLEM, a region, and VARIABLES, names
of some of its variables: the canonical problem over VARIABLES whose region
is the projection of PROBLEM's onto them, and the status :PROJECTED,
:INFEASIBLE (the region is empty) or :BUDGET. The default method eliminates
the other variables and asks BACKEND-IMPLIED-BOUNDS which rows are
redundant. A backend with :PROJECT has its own method."))

;;; Reading the arguments, and the backend

(defun declared-names (problem)
  "A table of the names of the variables of PROBLEM, as WALK-DECLARED and
READ-RELATION take it."
  (key-table (problem-names problem)))

(defun read-region-constraint (constraint names)
  "Four values for CONSTRAINT, a relation or (:constraint id relation) over
the declared NAMES: the relation as written, its symbol, the terms of lhs -
rhs and the constant moved to the right. Nothing may follow the relation: a
region entails no soft constraint. Signals OPTIMIZE-SYNTAX-ERROR."
  (let ((relation constraint))
    (when (explicit-constraint-p constraint)
      (unless (and (proper-list-p constraint) (= (length constraint) 3))
        (syntax-error constraint "not of the shape (:constraint id relation): a region entails required constraints only"))
      (unless (constraint-id-p (second constraint) names)
        (syntax-error (second constraint) "not an id: a non-NIL symbol, a non-negative integer or (:edit name) with a declared name"))
      (setf relation (third constraint)))
    (multiple-value-bind (symbol terms rhs) (read-relation relation names)
      (values relation symbol terms rhs))))

(defun read-kept-variables (variables problem)
  "VARIABLES, a list of names of variables of PROBLEM, each once, in the
declaration order of PROBLEM. Signals OPTIMIZE-SYNTAX-ERROR for the element
that is not a name, is not declared or is given twice, and for VARIABLES
itself when it is not a proper list."
  (unless (proper-list-p variables)
    (syntax-error variables "the variables are not a list"))
  (let ((names (problem-names problem))
        (seen '()))
    (dolist (variable variables)
      (unless (name-p variable)
        (syntax-error variable "not the name of a variable"))
      (unless (member variable names)
        (syntax-error variable "the variable ~S is not declared" variable))
      (when (member variable seen)
        (syntax-error variable "the variable ~S is given twice" variable))
      (push variable seen))
    (remove-if-not (lambda (name) (member name seen)) names)))

(defun region-backend (problem backend)
  "Two values: BACKEND, else the default backend, checked as SOLVE checks it
for the region of PROBLEM and for :EXACT, and that region."
  (let ((region (problem-region problem)))
    (values (checked-backend region backend :also '(:exact)) region)))

;;; The default bounds and entailment: BACKEND-SOLVE of the region with an
;;; objective

(defun region-with-objective (region objective)
  "REGION with OBJECTIVE, a linear (sense expression): the same variable
forms and constraints, so the same rows and ids. Only OBJECTIVE is read;
what MAKE-PROBLEM found in the forms of a region holds with any linear
objective. Anything else is made from the forms."
  (let ((stages (read-objective objective (declared-names region))))
    (if (or (%problem-soft-rows region)
            (%problem-objective region)
            (%problem-levels-given region)
            (%problem-violation region)
            (fourth (first stages)))
        (make-problem :variables (%problem-variables region)
                      :constraints (required-constraint-forms region)
                      :objective objective)
        (destructuring-bind ((sense terms constant)) stages
          (%make-problem :variables (%problem-variables region)
                         :constraints (%problem-constraints region)
                         :objective (copy-tree objective)
                         :levels (%problem-levels region)
                         :kinds (%problem-kinds region)
                         :declarations (%problem-declarations region)
                         :entries (%problem-entries region)
                         :constraint-rows (%problem-constraint-rows region)
                         :rows (%problem-rows region)
                         :stages stages
                         :curvatures (list nil)
                         :sense sense
                         :terms terms
                         :constant constant
                         :requirements (%problem-requirements region))))))

(defun region-solve (backend region sense expression budget)
  "The answer of BACKEND to REGION with the objective (SENSE EXPRESSION)."
  (backend-solve backend
                 (region-with-objective region (list sense expression))
                 :budget budget))

(defmethod backend-implied-bounds (backend problem expression &key budget)
  (flet ((side (sense)
           (let ((solution (region-solve backend problem sense expression budget)))
             (case (solution-status solution)
               (:optimal (solution-objective solution))
               (:unbounded nil)
               (:infeasible
                (return-from backend-implied-bounds (values nil nil :infeasible)))
               ;; :budget; and :feasible, which decides nothing
               (t (return-from backend-implied-bounds (values nil nil :budget)))))))
    (let* ((lower (side :minimize))
           (upper (side :maximize)))
      (values lower upper :bounds))))

(defun point-along-ray (problem certificate terms rhs)
  "The point of CERTIFICATE, the (:unbounded :values V :ray R) of a solve
over PROBLEM that improved the sum of TERMS minus RHS for ever, moved along
the ray until that difference is strictly on the ray's side of 0:
((name . value) ...) for every variable. NIL when CERTIFICATE is no such
certificate."
  (multiple-value-bind (claim point ray) (read-certificate problem certificate)
    (when (eq claim :unbounded)
      (let ((at (- (dot terms point) rhs))
            (slope (dot terms ray)))
        (unless (zerop slope)
          (let ((steps (if (plusp (* at slope))
                           0
                           (1+ (floor (abs at) (abs slope))))))
            (loop for name in (problem-names problem)
                  collect (cons name (+ (gethash name point)
                                        (* steps (gethash name ray 0)))))))))))

(defmethod backend-entails-p (backend problem constraint &key budget)
  (multiple-value-bind (relation terms rhs)
      (read-relation constraint (declared-names problem))
    (let ((difference (list '- (second constraint) (third constraint)))
          ;; evidence needs the duals and the certificates of the backend
          (evidence-p (subsetp '(:duals :certificate) (backend-capabilities backend)))
          (proofs '()))
      (flet ((side (key sense)
               ;; the difference is <= 0 everywhere when its maximum is, and
               ;; >= 0 when its minimum is
               (let ((solution (region-solve backend problem sense difference budget)))
                 (case (solution-status solution)
                   (:infeasible
                    (return-from backend-entails-p
                      (values t (and evidence-p (solution-certificate solution)) t)))
                   (:optimal
                    (if (if (eq sense :maximize)
                            (plusp (solution-objective solution))
                            (minusp (solution-objective solution)))
                        (return-from backend-entails-p
                          (values nil
                                  (and evidence-p
                                       (list :not-entailed
                                             :values (solution-values solution)))
                                  t))
                        (setf proofs (append proofs
                                             (list key (solution-duals solution))))))
                   (:unbounded
                    (let ((point (and evidence-p
                                      (point-along-ray
                                       problem (solution-certificate solution)
                                       terms rhs))))
                      (return-from backend-entails-p
                        (values nil (and point (list :not-entailed :values point)) t))))
                   ;; :budget; and :feasible, which decides nothing
                   (t (return-from backend-entails-p (values nil nil nil)))))))
        (when (member relation '(<= =))
          (side :at-most :maximize))
        (when (member relation '(>= =))
          (side :at-least :minimize))
        (values t (and evidence-p (cons :entailed proofs)) t)))))

(defun implied-bounds (problem expression &key backend budget)
  "Three values: the least and the greatest value the linear EXPRESSION
takes on the region of PROBLEM, each a rational, or NIL for none on that
side, and the status :BOUNDS, :INFEASIBLE or :BUDGET. BACKEND as in SOLVE;
it must declare :LINEAR and :EXACT."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (walk-declared expression (declared-names problem))
  (multiple-value-bind (backend region) (region-backend problem backend)
    (backend-implied-bounds backend region expression :budget budget)))

(defun entails-p (problem constraint &key backend budget)
  "Three values: true when every point of the region of PROBLEM satisfies
CONSTRAINT, a relation or (:constraint id relation); the evidence, or NIL
when the backend gives none; and T, or NIL when the budget ran out.
BACKEND as in SOLVE; it must declare :LINEAR and :EXACT."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (let ((relation (read-region-constraint constraint (declared-names problem))))
    (multiple-value-bind (backend region) (region-backend problem backend)
      (backend-entails-p backend region relation :budget budget))))

;;; The checker: sums over the rows, as CHECK-CERTIFICATE makes them

(defun combination-reason (problem multipliers relation terms rhs)
  "NIL when the rows of PROBLEM, each times its entry of MULTIPLIERS, add up
to the sum of TERMS RELATION a right-hand side at least as tight as RHS,
RELATION being <= or >=. Else why not: :DUAL-SIGN, :NOT-A-COMBINATION or
:TOO-WEAK, in that order."
  (if (signs-right-p problem multipliers relation)
      (multiple-value-bind (coefficients right) (combine-rows problem multipliers)
        (cond ((loop for name in (problem-names problem)
                       thereis (/= (gethash name coefficients 0)
                                   (or (cdr (assoc name terms)) 0)))
               :not-a-combination)
              ((not (relation-holds-p relation right rhs))
               :too-weak)))
      :dual-sign))

(defun check-entailment (problem constraint evidence)
  "Check EVIDENCE, the second value of ENTAILS-P, against PROBLEM and
CONSTRAINT: T, or NIL and a reason. Exact rational arithmetic, no backend,
no search."
  (check-type problem problem)
  (multiple-value-bind (written relation terms rhs)
      (read-region-constraint constraint (declared-names problem))
    (declare (ignore written))
    (flet ((refuse (reason)
             (return-from check-entailment (values nil reason)))
           (parts (keys known)
             ;; the alists of KEYS as tables over the keys KNOWN, or NIL
             (multiple-value-bind (parts found-p) (read-parts (rest evidence) keys)
               (and found-p
                    (let ((tables (loop for part in parts
                                        collect (read-entries part (key-table known)))))
                      (and (every #'identity tables) tables))))))
      (unless (and (consp evidence) (proper-list-p evidence))
        (refuse :malformed))
      (case (first evidence)
        (:entailed
         (let* ((keys (ecase relation
                        (<= '(:at-most))
                        (>= '(:at-least))
                        (= '(:at-most :at-least))))
                (tables (or (parts keys (problem-row-ids problem))
                            (refuse :malformed))))
           (loop for key in keys
                 for multipliers in tables
                 for reason = (combination-reason problem multipliers
                                                  (if (eq key :at-most) '<= '>=)
                                                  terms rhs)
                 when reason
                   do (refuse reason))
           t))
        (:infeasible
         (let ((multipliers (first (or (parts '(:multipliers) (problem-row-ids problem))
                                       (refuse :malformed)))))
           (cond ((not (signs-right-p problem multipliers '<=))
                  (refuse :dual-sign))
                 ((not (contradiction-p problem multipliers))
                  (refuse :not-a-contradiction))
                 (t t))))
        (:not-entailed
         (let* ((names (problem-names problem))
                (point (first (or (parts '(:values) names)
                                  (refuse :malformed)))))
           (cond ((/= (hash-table-count point) (length names))
                  (refuse :malformed))
                 ((not (point-feasible-p problem point))
                  (refuse :infeasible-point))
                 ((relation-holds-p relation (dot terms point) rhs)
                  (refuse :not-violated))
                 (t t))))
        (t (refuse :malformed))))))

;;; The elimination. A row is  terms . x <= rhs  (in a list of equalities:
;;; = rhs), the terms ((index . coefficient) ...) over the variables of the
;;; region numbered in declaration order: ascending indices, non-zero
;;; rationals, so the work on a row is that of the variables it mentions.
;;; Every step keeps the set of points and changes only how it is written: an
;;; elimination replaces the set by its projection, a row is deleted only
;;; when the others imply it, and a row becomes an equality only when it
;;; holds with equality on the whole set.

(defstruct (linear-row (:constructor make-linear-row (terms rhs &optional tested-p))
                       (:copier nil))
  "A row of the elimination: TERMS . x <= RHS, or = RHS. TESTED-P marks an
inequality the solver was asked about and that is needed."
  (terms '() :type list :read-only t)
  (rhs 0 :type rational :read-only t)
  (tested-p nil))

(defun row-at (row index)
  "The coefficient of ROW for the variable at INDEX."
  (loop for (at . coefficient) in (linear-row-terms row)
        while (<= at index)
        when (= at index)
          return coefficient
        finally (return 0)))

(defun row-times (row factor)
  "ROW times FACTOR, which is not 0, with the mark of ROW."
  (if (= factor 1)
      row
      (make-linear-row (loop for (index . coefficient) in (linear-row-terms row)
                             collect (cons index (* factor coefficient)))
                       (* factor (linear-row-rhs row))
                       (linear-row-tested-p row))))

(defun terms-plus (terms factor others)
  "TERMS plus FACTOR times OTHERS, terms of rows."
  (let ((sum '()))
    (loop while (or terms others)
          do (let ((index (car (first terms)))
                   (other (car (first others))))
               (if (or (null other) (and index (< index other)))
                   (push (pop terms) sum)
                   (let ((coefficient (* factor (cdr (pop others)))))
                     (when (eql index other)
                       (incf coefficient (cdr (pop terms))))
                     (unless (zerop coefficient)
                       (push (cons other coefficient) sum))))))
    (nreverse sum)))

(defun row-plus (row factor other)
  "ROW plus FACTOR times OTHER, with the mark of ROW."
  (if (zerop factor)
      row
      (make-linear-row (terms-plus (linear-row-terms row) factor (linear-row-terms other))
                       (+ (linear-row-rhs row) (* factor (linear-row-rhs other)))
                       (linear-row-tested-p row))))

(defun row-width (row)
  "How many variables ROW mentions."
  (length (linear-row-terms row)))

(defun row-pivot (row)
  "The index of the earliest variable ROW mentions; NIL when it has none."
  (car (first (linear-row-terms row))))

(defun region-rows (problem)
  "Two values: the equalities and the inequalities of PROBLEM-ROWS of
PROBLEM as linear rows, a >= row negated."
  (let ((indices (make-hash-table))
        (equalities '())
        (inequalities '()))
    (loop for name in (problem-names problem)
          for index from 0
          do (setf (gethash name indices) index))
    (loop for (nil relation terms rhs) in (%problem-rows problem)
          do (let ((row (make-linear-row
                         (sort (loop for (name . coefficient) in terms
                                     unless (zerop coefficient)
                                       collect (cons (gethash name indices) coefficient))
                               #'< :key #'car)
                         rhs)))
               (ecase relation
                 (= (push row equalities))
                 (<= (push row inequalities))
                 (>= (push (row-times row -1) inequalities)))))
    (values (nreverse equalities) (nreverse inequalities))))

(defun coprime-row (row)
  "The inequality ROW times the positive factor that makes its coefficients
coprime integers; NIL for a row with no variable, which reads 0 <= c."
  (let ((numerators 0)
        (denominators 1))
    (loop for (nil . coefficient) in (linear-row-terms row)
          do (setf numerators (gcd numerators (numerator coefficient))
                   denominators (lcm denominators (denominator coefficient))))
    (unless (zerop numerators)
      (row-times row (/ denominators numerators)))))

(defun terms-key (terms)
  "A hash of TERMS, which have integer coefficients, that depends on every
term. SXHASH of a list may read only its beginning, and then rows that begin
alike all collide."
  (let ((key 0))
    (loop for (index . coefficient) in terms
          do (setf key (mod (+ (* 1000003 key) (* 8191 index) coefficient) 536870909)))
    key))

(defun tidy-rows (rows)
  "The inequalities ROWS with coprime integer coefficients, without the
rows that mention no variable, and one row per coefficient vector: the one
with the least right-hand side, a marked one on a tie. Exact, and nothing
is asked of a solver."
  (let ((cells (make-hash-table))       ; key -> ((row) ...), equal terms once
        (order '()))
    (dolist (row rows)
      (let ((row (coprime-row row)))
        (when row
          (let* ((terms (linear-row-terms row))
                 (key (terms-key terms))
                 (cell (find terms (gethash key cells)
                             :key (lambda (cell) (linear-row-terms (first cell)))
                             :test #'equal)))
            (cond ((null cell)
                   (push (list row) order)
                   (push (first order) (gethash key cells)))
                  ((or (< (linear-row-rhs row) (linear-row-rhs (first cell)))
                       (and (= (linear-row-rhs row) (linear-row-rhs (first cell)))
                            (linear-row-tested-p row)))
                   (setf (first cell) row)))))))
    (mapcar #'first (nreverse order))))

(defun pair-rows (rows index count-row)
  "The inequalities ROWS without the variable at INDEX: the rows that do
not mention it, and one row per pair of a row that bounds it from below
with one that bounds it from above. COUNT-ROW is called before each such
row is made."
  (let ((lowers '())
        (uppers '())
        (others '()))
    (dolist (row rows)
      (let ((coefficient (row-at row index)))
        (cond ((plusp coefficient) (push row uppers))
              ((minusp coefficient) (push row lowers))
              (t (push row others)))))
    (append (nreverse others)
            (loop for upper in (nreverse uppers)
                  nconc (loop for lower in (reverse lowers)
                              do (funcall count-row)
                              collect (row-plus (row-times upper (- (row-at lower index)))
                                                (row-at upper index)
                                                lower))))))

(defun fewest-pairs (rows indices width)
  "The one of INDICES, of WIDTH variables, for which PAIR-ROWS makes the
fewest rows; the first of several."
  (let ((lowers (make-array width :initial-element 0))
        (uppers (make-array width :initial-element 0))
        (fewest nil)
        (best nil))
    (dolist (row rows)
      (loop for (index . coefficient) in (linear-row-terms row)
            do (incf (svref (if (plusp coefficient) uppers lowers) index))))
    (dolist (index indices best)
      (let ((pairs (* (svref lowers index) (svref uppers index))))
        (when (or (null best) (< pairs fewest))
          (setf fewest pairs
                best index))))))

(defun eliminate-variables (equalities inequalities indices width count-row prune)
  "Two values: EQUALITIES and INEQUALITIES without the variables at
INDICES, of WIDTH variables. A variable an equality mentions is taken out
through it; the others by pairing, the one that makes the fewest rows first.
Most paired rows follow from the others, and the next pairing would multiply
them: when a pairing leaves more rows than it found and is not the last,
PRUNE is called with the equalities and the inequalities and returns both
without the rows that are not needed."
  (loop while indices
        do (let* ((through (find-if (lambda (index)
                                      (find-if-not #'zerop equalities
                                                   :key (lambda (row) (row-at row index))))
                                    indices))
                  (index (or through (fewest-pairs inequalities indices width))))
             (setf indices (remove index indices))
             (if through
                 (let* ((definition (find-if-not #'zerop equalities
                                                 :key (lambda (row) (row-at row index))))
                        (unit (row-times definition (/ (row-at definition index)))))
                   (flet ((without (row)
                            (row-plus row (- (row-at row index)) unit)))
                     (setf equalities (mapcar #'without (remove definition equalities))
                           inequalities (tidy-rows (mapcar #'without inequalities)))))
                 (let ((paired (tidy-rows (pair-rows inequalities index count-row))))
                   (if (and indices (> (length paired) (length inequalities)))
                       (multiple-value-setq (equalities inequalities)
                                            (funcall prune equalities paired))
                       (setf inequalities paired))))))
  (values equalities inequalities))

(defun reduce-equalities (equalities width)
  "EQUALITIES over WIDTH variables in reduced row echelon form, in pivot
order: each row has a pivot, its earliest variable, with coefficient 1, and
a pivot is in no other row. Rows that read 0 = 0 are gone."
  (let ((rows equalities)
        (reduced '()))
    (dotimes (index width)
      (let ((row (find-if-not #'zerop rows :key (lambda (row) (row-at row index)))))
        (when row
          (let ((unit (row-times row (/ (row-at row index)))))
            (flet ((without (row)
                     (row-plus row (- (row-at row index)) unit)))
              (setf rows (mapcar #'without (remove row rows))
                    reduced (cons unit (mapcar #'without reduced))))))))
    (nreverse reduced)))

(defun substitute-pivots (inequalities equalities)
  "INEQUALITIES with the pivots of EQUALITIES, which are in reduced row
echelon form, substituted out. Marks are kept."
  (loop for row in inequalities
        collect (dolist (equality equalities row)
                  (let ((coefficient (row-at row (row-pivot equality))))
                    (unless (zerop coefficient)
                      (setf row (row-plus row (- coefficient) equality)))))))

(defun row-sum (row names)
  "The left side of ROW as an expression over the vector NAMES: (+ (* c v)
...), terms in declaration order, a coefficient of 1 written."
  (cons '+ (loop for (index . coefficient) in (linear-row-terms row)
                 collect (list '* coefficient (svref names index)))))

(defun row-relation (row relation names)
  "ROW as the relation (RELATION sum rhs) over NAMES."
  (list relation (row-sum row names) (linear-row-rhs row)))

(defun system-problem (rows row names)
  "The inequalities ROWS as a problem over the variables of NAMES that ROWS
or ROW mention: what the elimination asks BACKEND-IMPLIED-BOUNDS about."
  (let ((mentioned (make-array (length names) :initial-element nil)))
    (dolist (row (cons row rows))
      (loop for (index) in (linear-row-terms row)
            do (setf (svref mentioned index) t)))
    (make-problem :variables (loop for name across names
                                   for mentioned-p across mentioned
                                   when mentioned-p
                                     collect name)
                  :constraints (loop for row in rows
                                     collect (row-relation row '<= names)))))

(defun needed-rows (equalities inequalities names ask)
  "Two values for a set that has a point, given by EQUALITIES and
INEQUALITIES over the vector NAMES: its equalities in reduced row echelon
form, those that inequalities hide included, and the inequalities that are
needed, without the pivots. ASK is called with a problem and an expression
and returns the values of BACKEND-IMPLIED-BOUNDS."
  (let ((width (length names)))
    ;; a mark says that a row is needed in the set it was tested in, not in
    ;; a projection of that set
    (dolist (row inequalities)
      (setf (linear-row-tested-p row) nil))
    (setf equalities (reduce-equalities equalities width)
          inequalities (tidy-rows (substitute-pivots inequalities equalities)))
    ;; One question per inequality a . x <= b, about a . x on the other
    ;; inequalities. The equalities say nothing about the free variables,
    ;; so they are not in the question. When the greatest value is at
    ;; most b the others imply the row. When the least is b the row
    ;; holds with equality on the whole set. Else the row is needed, and
    ;; stays needed: a row that is not an equality is tested inside the
    ;; affine hull, which the rows that are equalities fix without it.
    (loop
      (let ((row (find-if-not #'linear-row-tested-p inequalities)))
        (unless row
          (return (values equalities inequalities)))
        (let* ((others (remove row inequalities))
               (system (system-problem others row names)))
          (multiple-value-bind (lower upper status)
              (funcall ask system (row-sum row names))
            (unless (eq status :bounds)
              (invalid-solution system "~S answered ~S, and the problem has a point."
                                'backend-implied-bounds status))
            (cond ((and upper (<= upper (linear-row-rhs row)))
                   (setf inequalities others))
                  ((and lower (= lower (linear-row-rhs row)))
                   (setf equalities (reduce-equalities (cons row equalities) width)
                         inequalities (tidy-rows (substitute-pivots others equalities))))
                  (t
                   (setf (linear-row-tested-p row) t)))))))))

(defun coefficients-before-p (row other)
  "True when the coefficient vector of ROW comes before that of OTHER,
compared element by element from the first."
  (let ((difference (terms-plus (linear-row-terms row) -1 (linear-row-terms other))))
    (and difference (minusp (cdr (first difference))))))

(defun canonical-problem (equalities inequalities names kept)
  "The canonical problem over KEPT, some of NAMES: EQUALITIES in reduced
row echelon form, then INEQUALITIES, the facets over the free variables,
as coprime integers in ascending order of their coefficient vectors. A row
with one variable is a bound of that variable."
  (let ((lowers (make-hash-table))
        (uppers (make-hash-table))
        (written '())
        (facets '()))
    (dolist (row equalities)
      (if (= (row-width row) 1)
          (setf (gethash (row-pivot row) lowers) (linear-row-rhs row)
                (gethash (row-pivot row) uppers) (linear-row-rhs row))
          (push (row-relation row '= names) written)))
    (dolist (row inequalities)
      (if (= (row-width row) 1)
          (let* ((index (row-pivot row))
                 (coefficient (row-at row index)))
            (setf (gethash index (if (plusp coefficient) uppers lowers))
                  (/ (linear-row-rhs row) coefficient)))
          ;; the coefficients are coprime integers already: the denominator
          ;; of the right-hand side makes it one too
          (push (row-times row (denominator (linear-row-rhs row))) facets)))
    (make-problem
     :variables (loop for name across names
                                      for index from 0
                                      when (member name kept)
                                        collect (let ((lower (gethash index lowers))
                                                      (upper (gethash index uppers)))
                                                  (if (or lower upper)
                                                      (append (list name)
                                                              (and lower (list :lower lower))
                                                              (and upper (list :upper upper)))
                                                      name)))
     :constraints (append (nreverse written)
                          (loop for row in (sort facets #'coefficients-before-p)
                                collect (row-relation row '<= names))))))

(defmethod backend-project (backend problem variables &key budget)
  (let ((names (coerce (problem-names problem) 'simple-vector))
        (made 0)
        (allowed budget))
    (labels ((count-row ()
               ;; one count over the operation of the rows made by pairing
               (when (and allowed (>= made allowed))
                 (let ((more (signal-budget-exceeded budget)))
                   (if more
                       (incf allowed more)
                       (return-from backend-project (values nil :budget)))))
               (incf made))
             (ask (system expression)
               ;; every question for a solver is one about bounds
               (multiple-value-bind (lower upper status)
                   (backend-implied-bounds backend system expression :budget budget)
                 (when (eq status :budget)
                   (return-from backend-project (values nil :budget)))
                 (values lower upper status)))
             (prune (equalities inequalities)
               (needed-rows equalities inequalities names #'ask)))
      ;; is there a point? Asked before any row is paired.
      (when (eq (nth-value 2 (ask problem 0)) :infeasible)
        (return-from backend-project (values nil :infeasible)))
      (multiple-value-bind (equalities inequalities) (region-rows problem)
        (multiple-value-setq (equalities inequalities)
                             (eliminate-variables equalities (tidy-rows inequalities)
                                                  (loop for name across names
                                                        for index from 0
                                                        unless (member name variables)
                                                          collect index)
                                                  (length names) #'count-row #'prune))
        (multiple-value-setq (equalities inequalities) (prune equalities inequalities))
        (values (canonical-problem equalities inequalities names variables)
                :projected)))))

;;; PROJECT: the kinds are given back here, a backend never sees one

(defun kept-variable-form (form kind)
  "The variable form FORM of a projection with its KIND: as it is for
:REAL, else with :kind KIND after its bounds."
  (cond ((eq kind :real) form)
        ((consp form) (append form (list :kind kind)))
        (t (list form :kind kind))))

(defun with-kinds (projection problem)
  "PROJECTION, a problem over some variables of PROBLEM read as real, with
the kind each has in PROBLEM."
  (let ((kinds (loop for (name nil nil kind) in (%problem-declarations problem)
                     collect (cons name kind))))
    (make-problem :variables (loop for form in (%problem-variables projection)
                                   collect (kept-variable-form
                                            form
                                            (cdr (assoc (variable-name form) kinds))))
                  :constraints (%problem-constraints projection))))

(defun empty-projection (problem kept)
  "The one projection of an empty region onto KEPT, names of variables of
PROBLEM in declaration order: no bounds, the kinds, and the row 0 <= -1."
  (make-problem :variables (loop for (name nil nil kind) in (%problem-declarations problem)
                                 when (member name kept)
                                   collect (kept-variable-form name kind))
                :constraints '((<= 0 -1))))

(defun project (problem variables &key backend budget)
  "Two values: the canonical problem over VARIABLES, names of variables of
PROBLEM, whose region is the projection of the region of PROBLEM onto them,
and the status :PROJECTED, :INFEASIBLE or :BUDGET (then the first value is
NIL). BACKEND as in SOLVE; it must declare :LINEAR and :EXACT."
  (check-type problem problem)
  (check-type budget (or null (integer 0)))
  (let ((kept (read-kept-variables variables problem)))
    (multiple-value-bind (backend region) (region-backend problem backend)
      (multiple-value-bind (projection status)
          (backend-project backend region kept :budget budget)
        (ecase status
          (:projected (values (with-kinds projection problem) :projected))
          (:infeasible (values (empty-projection problem kept) :infeasible))
          (:budget (values nil :budget)))))))
