(in-package #:optimize-protocol/conformance)

;;; Generated problems. Deterministic and portable: a linear congruential
;;; generator of our own, not CL:RANDOM, so a seed names the same problem on
;;; every implementation.

(defun make-generator (seed)
  "A function of one argument N that returns the next pseudo-random integer
in [0, N). The sequence depends on SEED only."
  (let ((state (mod (* (+ seed 1) 2654435761) 2147483648)))
    (flet ((next ()
             (setf state (mod (+ (* state 1103515245) 12345) 2147483648))
             (ash state -16)))
      ;; The first outputs of nearby seeds are close: discard some.
      (dotimes (i 4) (next))
      (lambda (n) (mod (next) n)))))

(defun numbered-symbol (prefix index)
  (intern (format nil "~A~D" prefix index) '#:optimize-protocol/conformance))

(defun sum-form (coefficients names)
  "An expression for the sum of COEFFICIENTS times NAMES, written the ways
the grammar allows: x, (- x), (* a x), and 0 for no term at all."
  (let ((terms (loop for coefficient in coefficients
                     for name in names
                     unless (zerop coefficient)
                       collect (case coefficient
                                 (1 name)
                                 (-1 (list '- name))
                                 (t (list '* coefficient name))))))
    (cond ((null terms) 0)
          ((null (rest terms)) (first terms))
          (t (cons '+ terms)))))

(defun random-problem (seed &key (variables 3) (constraints 4))
  "The problem that SEED names: VARIABLES variables X0, X1, ... (free, with
a lower bound of 0, boxed, or with an upper bound only), CONSTRAINTS rows
with small integer coefficients (<=, >= and =; bare, or with an id C0, C1,
...) and an objective to minimise or maximise, or none. Over seeds the
family gives :OPTIMAL, :INFEASIBLE and :UNBOUNDED problems."
  (let* ((next (make-generator seed))
         (names (loop for i below variables collect (numbered-symbol "X" i))))
    (flet ((pick (n) (funcall next n)))
      (make-problem
       :variables
       (loop for name in names
             collect (let ((shape (pick 10)))
                       (cond ((< shape 3) name)
                             ((< shape 7) (list name :lower 0))
                             ((< shape 9) (let ((lower (- (pick 4) 3)))
                                            (list name :lower lower
                                                       :upper (+ lower 1 (pick 6)))))
                             (t (list name :upper (pick 6))))))
       :constraints
       (loop for i below constraints
             collect (let* ((coefficients (loop repeat variables collect (- (pick 7) 3)))
                            (shape (pick 10))
                            (relation (list (cond ((< shape 5) '<=)
                                                  ((< shape 8) '>=)
                                                  (t '=))
                                            (sum-form coefficients names)
                                            (- (pick 13) 3))))
                       (if (zerop (pick 3))
                           (list :constraint (numbered-symbol "C" i) relation)
                           relation)))
       :objective
       (let ((shape (pick 10))
             (coefficients (loop repeat variables collect (- (pick 7) 3)))
             (constant (if (zerop (pick 4)) (pick 5) 0)))
         (unless (zerop shape)
           (list (if (< shape 6) :minimize :maximize)
                 (if (zerop constant)
                     (sum-form coefficients names)
                     (list '+ (sum-form coefficients names) constant)))))))))

;;; Problems with strengths (0.2.0)

(defun random-relation (pick names &optional (equalities 2))
  "A relation over NAMES with small integer coefficients: = for EQUALITIES
in ten, and <= or >= for the rest. Second value: the names it mentions."
  (let ((coefficients (loop repeat (length names) collect (- (funcall pick 7) 3)))
        (shape (funcall pick 10)))
    (values (list (cond ((< shape equalities) '=)
                        ((< shape (+ equalities (ceiling (- 10 equalities) 2))) '<=)
                        (t '>=))
                  (sum-form coefficients names)
                  (- (funcall pick 13) 3))
            (loop for coefficient in coefficients
                  for name in names
                  unless (zerop coefficient) collect name))))

(defun random-strength (pick levels)
  "A strength over LEVELS: a level, or (level weight) with a weight among
2, 3 and 1/2."
  (let ((level (nth (funcall pick (length levels)) levels))
        (shape (funcall pick 5)))
    (case shape
      ((0 1) level)
      (2 (list level 2))
      (3 (list level 3))
      (t (list level 1/2)))))

(defun random-variable (pick name &optional (boxed 6))
  "A variable form for NAME: boxed for BOXED in ten, else free or with a
lower bound of 0."
  (let ((shape (funcall pick 10)))
    (cond ((< shape boxed)
           (let ((lower (- (funcall pick 4) 3)))
             (list name :lower lower :upper (+ lower 1 (funcall pick 6)))))
          ((< shape (+ boxed (ceiling (- 10 boxed) 4))) name)
          (t (list name :lower 0)))))

(defun random-objective (pick names)
  "NIL, a single objective or a (:lex ...) of two over NAMES."
  (flet ((single ()
           (list (if (zerop (funcall pick 2)) :minimize :maximize)
                 (let ((sum (sum-form (loop repeat (length names)
                                            collect (- (funcall pick 7) 3))
                                      names)))
                   (if (zerop (funcall pick 4))
                       (list '+ sum (funcall pick 5))
                       sum)))))
    (let ((shape (funcall pick 10)))
      (cond ((< shape 4) nil)
            ((< shape 7) (single))
            (t (list :lex (single) (single)))))))

(defun random-soft-problem (seed &key (variables 2) (constraints 2) (soft 2))
  "The problem with strengths that SEED names: VARIABLES variables X0, X1,
... (boxed more often than not), CONSTRAINTS required rows (bare, or with
an id C0, C1, ...) and SOFT soft rows S0, S1, ... in one list in an order
SEED decides, each soft row with a strength over the problem's levels (a
level, or a level and a weight); the default levels, or for one seed in
four its own levels (L0 L1); and no objective, a single one or a (:lex
...) of two. Over seeds the family gives :OPTIMAL, :INFEASIBLE and
:UNBOUNDED problems. The defaults are small enough for the reference
backend behind the protocol's stages."
  (let* ((next (make-generator seed))
         (names (loop for i below variables collect (numbered-symbol "X" i))))
    (flet ((pick (n) (funcall next n)))
      (let* ((own-levels (zerop (pick 4)))
             (levels (if own-levels
                         (list (numbered-symbol "L" 0) (numbered-symbol "L" 1))
                         (list :strong :medium :weak)))
             (variable-forms (loop for name in names collect (random-variable #'pick name)))
             (required-left constraints)
             (soft-left soft)
             (constraint-forms
               (loop for i from 0
                     while (plusp (+ required-left soft-left))
                     collect (let* ((soft-p (< (pick (+ required-left soft-left)) soft-left))
                                    (relation (random-relation #'pick names (if soft-p 4 1))))
                               (cond (soft-p
                                      (decf soft-left)
                                      (list :constraint (numbered-symbol "S" i) relation
                                            :strength (random-strength #'pick levels)))
                                     (t
                                      (decf required-left)
                                      (if (zerop (pick 3))
                                          (list :constraint (numbered-symbol "C" i) relation)
                                          relation)))))))
        (make-problem :variables variable-forms
                      :constraints constraint-forms
                      :objective (random-objective #'pick names)
                      :levels (and own-levels levels))))))

;;; Session scripts (0.2.0)

(defun random-session-script (seed &key (length 8) (variables 2) (max-variables 3)
                                     (max-constraints 3) (max-soft 2))
  "Two values: a problem and a script for a session on it, both named by
SEED. The script is a list of LENGTH operations as data, ending with an
update, each valid when the ones before it were applied in order:

  (:add-constraint form)   (:remove-constraint id)
  (:add-variable form)     (:remove-variable name)
  (:add-edit-variable name strength)
  (:suggest-value name number)   (:remove-edit-variable name)
  (:update)

The problem has VARIABLES variables X0, X1, ..., one required row, one
soft row when MAX-SOFT allows, the default levels or (one seed in four)
its own levels (L0 L1), and for one seed in three a single objective. The
script keeps the session within MAX-VARIABLES variables, MAX-CONSTRAINTS
constraints, and MAX-SOFT soft rows, counting each edit variable as one.
The defaults are small enough for the reference backend behind the
protocol's stages; RUN-SESSION-SCRIPT runs a script."
  (let* ((next (make-generator (+ 1000003 seed)))
         (names (loop for i below variables collect (numbered-symbol "X" i)))
         (script '()))
    (flet ((pick (n) (funcall next n)))
      (let* ((own-levels (zerop (pick 4)))
             (levels (if own-levels
                         (list (numbered-symbol "L" 0) (numbered-symbol "L" 1))
                         (list :strong :medium :weak)))
             (objective (and (zerop (pick 3))
                             (list (if (zerop (pick 2)) :minimize :maximize)
                                   (sum-form (loop repeat variables collect (- (pick 7) 3))
                                             names))))
             ;; the names the objective may mention are never removed
             (kept (copy-list names))
             ;; ((id soft-p mentioned-names) ...) of the constraints as they stand
             (constraints '())
             (edits '())                ; ((name . wish-p) ...)
             (next-integer 0)
             (symbols 0)
             (added 0)
             (initial-forms '()))
        (labels ((soft-count ()
                   (+ (count-if #'second constraints) (length edits)))
                 (constraint-form (soft-p)
                   ;; a form, and its entry for CONSTRAINTS
                   (multiple-value-bind (relation mentioned)
                       (random-relation #'pick names (if soft-p 4 1))
                     (cond (soft-p
                            (let ((id (numbered-symbol "S" (incf symbols))))
                              (values (list :constraint id relation
                                            :strength (random-strength #'pick levels))
                                      (list id t mentioned))))
                           ((zerop (pick 2))
                            (let ((id (numbered-symbol "C" (incf symbols))))
                              (values (list :constraint id relation)
                                      (list id nil mentioned))))
                           (t
                            (let ((id next-integer))
                              (incf next-integer)
                              (values relation (list id nil mentioned)))))))
                 (removable-names ()
                   (remove-if (lambda (name)
                                (or (member name kept)
                                    (assoc name edits)
                                    (find name constraints
                                          :test (lambda (name entry)
                                                  (member name (third entry))))))
                              names))
                 (emit (operation)
                   (push operation script)))
          ;; the initial problem: a required row, then a soft one. A bare
          ;; relation there has its position as id.
          (multiple-value-bind (form entry) (constraint-form nil)
            (push form initial-forms)
            (push entry constraints))
          (when (plusp max-soft)
            (multiple-value-bind (form entry) (constraint-form t)
              (push form initial-forms)
              (push entry constraints)))
          (let ((problem (make-problem
                          :variables (loop for name in names
                                           collect (random-variable #'pick name 3))
                          :constraints (reverse initial-forms)
                          :objective objective
                          :levels (and own-levels levels))))
            (loop while (< (length script) (1- length))
                  do (let ((choice (pick 18)))
                       (cond
                         ((< choice 4)
                          (emit (list :update)))
                         ((< choice 7)
                          (when (< (length constraints) max-constraints)
                            (let ((soft-p (and (< (soft-count) max-soft) (zerop (pick 2)))))
                              (multiple-value-bind (form entry) (constraint-form soft-p)
                                (setf constraints (append constraints (list entry)))
                                (emit (list :add-constraint form))))))
                         ((< choice 9)
                          (when constraints
                            (let ((entry (nth (pick (length constraints)) constraints)))
                              (setf constraints (remove entry constraints))
                              (emit (list :remove-constraint (first entry))))))
                         ((< choice 11)
                          (let ((free (remove-if (lambda (name) (assoc name edits)) names)))
                            (when (and free (< (soft-count) max-soft))
                              (let ((name (nth (pick (length free)) free)))
                                (setf edits (append edits (list (cons name nil))))
                                (emit (list :add-edit-variable name
                                            (random-strength #'pick levels)))))))
                         ((< choice 15)
                          (when edits
                            (let ((entry (nth (pick (length edits)) edits)))
                              (setf (cdr entry) t)
                              (emit (list :suggest-value (car entry)
                                          (/ (- (pick 35) 10) 2))))))
                         ((< choice 16)
                          (when edits
                            (let ((entry (nth (pick (length edits)) edits)))
                              (setf edits (remove entry edits))
                              (emit (list :remove-edit-variable (car entry))))))
                         ((< choice 17)
                          (when (< (length names) max-variables)
                            (let ((name (numbered-symbol "V" (incf added))))
                              (emit (list :add-variable (random-variable #'pick name 3)))
                              (setf names (append names (list name))))))
                         (t
                          (let ((removable (removable-names)))
                            (when removable
                              (let ((name (nth (pick (length removable)) removable)))
                                (setf names (remove name names))
                                (emit (list :remove-variable name)))))))))
            (emit (list :update))
            (values problem (reverse script))))))))
