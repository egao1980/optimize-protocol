(in-package #:optimize-protocol)

;;; The problem: three forms, the levels and the violation, validated and
;;; normalised once by MAKE-PROBLEM.
;;;
;;; A problem is immutable. Its slots are read-only, the forms are copied on
;;; the way in, and every exported reader returns a fresh copy, so nothing a
;;; caller holds shares structure with the problem. Code in this system
;;; reads the slots directly and must not modify what it finds there.
;;;
;;; A black-box objective (0.7.0) is kept in a slot of its own and has no
;;; stage: the stages, the terms and the curvatures are those of expressions
;;; only. The exported readers give it its pinned shapes.

(defstruct (problem (:constructor %make-problem)
                    (:conc-name %problem-)
                    (:copier nil))
  "An optimisation problem of the 0.7.0 grammar: real, integer and Boolean
variables, linear rows, strengths, and linear, quadratic or black-box
objectives."
  ;; the forms as given
  (variables '() :type list :read-only t)
  (constraints '() :type list :read-only t)
  (objective nil :type list :read-only t)
  (levels-given nil :type list :read-only t) ; the :levels form; NIL: the default
  (violation nil :read-only t)               ; the :violation form; NIL: none given
  ;; what the one walk of MAKE-PROBLEM derived from them
  (levels '(:strong :medium :weak) :type list :read-only t) ; in force, strongest first
  (kinds '() :type list :read-only t)        ; ((level . kind) ...), every level in force
  (declarations '() :type list :read-only t) ; ((name lower upper kind) ...)
  (entries '() :type list :read-only t)      ; ((id . constraint-form) ...), every constraint
  ;; every constraint in order as (id relation terms rhs level weight);
  ;; level and weight are NIL when it is required
  (constraint-rows '() :type list :read-only t)
  (rows '() :type list :read-only t)         ; required ((id relation terms rhs) ...), then bounds
  (soft-rows '() :type list :read-only t)    ; the constraint rows with a level
  ;; ((sense terms constant) ...), one per objective; one with quadratic
  ;; terms has them as its fourth element. Empty for a black-box objective:
  ;; a function has no terms, so nothing that walks stages ever meets one.
  (stages '() :type list :read-only t)
  ;; one entry per stage: NIL for a linear objective, the squares
  ;; ((d . terms) ...) of CURVATURE-SQUARES for a convex one, :NONCONVEX
  (curvatures '() :type list :read-only t)
  ;; NIL, or (index . direction) of the first objective that is not convex
  (convexity nil :type list :read-only t)
  ;; the first objective; of a black box only the sense
  (sense nil :type (member nil :minimize :maximize) :read-only t)
  (terms '() :type list :read-only t)
  (constant 0 :type rational :read-only t)
  (quadratic '() :type list :read-only t)
  ;; NIL, or (f name...) of the objective (sense (:function f (name...))):
  ;; F as given, a symbol or a function object (0.7.0)
  (black-box nil :type list :read-only t)
  (requirements '(:linear) :type list :read-only t))

(defmethod print-object ((problem problem) stream)
  (print-unreadable-object (problem stream :type t :identity t)
    (format stream "~D variable~:P, ~D row~:P~@[, ~(~A~)~]"
            (length (%problem-declarations problem))
            (length (%problem-rows problem))
            (%problem-sense problem))))

;;; Variables

(defun read-bound (value form)
  "A bound of the variable form FORM: NIL (no bound) or a rational."
  (and value
       (or (exact-number value)
           (syntax-error form "the bound ~S is not a finite real number or NIL" value))))

(defun parse-variable (form)
  "Four values: the name, lower bound, upper bound and kind of the variable
form FORM. The bounds of a :BOOLEAN are met with [0, 1] here and nowhere
else; the range may be empty. Signals OPTIMIZE-SYNTAX-ERROR for anything but
a name or (name &key lower upper kind)."
  (cond ((name-p form)
         (values form nil nil :real))
        ((and (consp form) (proper-list-p form) (name-p (first form)))
         (let ((lower nil)
               (upper nil)
               (kind :real)
               (seen '()))
           (unless (evenp (length (rest form)))
             (syntax-error form "a key without a value"))
           (loop for (key value) on (rest form) by #'cddr
                 do (when (member key seen)
                      (syntax-error form "the key ~S is given twice" key))
                    (push key seen)
                    (case key
                      (:lower (setf lower (read-bound value form)))
                      (:upper (setf upper (read-bound value form)))
                      (:kind (unless (member value '(:real :integer :boolean))
                               (syntax-error form "unknown kind ~S" value))
                             (setf kind value))
                      (t (syntax-error form "unknown key ~S" key))))
           (when (eq kind :boolean)
             (setf lower (max 0 (or lower 0))
                   upper (min 1 (or upper 1))))
           (values (first form) lower upper kind)))
        (t
         (syntax-error form "not a variable: a name or (name &key lower upper kind)"))))

(defun variable-name (variable)
  "The name of a variable form: the symbol itself, or the first element."
  (values (parse-variable variable)))

(defun variable-lower (variable)
  "The lower bound of a variable form as a rational, or NIL (no bound). That
of a :BOOLEAN is at least 0."
  (nth-value 1 (parse-variable variable)))

(defun variable-upper (variable)
  "The upper bound of a variable form as a rational, or NIL (no bound). That
of a :BOOLEAN is at most 1."
  (nth-value 2 (parse-variable variable)))

(defun variable-kind (variable)
  "The kind of a variable form: :REAL (the default), :INTEGER or :BOOLEAN."
  (nth-value 3 (parse-variable variable)))

;;; The one walk: declarations, rows, objective

(defun read-declarations (variables)
  "Two values: VARIABLES as ((name lower upper kind) ...), and a table of
the declared names."
  (unless (proper-list-p variables)
    (syntax-error variables "the variables are not a list"))
  (let ((names (make-hash-table :test 'eq)))
    (values (loop for form in variables
                  collect (multiple-value-bind (name lower upper kind)
                              (parse-variable form)
                            (when (gethash name names)
                              (syntax-error form "the variable ~S is declared twice" name))
                            (setf (gethash name names) t)
                            (list name lower upper kind)))
            names)))

(defun check-declared (terms names)
  "Signal OPTIMIZE-SYNTAX-ERROR for the first name in TERMS that is not in
the table NAMES. TERMS still has its zero coefficients: a name that cancels
must be declared too."
  (loop for (name) in terms
        unless (gethash name names)
          do (syntax-error name "the variable ~S is not declared" name)))

(defun walk-declared (expression names)
  "WALK-EXPRESSION, with every name checked against the table NAMES."
  (multiple-value-bind (terms constant) (walk-expression expression)
    (check-declared terms names)
    (values terms constant)))

(defun read-relation (relation names)
  "Three values for RELATION, (<= e e), (>= e e) or (= e e): the relation
symbol, the terms of lhs - rhs and the constant moved to the right."
  (unless (and (consp relation)
               (proper-list-p relation)
               (= (length relation) 3)
               (member (first relation) '(<= >= =)))
    (syntax-error relation "not a relation: (<= e e), (>= e e) or (= e e)"))
  (multiple-value-bind (left-terms left-constant)
      (walk-declared (second relation) names)
    (multiple-value-bind (right-terms right-constant)
        (walk-declared (third relation) names)
      (values (first relation)
              (strip-zeros (add-terms left-terms right-terms -1))
              (- right-constant left-constant)))))

(defun constraint-id-p (object names)
  "True when OBJECT can be the id of a constraint: a non-NIL symbol, a
non-negative integer, or (:edit name) with NAME in the table NAMES of the
declared variables."
  (or (and (symbolp object) object)
      (typep object '(integer 0))
      (and (consp object)
           (proper-list-p object)
           (= (length object) 2)
           (eq (first object) :edit)
           (name-p (second object))
           (gethash (second object) names)
           t)))

(defun explicit-constraint-p (form)
  "True when the constraint form FORM is written (:constraint ...)."
  (and (consp form) (eq (first form) :constraint)))

(defun constraint-relation (form)
  "The relation of the valid constraint form FORM."
  (if (explicit-constraint-p form) (third form) form))

(defun constraint-strength (form)
  "The strength of the valid constraint form FORM as it is written; NIL when
it is required (no strength, or :REQUIRED)."
  (and (explicit-constraint-p form)
       (cdddr form)
       (not (eq (fifth form) :required))
       (fifth form)))

(defun read-levels (levels)
  "The levels in force for the :levels form LEVELS, strongest first: the
default (:strong :medium :weak) for NIL, else a copy of LEVELS, a non-empty
list of distinct non-NIL symbols without :REQUIRED."
  (cond ((null levels)
         (list :strong :medium :weak))
        (t
         (unless (and (consp levels) (proper-list-p levels))
           (syntax-error levels "the levels are not a list of symbols"))
         (loop for (level . weaker) on levels
               do (unless (and level (symbolp level))
                    (syntax-error level "not a level: a non-NIL symbol"))
                  (when (eq level :required)
                    (syntax-error level ":REQUIRED is not a level"))
                  (when (member level weaker)
                    (syntax-error levels "the level ~S is given twice" level)))
         (copy-list levels))))

(defun read-strength (strength levels)
  "Two values for STRENGTH, :REQUIRED, a level or (level weight): the level
and the weight as a rational, both NIL for :REQUIRED. LEVELS are the levels
in force."
  (flet ((level (object)
           (unless (and object (symbolp object) (member object levels))
             (syntax-error strength "~S is not one of the levels ~S" object levels))
           object))
    (cond ((eq strength :required)
           (values nil nil))
          ((consp strength)
           (unless (and (proper-list-p strength) (= (length strength) 2))
             (syntax-error strength "not a strength: :REQUIRED, a level or (level weight)"))
           (let ((weight (exact-number (second strength))))
             (unless (and weight (plusp weight))
               (syntax-error strength "the weight ~S is not a positive real number"
                             (second strength)))
             (values (level (first strength)) weight)))
          (t
           (values (level strength) 1)))))

(defun read-violation (violation levels)
  "The kinds ((level . kind) ...) of LEVELS, the levels in force, strongest
first, for the :violation form VIOLATION: NIL or :ABSOLUTE, every level
absolute; :SQUARED, every level squared; ((level kind) ...), the kind of
the levels it names, each once, the others absolute."
  (flet ((every-level (kind)
           (loop for level in levels collect (cons level kind))))
    (cond ((member violation '(nil :absolute))
           (every-level :absolute))
          ((eq violation :squared)
           (every-level :squared))
          ((and (consp violation) (proper-list-p violation))
           (let ((kinds (every-level :absolute))
                 (named '()))
             (dolist (entry violation)
               (unless (and (consp entry) (proper-list-p entry) (= (length entry) 2))
                 (syntax-error entry "not an entry of a violation: (level kind)"))
               (destructuring-bind (level kind) entry
                 (unless (and level (symbolp level) (member level levels))
                   (syntax-error entry "~S is not one of the levels ~S" level levels))
                 (unless (member kind '(:absolute :squared))
                   (syntax-error entry "~S is not a kind: :ABSOLUTE or :SQUARED" kind))
                 (when (member level named)
                   (syntax-error violation "the level ~S is named twice" level))
                 (push level named)
                 (setf (cdr (assoc level kinds)) kind)))
             kinds))
          (t
           (syntax-error violation "not a violation: NIL, :ABSOLUTE, :SQUARED or ((level kind) ...)")))))

(defun read-constraints (constraints names levels)
  "Two values: the entries ((id . form) ...) and the constraint rows
((id relation terms rhs level weight) ...) of CONSTRAINTS, both in order.
The id is the explicit one, else the 0-based position; level and weight are
NIL for a required constraint."
  (unless (proper-list-p constraints)
    (syntax-error constraints "the constraints are not a list"))
  (let ((ids (make-hash-table :test 'equal))
        (entries '())
        (rows '()))
    (loop for form in constraints
          for position from 0
          do (let ((id position)
                   (relation form)
                   (strength :required))
               (when (explicit-constraint-p form)
                 (unless (and (proper-list-p form)
                              (or (= (length form) 3)
                                  (and (= (length form) 5)
                                       (eq (fourth form) :strength))))
                   (syntax-error form "not of the shape (:constraint id relation) or (:constraint id relation :strength strength)"))
                 (setf id (second form)
                       relation (third form))
                 (when (cdddr form)
                   (setf strength (fifth form)))
                 (unless (constraint-id-p id names)
                   (syntax-error id "not an id: a non-NIL symbol, a non-negative integer or (:edit name) with a declared name")))
               (when (gethash id ids)
                 (syntax-error form "the id ~S is used twice" id))
               (setf (gethash id ids) t)
               (multiple-value-bind (level weight) (read-strength strength levels)
                 (multiple-value-bind (symbol terms rhs) (read-relation relation names)
                   (push (cons id form) entries)
                   (push (list id symbol terms rhs level weight) rows)))))
    (values (nreverse entries) (nreverse rows))))

(defun bound-rows (declarations)
  "The rows of the bounds: per variable in order, lower then upper."
  (loop for (name lower upper) in declarations
        when lower
          collect (list (list :lower name) '>= (list (cons name 1)) lower)
        when upper
          collect (list (list :upper name) '<= (list (cons name 1)) upper)))

(defun read-black-box (form names)
  "The black box (f name...) of FORM, a list headed by :FUNCTION, checked
against the grammar (:function f (name...)): F a symbol that is neither NIL
nor a keyword, or a function object, kept as given and not resolved; each
name a variable in the table NAMES, at most once. The names are a fresh
list. Signals OPTIMIZE-SYNTAX-ERROR: for a name that is not declared its
form is the name."
  (unless (and (proper-list-p form)
               (= (length form) 3)
               (let ((f (second form)))
                 (or (functionp f)
                     (and f (symbolp f) (not (keywordp f)))))
               (proper-list-p (third form)))
    (syntax-error form "not a black-box objective: (:function f (name...)), f a symbol or a function"))
  (let ((seen '()))
    (dolist (name (third form))
      (unless (gethash name names)
        (syntax-error name "the variable ~S is not declared" name))
      (when (member name seen)
        (syntax-error form "the variable ~S is named twice" name))
      (push name seen)))
  (cons (second form) (copy-list (third form))))

(defun read-objective (objective names)
  "Two values. The stages of OBJECTIVE: none for NIL, one for (:minimize q)
or (:maximize q), one per objective of (:lex single...). A stage is (sense
terms constant) for a linear objective and (sense terms constant quadratic)
for one with quadratic terms: the values of QUADRATIC-FORM. And, for a
black-box objective (sense (:function f (name...))), which is the whole
objective and has no stage: (sense f name...); else NIL."
  (flet ((single-shape-p (form)
           (and (consp form)
                (proper-list-p form)
                (= (length form) 2)
                (member (first form) '(:minimize :maximize))))
         (function-form-p (form)
           (and (consp form) (eq (first form) :function))))
    (flet ((single (form)
             (unless (single-shape-p form)
               (syntax-error form "not an objective: (:minimize q) or (:maximize q)"))
             (when (function-form-p (second form))
               (syntax-error form "a black-box objective is the whole objective, not one of a :lex"))
             (multiple-value-bind (quadratic terms constant)
                 (walk-polynomial (second form))
               (check-declared terms names)
               (let ((quadratic (order-quadratic quadratic terms)))
                 (list* (first form) (strip-zeros terms) constant
                        (and quadratic (list quadratic)))))))
      (cond ((null objective)
             (values '() nil))
            ((and (consp objective) (eq (first objective) :lex))
             (unless (and (proper-list-p objective) (rest objective))
               (syntax-error objective "not a :lex objective: (:lex single single...) with at least one"))
             (values (mapcar #'single (rest objective)) nil))
            ((and (single-shape-p objective) (function-form-p (second objective)))
             (values '() (cons (first objective)
                               (read-black-box (second objective) names))))
            (t
             (values (list (single objective)) nil))))))

(defun read-curvatures (stages declarations)
  "Two values for STAGES, the stages of an objective: per stage NIL (it is
linear), its squares as CURVATURE-SQUARES gives them (it is convex: positive
semidefinite under :MINIMIZE, negative semidefinite under :MAXIMIZE) or
:NONCONVEX; and NIL, or (index . direction) for the first stage that is not
convex. A linear objective costs nothing here."
  (let ((variables (mapcar #'first declarations))
        (convexity nil))
    (values (loop for (sense nil nil quadratic) in stages
                  for index from 0
                  collect (when quadratic
                            (multiple-value-bind (convex-p found)
                                (curvature-squares quadratic variables
                                                   (if (eq sense :maximize) -1 1))
                              (cond (convex-p found)
                                    (t (unless convexity
                                         (setf convexity (cons index found)))
                                       :nonconvex)))))
            convexity)))

;;; The problem

(defun make-problem (&key variables constraints objective levels violation)
  "A problem from its forms, validated against the 0.7.0 grammar.
VARIABLES: names or (name &key lower upper kind); a kind is :REAL, :INTEGER
or :BOOLEAN. CONSTRAINTS: relations (<= e e), (>= e e), (= e e), bare, as
(:constraint id relation) or as (:constraint id relation :strength
strength); a strength is :REQUIRED, a level or (level weight). OBJECTIVE:
NIL, (:minimize q), (:maximize q) or (:lex single...); q may have quadratic
terms, (square q) and products up to degree 2, an e may not. Or a black
box, (:minimize (:function f (name...))) or (:maximize ...): F is a symbol
that is neither NIL nor a keyword, not resolved here, or a function object,
kept as given; each name is a declared variable, at most once. It is the
whole objective, and a problem that has one has no soft constraint. LEVELS:
NIL for (:strong :medium :weak), or the problem's own levels, strongest
first. VIOLATION: how the soft rows of a level are totalled; NIL or
:ABSOLUTE, by their amounts; :SQUARED, by the squares of their amounts;
((level kind) ...), per level, :ABSOLUTE where it names none. Signals
OPTIMIZE-SYNTAX-ERROR for anything else. Whether each objective is convex is
found here, exactly: see PROBLEM-CONVEX-P."
  (multiple-value-bind (declarations names) (read-declarations variables)
    (let* ((levels-in-force (read-levels levels))
           (kinds (read-violation violation levels-in-force)))
      (multiple-value-bind (entries constraint-rows)
          (read-constraints constraints names levels-in-force)
        (multiple-value-bind (stages black-box) (read-objective objective names)
          (let (;; The forms are copied; the entries point into the copy.
                (constraints (copy-tree constraints))
                (soft-rows (remove nil constraint-rows :key #'fifth)))
            (when (and black-box soft-rows)
              (syntax-error objective "a black-box objective takes no soft constraint"))
            (multiple-value-bind (curvatures convexity)
                (read-curvatures stages declarations)
              (destructuring-bind (&optional sense terms (constant 0) quadratic)
                  (first stages)
                (%make-problem
                 :variables (copy-tree variables)
                 :constraints constraints
                 :objective (copy-tree objective)
                 :levels-given (copy-list levels)
                 :violation (copy-tree violation)
                 :levels levels-in-force
                 :kinds kinds
                 :declarations declarations
                 :entries (loop for (id) in entries
                                for form in constraints
                                collect (cons id form))
                 :constraint-rows constraint-rows
                 :rows (append (loop for (id relation terms rhs level) in constraint-rows
                                     unless level
                                       collect (list id relation terms rhs))
                               (bound-rows declarations))
                 :soft-rows soft-rows
                 :stages stages
                 :curvatures curvatures
                 :convexity convexity
                 :sense (or sense (first black-box))
                 :terms terms
                 :constant constant
                 :quadratic quadratic
                 :black-box (rest black-box)
                 :requirements (append (list :linear)
                                       (and (find :real declarations :key #'fourth :test-not #'eq)
                                            (list :integer))
                                       (and soft-rows
                                            (list :strengths))
                                       (and (eq (first objective) :lex)
                                            (list :lex))
                                       ;; an objective with a quadratic term,
                                       ;; or a squared level that has a row
                                       (and (or (some #'fourth stages)
                                                (some (lambda (row)
                                                        (eq (cdr (assoc (fifth row) kinds))
                                                            :squared))
                                                      soft-rows))
                                            (list :quadratic))
                                       (and convexity
                                            (list :nonconvex))
                                       (and black-box
                                            (list :black-box))))))))))))

(defun problem-variables (problem)
  "The variable forms of PROBLEM, as given."
  (check-type problem problem)
  (copy-tree (%problem-variables problem)))

(defun problem-constraints (problem)
  "The constraint forms of PROBLEM, as given."
  (check-type problem problem)
  (copy-tree (%problem-constraints problem)))

(defun problem-objective (problem)
  "The objective form of PROBLEM, as given; NIL when it has none."
  (check-type problem problem)
  (copy-tree (%problem-objective problem)))

(defun problem-form (problem)
  "PROBLEM as data: (:problem :variables V :constraints C :objective O), with
V, C and O as given, followed by :levels L when levels were given and then
by :violation V when a non-NIL violation was given, as given. READ-PROBLEM
is the inverse."
  (check-type problem problem)
  (append (list :problem
                :variables (problem-variables problem)
                :constraints (problem-constraints problem)
                :objective (problem-objective problem))
          (and (%problem-levels-given problem)
               (list :levels (copy-list (%problem-levels-given problem))))
          (and (%problem-violation problem)
               (list :violation (copy-tree (%problem-violation problem))))))

(defun read-problem (form)
  "The problem a (:problem &key variables constraints objective levels
violation) form describes. Keys in any order; a missing key is NIL. Signals
OPTIMIZE-SYNTAX-ERROR as MAKE-PROBLEM does, and for any other shape or key."
  (unless (and (consp form)
               (proper-list-p form)
               (eq (first form) :problem))
    (syntax-error form "not a (:problem &key variables constraints objective levels violation) form"))
  (unless (evenp (length (rest form)))
    (syntax-error form "a key without a value"))
  (let ((variables '())
        (constraints '())
        (objective nil)
        (levels nil)
        (violation nil)
        (seen '()))
    (loop for (key value) on (rest form) by #'cddr
          do (when (member key seen)
               (syntax-error form "the key ~S is given twice" key))
             (push key seen)
             (case key
               (:variables (setf variables value))
               (:constraints (setf constraints value))
               (:objective (setf objective value))
               (:levels (setf levels value))
               (:violation (setf violation value))
               (t (syntax-error form "unknown key ~S" key))))
    (make-problem :variables variables
                  :constraints constraints
                  :objective objective
                  :levels levels
                  :violation violation)))

(defun problem-levels (problem)
  "The levels in force for PROBLEM, strongest first: (:strong :medium :weak)
when none were given."
  (check-type problem problem)
  (copy-list (%problem-levels problem)))

(defun problem-violation (problem)
  "The kind of every level in force for PROBLEM, strongest first:
((level . kind) ...), kind :ABSOLUTE or :SQUARED. The total of an absolute
level is the sum of weight times amount over its soft rows; of a squared
level, of weight times the square of the amount."
  (check-type problem problem)
  (copy-alist (%problem-kinds problem)))

;;; Normal forms

(defun problem-rows (problem)
  "The required rows of PROBLEM: ((id relation terms rhs) ...), each reading
\"sum of terms RELATION rhs\". One row per required constraint, in order
(lhs - rhs as a linear form, the constant moved to the right), then per
variable in order ((:lower x) >= ((x . 1)) L) and ((:upper x) <= ((x . 1)) U)
where bounded. No soft rows: see PROBLEM-SOFT-ROWS."
  (check-type problem problem)
  (copy-tree (%problem-rows problem)))

(defun problem-soft-rows (problem)
  "The soft rows of PROBLEM, in constraint order:
((id relation terms rhs level weight) ...), the first four as in
PROBLEM-ROWS, the weight a positive rational."
  (check-type problem problem)
  (copy-tree (%problem-soft-rows problem)))

(defun black-box-form (problem)
  "The function form (:function f (name...)) of PROBLEM, whose objective is
a black box: a fresh list, F as given."
  (destructuring-bind (f . names) (%problem-black-box problem)
    (list :function f (copy-list names))))

(defun problem-objective-terms (problem)
  "The first objective of PROBLEM, the only one unless it is a :lex. Three
values when it is linear: the sense (:MINIMIZE, :MAXIMIZE or NIL), its terms
as LINEAR-FORM gives them, and its constant. A fourth when it has quadratic
terms: the quadratic part, with the terms and the constant as QUADRATIC-FORM
gives them. No objective: NIL, NIL, 0. A black-box objective: the sense, the
form (:function f (name...)) in place of the terms, and 0; a list headed by
a keyword is not a list of terms, and a backend that declares :BLACK-BOX
must look."
  (check-type problem problem)
  (let ((sense (%problem-sense problem))
        (terms (copy-alist (%problem-terms problem)))
        (constant (%problem-constant problem))
        (quadratic (%problem-quadratic problem)))
    (cond ((%problem-black-box problem)
           (values sense (black-box-form problem) 0))
          (quadratic
           (values sense terms constant (copy-tree quadratic)))
          (t
           (values sense terms constant)))))

(defun problem-objective-stages (problem)
  "The objectives of PROBLEM in order, one for a single objective, one per
objective of a :lex; NIL without an objective. A linear objective is (sense
terms constant); one with quadratic terms is (sense terms constant
quadratic), the last three being the values of QUADRATIC-FORM on its
expression. A black-box objective is the one stage (sense (:function f
(name...)))."
  (check-type problem problem)
  (if (%problem-black-box problem)
      (list (list (%problem-sense problem) (black-box-form problem)))
      (copy-tree (%problem-stages problem))))

(defun problem-objective-function (problem)
  "Two values for a PROBLEM whose objective is a black box, (:minimize
(:function f (name...))) or (:maximize ...): F as given, a symbol or a
function, and the names, a fresh list. NIL and NIL for any other problem."
  (check-type problem problem)
  (let ((black-box (%problem-black-box problem)))
    (if black-box
        (values (first black-box) (copy-list (rest black-box)))
        (values nil nil))))

(defun problem-requirements (problem)
  "The capabilities a backend needs for PROBLEM: (:linear), then :INTEGER
when a variable is :INTEGER or :BOOLEAN, :STRENGTHS when it has a soft row,
:LEX when its objective is a (:lex ...), :QUADRATIC when an objective has a
quadratic term or a level that has a soft row is squared, :NONCONVEX when an
objective is not convex, and :BLACK-BOX when the objective is a function,
in that order."
  (check-type problem problem)
  (copy-list (%problem-requirements problem)))

(defun problem-convex-p (problem)
  "T when every objective of PROBLEM is convex: a :MINIMIZE objective whose
quadratic part is positive semidefinite, a :MAXIMIZE objective whose
quadratic part is negative semidefinite; a linear objective always is, and
so are the totals of the levels. Else three values: NIL, the 0-based index
of the first objective that is not convex, and a direction ((name . d) ...),
no zeros, in declaration order, along which its quadratic part has the wrong
sign: the sum of q.d.d over its pairs is negative under :MINIMIZE, positive
under :MAXIMIZE. Convexity is on the whole space, not on the feasible
region, and was decided exactly when the problem was made."
  (check-type problem problem)
  (let ((convexity (%problem-convexity problem)))
    (if convexity
        (values nil (car convexity) (copy-alist (cdr convexity)))
        t)))

(defun restrict-variable (form wanted)
  "The variable form FORM without the bounds whose row id, (:lower name) or
(:upper name), is not in the table WANTED. The kind stays, and with it the
range of a :BOOLEAN."
  (if (symbolp form)
      form
      (let ((name (first form)))
        (cons name
              (loop for (key value) on (rest form) by #'cddr
                    unless (and (member key '(:lower :upper))
                                (not (gethash (list key name) wanted)))
                      collect key and collect value)))))

(defun restrict-problem (problem ids)
  "A problem with the variables, kinds, objective, levels and violation of
PROBLEM whose rows, required and soft, are the rows of PROBLEM with an id
in IDS (EQUAL): same ids, same order, a soft one with its strength. Unknown
ids are ignored. A :BOOLEAN variable is still one: its two range rows are
there whatever IDS names, and a bound of its own only when IDS names it."
  (check-type problem problem)
  (check-type ids list)
  (let ((wanted (make-hash-table :test 'equal)))
    (dolist (id ids)
      (setf (gethash id wanted) t))
    ;; A rewrite of the forms, so that the restriction is data like any
    ;; other problem. A bare relation keeps its id as long as its position
    ;; is the same; one that moved is written (:constraint id relation). No
    ;; clash can appear: the ids were distinct and none changes.
    (make-problem
     :variables (loop for form in (%problem-variables problem)
                      collect (restrict-variable form wanted))
     :constraints (let ((position 0))
                    (loop for (id . form) in (%problem-entries problem)
                          when (gethash id wanted)
                            collect (prog1 (if (or (explicit-constraint-p form)
                                                   (eql id position))
                                               form
                                               (list :constraint id form))
                                      (incf position))))
     :objective (%problem-objective problem)
     :levels (%problem-levels-given problem)
     :violation (%problem-violation problem))))

(defun required-constraint-forms (problem)
  "The forms of the required constraints of PROBLEM, in order, such that
each keeps its id when they are the first constraints of a problem: a bare
relation that moved is written (:constraint id relation)."
  (let ((position 0))
    (loop for (id . form) in (%problem-entries problem)
          for row in (%problem-constraint-rows problem)
          unless (fifth row)
            collect (prog1 (if (or (explicit-constraint-p form)
                                   (eql id position))
                               form
                               (list :constraint id form))
                      (incf position)))))

(defun required-part (problem)
  "The required part of PROBLEM: the same variable forms, the required
constraints with their ids, no soft constraints, no objective and so no
violation. Its rows are the rows of PROBLEM, and it requires nothing
quadratic."
  (make-problem :variables (%problem-variables problem)
                :constraints (required-constraint-forms problem)
                :levels (%problem-levels-given problem)))

;;; Integer variables (0.5.0)

(defun problem-integer-variables (problem)
  "The names of the :INTEGER and :BOOLEAN variables of PROBLEM, in
declaration order."
  (check-type problem problem)
  (loop for (name nil nil kind) in (%problem-declarations problem)
        unless (eq kind :real)
          collect name))
