(in-package #:optimize-protocol)

;;; The problem: three forms and the levels, validated and normalised once
;;; by MAKE-PROBLEM.
;;;
;;; A problem is immutable. Its slots are read-only, the forms are copied on
;;; the way in, and every exported reader returns a fresh copy, so nothing a
;;; caller holds shares structure with the problem. Code in this system
;;; reads the slots directly and must not modify what it finds there.

(defstruct (problem (:constructor %make-problem)
                    (:conc-name %problem-)
                    (:copier nil))
  "A linear optimisation problem of the 0.2.0 grammar."
  ;; the forms as given
  (variables '() :type list :read-only t)
  (constraints '() :type list :read-only t)
  (objective nil :type list :read-only t)
  (levels-given nil :type list :read-only t) ; the :levels form; NIL: the default
  ;; what the one walk of MAKE-PROBLEM derived from them
  (levels '(:strong :medium :weak) :type list :read-only t) ; in force, strongest first
  (declarations '() :type list :read-only t) ; ((name lower upper kind) ...)
  (entries '() :type list :read-only t)      ; ((id . constraint-form) ...), every constraint
  ;; every constraint in order as (id relation terms rhs level weight);
  ;; level and weight are NIL when it is required
  (constraint-rows '() :type list :read-only t)
  (rows '() :type list :read-only t)         ; required ((id relation terms rhs) ...), then bounds
  (soft-rows '() :type list :read-only t)    ; the constraint rows with a level
  (stages '() :type list :read-only t)       ; ((sense terms constant) ...), one per objective
  ;; the first objective
  (sense nil :type (member nil :minimize :maximize) :read-only t)
  (terms '() :type list :read-only t)
  (constant 0 :type rational :read-only t)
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
form FORM. Signals OPTIMIZE-SYNTAX-ERROR for anything but a name or
(name &key lower upper kind)."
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
                      (:kind (unless (member value '(:real :integer))
                               (syntax-error form "unknown kind ~S" value))
                       (setf kind value))
                      (t (syntax-error form "unknown key ~S" key))))
           (values (first form) lower upper kind)))
        (t
         (syntax-error form "not a variable: a name or (name &key lower upper kind)"))))

(defun variable-name (variable)
  "The name of a variable form: the symbol itself, or the first element."
  (values (parse-variable variable)))

(defun variable-lower (variable)
  "The lower bound of a variable form as a rational, or NIL (no bound)."
  (nth-value 1 (parse-variable variable)))

(defun variable-upper (variable)
  "The upper bound of a variable form as a rational, or NIL (no bound)."
  (nth-value 2 (parse-variable variable)))

(defun variable-kind (variable)
  "The kind of a variable form: :REAL (the default) or :INTEGER."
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

(defun read-objective (objective names)
  "The stages ((sense terms constant) ...) of OBJECTIVE: none for NIL, one
for (:minimize e) or (:maximize e), one per objective of (:lex single...)."
  (flet ((single (form)
           (unless (and (consp form)
                        (proper-list-p form)
                        (= (length form) 2)
                        (member (first form) '(:minimize :maximize)))
             (syntax-error form "not an objective: (:minimize e) or (:maximize e)"))
           (multiple-value-bind (terms constant)
               (walk-declared (second form) names)
             (list (first form) (strip-zeros terms) constant))))
    (cond ((null objective)
           '())
          ((and (consp objective) (eq (first objective) :lex))
           (unless (and (proper-list-p objective) (rest objective))
             (syntax-error objective "not a :lex objective: (:lex single single...) with at least one"))
           (mapcar #'single (rest objective)))
          (t
           (list (single objective))))))

;;; The problem

(defun make-problem (&key variables constraints objective levels)
  "A problem from its forms, validated against the 0.2.0 grammar.
VARIABLES: names or (name &key lower upper kind). CONSTRAINTS: relations
(<= e e), (>= e e), (= e e), bare, as (:constraint id relation) or as
(:constraint id relation :strength strength); a strength is :REQUIRED, a
level or (level weight). OBJECTIVE: NIL, (:minimize e), (:maximize e) or
(:lex single...). LEVELS: NIL for (:strong :medium :weak), or the problem's
own levels, strongest first. Signals OPTIMIZE-SYNTAX-ERROR for anything
else."
  (multiple-value-bind (declarations names) (read-declarations variables)
    (let ((levels-in-force (read-levels levels)))
      (multiple-value-bind (entries constraint-rows)
          (read-constraints constraints names levels-in-force)
        (let ((stages (read-objective objective names))
              ;; The forms are copied; the entries point into the copy.
              (constraints (copy-tree constraints))
              (soft-rows (remove nil constraint-rows :key #'fifth)))
          (destructuring-bind (&optional sense terms (constant 0)) (first stages)
            (%make-problem
             :variables (copy-tree variables)
             :constraints constraints
             :objective (copy-tree objective)
             :levels-given (copy-list levels)
             :levels levels-in-force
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
             :sense sense
             :terms terms
             :constant constant
             :requirements (append (list :linear)
                                   (and (find :integer declarations :key #'fourth)
                                        (list :integer))
                                   (and soft-rows
                                        (list :strengths))
                                   (and (eq (first objective) :lex)
                                        (list :lex))))))))))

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
V, C and O as given, followed by :levels L when levels were given.
READ-PROBLEM is the inverse."
  (check-type problem problem)
  (append (list :problem
                :variables (problem-variables problem)
                :constraints (problem-constraints problem)
                :objective (problem-objective problem))
          (and (%problem-levels-given problem)
               (list :levels (copy-list (%problem-levels-given problem))))))

(defun read-problem (form)
  "The problem a (:problem &key variables constraints objective levels) form
describes. Keys in any order; a missing key is NIL. Signals
OPTIMIZE-SYNTAX-ERROR as MAKE-PROBLEM does, and for any other shape or key."
  (unless (and (consp form)
               (proper-list-p form)
               (eq (first form) :problem))
    (syntax-error form "not a (:problem &key variables constraints objective levels) form"))
  (unless (evenp (length (rest form)))
    (syntax-error form "a key without a value"))
  (let ((variables '())
        (constraints '())
        (objective nil)
        (levels nil)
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
               (t (syntax-error form "unknown key ~S" key))))
    (make-problem :variables variables
                  :constraints constraints
                  :objective objective
                  :levels levels)))

(defun problem-levels (problem)
  "The levels in force for PROBLEM, strongest first: (:strong :medium :weak)
when none were given."
  (check-type problem problem)
  (copy-list (%problem-levels problem)))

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

(defun problem-objective-terms (problem)
  "Three values: the sense (:MINIMIZE, :MAXIMIZE or NIL), the terms of the
objective as LINEAR-FORM gives them, and its constant; of a :lex objective,
those of its first. No objective: NIL, NIL, 0."
  (check-type problem problem)
  (values (%problem-sense problem)
          (copy-alist (%problem-terms problem))
          (%problem-constant problem)))

(defun problem-objective-stages (problem)
  "The objectives of PROBLEM in order: ((sense terms constant) ...), one for
a single objective, one per objective of a :lex; NIL without an objective."
  (check-type problem problem)
  (copy-tree (%problem-stages problem)))

(defun problem-requirements (problem)
  "The capabilities a backend needs for PROBLEM: (:linear), then :INTEGER
when a variable has that kind, :STRENGTHS when it has a soft row and :LEX
when its objective is a (:lex ...), in that order."
  (check-type problem problem)
  (copy-list (%problem-requirements problem)))

(defun restrict-variable (form wanted)
  "The variable form FORM without the bounds whose row id, (:lower name) or
(:upper name), is not in the table WANTED. The kind stays."
  (if (symbolp form)
      form
      (let ((name (first form)))
        (cons name
              (loop for (key value) on (rest form) by #'cddr
                    unless (and (member key '(:lower :upper))
                                (not (gethash (list key name) wanted)))
                      collect key and collect value)))))

(defun restrict-problem (problem ids)
  "A problem with the variables, kinds, objective and levels of PROBLEM
whose rows, required and soft, are exactly the rows of PROBLEM with an id in
IDS (EQUAL): same ids, same order, a soft one with its strength. Unknown ids
are ignored."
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
     :levels (%problem-levels-given problem))))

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
constraints with their ids, no soft constraints and no objective. Its rows
are the rows of PROBLEM."
  (make-problem :variables (%problem-variables problem)
                :constraints (required-constraint-forms problem)
                :levels (%problem-levels-given problem)))
