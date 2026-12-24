(in-package #:optimize-protocol)

;;; The problem: three forms, validated and normalised once by MAKE-PROBLEM.
;;;
;;; A problem is immutable. Its slots are read-only, the forms are copied on
;;; the way in, and every exported reader returns a fresh copy, so nothing a
;;; caller holds shares structure with the problem. Code in this system
;;; reads the slots directly and must not modify what it finds there.

(defstruct (problem (:constructor %make-problem)
                    (:conc-name %problem-)
                    (:copier nil))
  "A linear optimisation problem of the 0.1.0 grammar."
  ;; the forms as given
  (variables '() :type list :read-only t)
  (constraints '() :type list :read-only t)
  (objective nil :type list :read-only t)
  ;; what the one walk of MAKE-PROBLEM derived from them
  (declarations '() :type list :read-only t) ; ((name lower upper kind) ...)
  (entries '() :type list :read-only t)      ; ((id . constraint-form) ...)
  (rows '() :type list :read-only t)         ; ((id relation terms rhs) ...)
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

(defun constraint-id-p (object)
  "True when OBJECT can be the id of a constraint: a non-NIL symbol or a
non-negative integer."
  (or (and (symbolp object) object)
      (typep object '(integer 0))))

(defun explicit-constraint-p (form)
  "True when the constraint form FORM is written (:constraint ...)."
  (and (consp form) (eq (first form) :constraint)))

(defun read-constraints (constraints names)
  "Two values: the entries ((id . form) ...) and the rows of CONSTRAINTS,
both in order. The id is the explicit one, else the 0-based position."
  (unless (proper-list-p constraints)
    (syntax-error constraints "the constraints are not a list"))
  (let ((ids (make-hash-table :test 'eql))
        (entries '())
        (rows '()))
    (loop for form in constraints
          for position from 0
          do (let ((id position)
                   (relation form))
               (when (explicit-constraint-p form)
                 (unless (and (proper-list-p form) (= (length form) 3))
                   (syntax-error form "not of the shape (:constraint id relation)"))
                 (setf id (second form)
                       relation (third form))
                 (unless (constraint-id-p id)
                   (syntax-error id "not an id: a non-NIL symbol or a non-negative integer")))
               (when (gethash id ids)
                 (syntax-error form "the id ~S is used twice" id))
               (setf (gethash id ids) t)
               (multiple-value-bind (symbol terms rhs) (read-relation relation names)
                 (push (cons id form) entries)
                 (push (list id symbol terms rhs) rows))))
    (values (nreverse entries) (nreverse rows))))

(defun bound-rows (declarations)
  "The rows of the bounds: per variable in order, lower then upper."
  (loop for (name lower upper) in declarations
        when lower
          collect (list (list :lower name) '>= (list (cons name 1)) lower)
        when upper
          collect (list (list :upper name) '<= (list (cons name 1)) upper)))

(defun read-objective (objective names)
  "Three values for OBJECTIVE, NIL, (:minimize e) or (:maximize e): the
sense, the terms and the constant. NIL: NIL, NIL, 0."
  (cond ((null objective)
         (values nil '() 0))
        ((and (consp objective)
              (proper-list-p objective)
              (= (length objective) 2)
              (member (first objective) '(:minimize :maximize)))
         (multiple-value-bind (terms constant)
             (walk-declared (second objective) names)
           (values (first objective) (strip-zeros terms) constant)))
        (t
         (syntax-error objective "not an objective: NIL, (:minimize e) or (:maximize e)"))))

;;; The problem

(defun make-problem (&key variables constraints objective levels)
  "A problem from its forms, validated against the 0.1.0 grammar.
VARIABLES: names or (name &key lower upper kind). CONSTRAINTS: relations
(<= e e), (>= e e), (= e e), bare or as (:constraint id relation).
OBJECTIVE: NIL, (:minimize e) or (:maximize e). Signals
OPTIMIZE-SYNTAX-ERROR for anything else."
  ;; 0.2.0 contract stub: LEVELS is accepted and not implemented.
  (when levels
    (not-implemented 'make-problem))
  (multiple-value-bind (declarations names) (read-declarations variables)
    (multiple-value-bind (entries rows) (read-constraints constraints names)
      (multiple-value-bind (sense terms constant) (read-objective objective names)
        ;; The forms are copied; the entries point into the copy.
        (let ((constraints (copy-tree constraints)))
          (%make-problem
           :variables (copy-tree variables)
           :constraints constraints
           :objective (copy-tree objective)
           :declarations declarations
           :entries (loop for (id) in entries
                          for form in constraints
                          collect (cons id form))
           :rows (append rows (bound-rows declarations))
           :sense sense
           :terms terms
           :constant constant
           :requirements (if (find :integer declarations :key #'fourth)
                             '(:linear :integer)
                             '(:linear))))))))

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
V, C and O as given. READ-PROBLEM is the inverse."
  (list :problem
        :variables (problem-variables problem)
        :constraints (problem-constraints problem)
        :objective (problem-objective problem)))

(defun read-problem (form)
  "The problem a (:problem &key variables constraints objective) form
describes. Keys in any order; a missing key is NIL. Signals
OPTIMIZE-SYNTAX-ERROR as MAKE-PROBLEM does, and for any other shape or key."
  (unless (and (consp form)
               (proper-list-p form)
               (eq (first form) :problem))
    (syntax-error form "not a (:problem &key variables constraints objective) form"))
  (unless (evenp (length (rest form)))
    (syntax-error form "a key without a value"))
  (let ((variables '())
        (constraints '())
        (objective nil)
        (seen '()))
    (loop for (key value) on (rest form) by #'cddr
          do (when (member key seen)
               (syntax-error form "the key ~S is given twice" key))
             (push key seen)
             (case key
               (:variables (setf variables value))
               (:constraints (setf constraints value))
               (:objective (setf objective value))
               (t (syntax-error form "unknown key ~S" key))))
    (make-problem :variables variables
                  :constraints constraints
                  :objective objective)))

;;; Normal forms

(defun problem-rows (problem)
  "The rows of PROBLEM: ((id relation terms rhs) ...), each reading
\"sum of terms RELATION rhs\". One row per constraint, in order (lhs - rhs as
a linear form, the constant moved to the right), then per variable in order
((:lower x) >= ((x . 1)) L) and ((:upper x) <= ((x . 1)) U) where bounded."
  (check-type problem problem)
  (copy-tree (%problem-rows problem)))

(defun problem-objective-terms (problem)
  "Three values: the sense (:MINIMIZE, :MAXIMIZE or NIL), the terms of the
objective as LINEAR-FORM gives them, and its constant. No objective: NIL,
NIL, 0."
  (check-type problem problem)
  (values (%problem-sense problem)
          (copy-alist (%problem-terms problem))
          (%problem-constant problem)))

(defun problem-requirements (problem)
  "The capabilities a backend needs for PROBLEM: (:linear), or
(:linear :integer) when a variable has kind :INTEGER."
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
  "A problem with the variables, kinds and objective of PROBLEM whose rows
are exactly the rows of PROBLEM with an id in IDS (EQUAL): same ids, same
order. Unknown ids are ignored."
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
     :objective (%problem-objective problem))))
