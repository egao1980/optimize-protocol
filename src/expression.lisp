(in-package #:optimize-protocol)

;;; Expressions of the 0.1.0 grammar and the one walk that reads them.
;;;
;;;   e ::= real | name | (+ e...) | (- e e...) | (* e...) | (/ e d...)
;;;
;;; WALK-EXPRESSION is the only place the expression grammar is known:
;;; LINEAR-FORM, the rows and the objective all go through it.

(defun syntax-error (form reason &rest arguments)
  "Signal OPTIMIZE-SYNTAX-ERROR for FORM, the innermost offending form.
REASON is a format control for ARGUMENTS."
  (error 'optimize-syntax-error
         :form form
         :reason (apply #'format nil reason arguments)))

(defun proper-list-p (object)
  "True when OBJECT is a list that ends in NIL and is not circular."
  (and (listp object)
       (handler-case (list-length object)
         (type-error () nil))
       t))

(defun name-p (object)
  "True when OBJECT can name a variable: a symbol, not NIL, not a keyword."
  (and (symbolp object) object (not (keywordp object))))

(defun finite-float-p (float)
  "True when FLOAT is neither an infinity nor a NaN."
  (declare (type float float))
  ;; Compare with the largest finite float of FLOAT's own format. A NaN
  ;; compares false, or traps where the invalid-operation trap is enabled.
  ;; No arithmetic on FLOAT: a (zerop (- x x)) test accepted infinities on
  ;; SBCL 2.6.7 (Linux and Windows CI).
  (let ((limit (cond ((typep float 'double-float) most-positive-double-float)
                     ((typep float 'single-float) most-positive-single-float)
                     ((typep float 'short-float) most-positive-short-float)
                     (t most-positive-long-float))))
    (handler-case (and (<= float limit) (<= (- limit) float))
      (arithmetic-error () nil))))

(defun exact-number (object)
  "OBJECT as a rational: a rational as it is, a finite float as its exact
value. NIL for anything else (a complex number, an infinity, a NaN, not a
number)."
  (typecase object
    (rational object)
    (float (and (finite-float-p object) (rational object)))
    (t nil)))

(defun read-number (object form)
  "OBJECT as a rational, or an OPTIMIZE-SYNTAX-ERROR on FORM."
  (or (exact-number object)
      (syntax-error form "~S is not a finite real number" object)))

;;; Terms are an alist ((name . coefficient) ...) in order of first
;;; occurrence. During the walk a coefficient may be zero: that keeps the
;;; order, and it keeps "mentions a variable" a matter of syntax, so
;;; (* (- x x) y) is a product of two variables. STRIP-ZEROS runs once, at
;;; the end. Every function here returns fresh conses.

(defun scale-terms (terms factor)
  (loop for (name . coefficient) in terms
        collect (cons name (* coefficient factor))))

(defun add-terms (terms more &optional (factor 1))
  "TERMS plus FACTOR times MORE, names in order of first occurrence."
  (let ((sum (scale-terms terms 1)))
    (loop for (name . coefficient) in more
          for cell = (assoc name sum)
          do (if cell
                 (incf (cdr cell) (* coefficient factor))
                 (setf sum (nconc sum (list (cons name (* coefficient factor)))))))
    sum))

(defun strip-zeros (terms)
  (remove 0 terms :key #'cdr))

(defun walk-expression (expression)
  "Two values: the terms of EXPRESSION, zero coefficients kept, and its
constant. Signals OPTIMIZE-SYNTAX-ERROR outside the grammar."
  (cond ((numberp expression)
         (values '() (read-number expression expression)))
        ((name-p expression)
         (values (list (cons expression 1)) 0))
        ((and (consp expression) (proper-list-p expression))
         (walk-application expression))
        (t
         (syntax-error expression "not a real number, a name or an operator form"))))

(defun walk-application (form)
  "WALK-EXPRESSION for FORM, a proper list (operator argument...)."
  (let ((operator (first form))
        (arguments (rest form)))
    (case operator
      (+ (walk-sum arguments))
      (- (when (null arguments)
           (syntax-error form "- needs an argument"))
       (multiple-value-bind (terms constant) (walk-expression (first arguments))
         (if (null (rest arguments))
             (values (scale-terms terms -1) (- constant))
             (multiple-value-bind (more-terms more-constant)
                 (walk-sum (rest arguments))
               (values (add-terms terms more-terms -1)
                       (- constant more-constant))))))
      (* (walk-product form arguments))
      (/ (when (null arguments)
           (syntax-error form "/ needs an argument"))
       ;; (/ d) is the reciprocal, as (- e) is the negation.
       (if (null (rest arguments))
           (values '() (/ (walk-divisor form (first arguments))))
           (multiple-value-bind (terms constant) (walk-expression (first arguments))
             (dolist (argument (rest arguments))
               (let ((divisor (walk-divisor form argument)))
                 (setf terms (scale-terms terms (/ divisor))
                       constant (/ constant divisor))))
             (values terms constant))))
      (t (syntax-error form "unknown operator ~S" operator)))))

(defun walk-sum (expressions)
  (let ((terms '())
        (constant 0))
    (dolist (expression expressions)
      (multiple-value-bind (more-terms more-constant) (walk-expression expression)
        (setf terms (add-terms terms more-terms))
        (incf constant more-constant)))
    (values terms constant)))

(defun walk-product (form factors)
  "The product of FACTORS, of which at most one may mention a variable."
  (let ((terms '())
        (constant 1))
    (dolist (factor factors)
      (multiple-value-bind (factor-terms factor-constant) (walk-expression factor)
        (cond ((null factor-terms)
               (setf terms (scale-terms terms factor-constant)
                     constant (* constant factor-constant)))
              ((null terms)
               ;; so far a constant k: k (t + c) = k t + k c
               (setf terms (scale-terms factor-terms constant)
                     constant (* constant factor-constant)))
              (t
               (syntax-error form "a product of two factors that mention a variable")))))
    (values terms constant)))

(defun walk-divisor (form divisor)
  "The value of DIVISOR, which must be a constant and not zero. FORM is the
division it stands in."
  (multiple-value-bind (terms constant) (walk-expression divisor)
    (cond (terms (syntax-error form "the divisor ~S mentions a variable" divisor))
          ((zerop constant) (syntax-error form "division by zero"))
          (t constant))))

(defun linear-form (expression)
  "EXPRESSION as a linear form. Two values: the terms ((name . coefficient)
...) in order of first occurrence with no zero coefficient, and the constant.
Numbers are exact: a float is read as (rational x). Signals
OPTIMIZE-SYNTAX-ERROR for an expression that is not linear."
  (multiple-value-bind (terms constant) (walk-expression expression)
    (values (strip-zeros terms) constant)))
