(in-package #:optimize-protocol)

;;; Expressions of the grammar and the one walk that reads them.
;;;
;;;   q ::= real | name | (+ q...) | (- q q...) | (* q...) | (/ q d...) | (square q)
;;;
;;; of degree at most 2. WALK-POLYNOMIAL is the only place the expression
;;; grammar is known: QUADRATIC-FORM and the objectives read its values as
;;; they are; WALK-EXPRESSION, and through it LINEAR-FORM and the rows,
;;; refuse a quadratic term that is left when everything has cancelled.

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

(defun finite-real-p (object)
  "True when OBJECT is a real number with an exact value: a rational or a
finite float. False for an infinity, a NaN and anything that is no real.
What is read with RATIONAL is tested with this first, so that a number that
has no rational is a condition of the protocol's and never a raw arithmetic
error."
  (and (realp object) (exact-number object) t))

(deftype finite-real ()
  "A real number with an exact value: a rational or a finite float."
  '(and real (satisfies finite-real-p)))

(defun read-number (object form)
  "OBJECT as a rational, or an OPTIMIZE-SYNTAX-ERROR on FORM."
  (or (exact-number object)
      (syntax-error form "~S is not a finite real number" object)))

;;; Terms are an alist ((name . coefficient) ...) in order of first
;;; occurrence. During the walk a coefficient may be zero: that keeps the
;;; order, and it keeps every name the expression mentions in the terms,
;;; one that only occurs in a product included: (* x y) has the terms
;;; ((x . 0) (y . 0)). So the terms are also the ranks of the names, and
;;; what is checked against the declarations. STRIP-ZEROS runs once, at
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

;;; The quadratic part is an alist (((x . y) . coefficient) ...): the whole
;;; coefficient of the product x.y, of x squared for (x . x). During the
;;; walk a pair is in the order it was first met and (x . y) and (y . x)
;;; are one key; zeros are kept. ORDER-QUADRATIC runs once, at the end.

(defun square-operator-p (operator)
  "True when OPERATOR is a symbol named SQUARE, in any package."
  (and (symbolp operator)
       (string= (symbol-name operator) "SQUARE")))

(defun pair-cell (quadratic first second)
  "The entry of QUADRATIC for the product of the names FIRST and SECOND, in
either order; NIL when it has none."
  (find-if (lambda (pair)
             (or (and (eq (car pair) first) (eq (cdr pair) second))
                 (and (eq (car pair) second) (eq (cdr pair) first))))
           quadratic :key #'car))

(defun add-quadratic (quadratic more &optional (factor 1))
  "QUADRATIC plus FACTOR times MORE, pairs in order of first occurrence."
  (let ((sum (loop for ((first . second) . coefficient) in quadratic
                   collect (cons (cons first second) coefficient))))
    (loop for ((first . second) . coefficient) in more
          for cell = (pair-cell sum first second)
          do (if cell
                 (incf (cdr cell) (* coefficient factor))
                 (setf sum (nconc sum (list (cons (cons first second)
                                                  (* coefficient factor)))))))
    sum))

(defun scale-quadratic (quadratic factor)
  (add-quadratic '() quadratic factor))

(defun multiply-terms (terms more)
  "The product of the linear parts TERMS and MORE as a quadratic part."
  (let ((product '()))
    (loop for (first . coefficient) in terms
          do (loop for (second . more-coefficient) in more
                   do (setf product
                            (add-quadratic product
                                           (list (cons (cons first second)
                                                       (* coefficient more-coefficient)))))))
    product))

(defun multiply-polynomials (form quadratic terms constant degree
                             more-quadratic more-terms more-constant more-degree)
  "The product of two walked expressions, as four values like theirs. The
degree is the sum of the two, read off the forms and not off what is left
of them: FORM, the product, is refused when it passes 2."
  (when (> (+ degree more-degree) 2)
    (syntax-error form "the degree is above 2"))
  ;; (Q + t + k)(Q' + t' + k') with nothing of a degree above 2: one of Q, Q'
  ;; is empty whenever the other side mentions a variable.
  (values (add-quadratic (add-quadratic (scale-quadratic quadratic more-constant)
                                        more-quadratic constant)
                         (multiply-terms terms more-terms))
          (add-terms (scale-terms terms more-constant) more-terms constant)
          (* constant more-constant)
          (+ degree more-degree)))

(defun order-quadratic (quadratic terms)
  "QUADRATIC in its normal form: no zero coefficient, each pair with its
earlier name first, the pairs sorted by the rank of their first name, then
of their second. The rank of a name is its position in TERMS, the terms of
the same walk."
  (flet ((rank (name)
           (position name terms :key #'car)))
    (sort (loop for ((first . second) . coefficient) in quadratic
                unless (zerop coefficient)
                  collect (cons (if (<= (rank first) (rank second))
                                    (cons first second)
                                    (cons second first))
                                coefficient))
          (lambda (pair other)
            (let ((rank (rank (car pair)))
                  (other-rank (rank (car other))))
              (or (< rank other-rank)
                  (and (= rank other-rank)
                       (< (rank (cdr pair)) (rank (cdr other)))))))
          :key #'car)))

(defun walk-polynomial (expression)
  "Four values: the quadratic part of EXPRESSION, its terms and its constant,
zero coefficients kept, and its degree: 0 for a number, 1 for a name, of a
sum the largest of its arguments', of a product their sum, of a quotient
that of what is divided, of a square twice that of what is squared. The
terms have every name EXPRESSION mentions, in order of first occurrence.
Signals OPTIMIZE-SYNTAX-ERROR outside the grammar and for a degree above 2."
  (cond ((numberp expression)
         (values '() '() (read-number expression expression) 0))
        ((name-p expression)
         (values '() (list (cons expression 1)) 0 1))
        ((and (consp expression) (proper-list-p expression))
         (walk-application expression))
        (t
         (syntax-error expression "not a real number, a name or an operator form"))))

(defun walk-expression (expression)
  "Two values: the terms of EXPRESSION, zero coefficients kept, and its
constant. Signals OPTIMIZE-SYNTAX-ERROR outside the grammar, and for an
expression whose normal form keeps a quadratic term."
  (multiple-value-bind (quadratic terms constant) (walk-polynomial expression)
    (when (find-if-not #'zerop quadratic :key #'cdr)
      (syntax-error expression "a quadratic term is left: only an objective may have one"))
    (values terms constant)))

(defun walk-application (form)
  "WALK-POLYNOMIAL for FORM, a proper list (operator argument...)."
  (let ((operator (first form))
        (arguments (rest form)))
    (cond
      ((eq operator '+)
       (walk-sum arguments))
      ((eq operator '-)
       (when (null arguments)
         (syntax-error form "- needs an argument"))
       (multiple-value-bind (quadratic terms constant degree)
           (walk-polynomial (first arguments))
         (if (null (rest arguments))
             (values (scale-quadratic quadratic -1) (scale-terms terms -1)
                     (- constant) degree)
             (multiple-value-bind (more-quadratic more-terms more-constant more-degree)
                 (walk-sum (rest arguments))
               (values (add-quadratic quadratic more-quadratic -1)
                       (add-terms terms more-terms -1)
                       (- constant more-constant)
                       (max degree more-degree))))))
      ((eq operator '*)
       (walk-product form arguments))
      ((eq operator '/)
       (when (null arguments)
         (syntax-error form "/ needs an argument"))
       ;; (/ d) is the reciprocal, as (- e) is the negation.
       (if (null (rest arguments))
           (values '() '() (/ (walk-divisor form (first arguments))) 0)
           (multiple-value-bind (quadratic terms constant degree)
               (walk-polynomial (first arguments))
             (dolist (argument (rest arguments))
               (let ((divisor (walk-divisor form argument)))
                 (setf quadratic (scale-quadratic quadratic (/ divisor))
                       terms (scale-terms terms (/ divisor))
                       constant (/ constant divisor))))
             (values quadratic terms constant degree))))
      ((square-operator-p operator)
       (unless (and arguments (null (rest arguments)))
         (syntax-error form "square takes exactly one argument"))
       (multiple-value-bind (quadratic terms constant degree)
           (walk-polynomial (first arguments))
         (multiply-polynomials form
                               quadratic terms constant degree
                               quadratic terms constant degree)))
      (t
       (syntax-error form "unknown operator ~S" operator)))))

(defun walk-sum (expressions)
  "The sum of EXPRESSIONS: its degree is the largest of theirs, 0 for none."
  (let ((quadratic '())
        (terms '())
        (constant 0)
        (degree 0))
    (dolist (expression expressions)
      (multiple-value-bind (more-quadratic more-terms more-constant more-degree)
          (walk-polynomial expression)
        (setf quadratic (add-quadratic quadratic more-quadratic)
              terms (add-terms terms more-terms)
              degree (max degree more-degree))
        (incf constant more-constant)))
    (values quadratic terms constant degree)))

(defun walk-product (form factors)
  "The product of FACTORS, folded from the left: its degree is the sum of
theirs, and FORM is refused when that passes 2."
  (let ((quadratic '())
        (terms '())
        (constant 1)
        (degree 0))
    (dolist (factor factors)
      (multiple-value-bind (factor-quadratic factor-terms factor-constant factor-degree)
          (walk-polynomial factor)
        (multiple-value-setq (quadratic terms constant degree)
                             (multiply-polynomials form
                                                   quadratic terms constant degree
                                                   factor-quadratic factor-terms factor-constant
                                                   factor-degree))))
    (values quadratic terms constant degree)))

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
OPTIMIZE-SYNTAX-ERROR for an expression that is not linear: outside the
grammar, of a degree above 2, or with a quadratic term left in its normal
form. Quadratic terms that cancel are dropped: (- (square x) (* x x)) is 0."
  (multiple-value-bind (terms constant) (walk-expression expression)
    (values (strip-zeros terms) constant)))

(defun quadratic-form (expression)
  "EXPRESSION as a quadratic form: the sum of q.x.y over its pairs, plus the
terms, plus the constant. Three values. The quadratic part, (((x . y) .
coefficient) ...): the whole coefficient of each product, of x squared for
(x . x), no zero coefficient; names are ranked by first occurrence in
EXPRESSION, a pair has its earlier name first, and the pairs are sorted by
the rank of their first name, then of their second. The terms ((name .
coefficient) ...) in rank order with no zero coefficient, and the constant.
Of an expression with no quadratic term left: NIL and the values of
LINEAR-FORM. Signals OPTIMIZE-SYNTAX-ERROR outside the grammar and for a
degree above 2, which is read off the form before anything cancels."
  (multiple-value-bind (quadratic terms constant) (walk-polynomial expression)
    (values (order-quadratic quadratic terms) (strip-zeros terms) constant)))
