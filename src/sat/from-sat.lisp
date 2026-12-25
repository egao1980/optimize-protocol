(in-package #:optimize-protocol/sat)

;;; A pseudo-Boolean MINIMIZE as a 0-1 problem. The rows and the objective are
;;; written as expressions of the grammar, a negated literal as 1 - x;
;;; MAKE-PROBLEM does the arithmetic and refuses the names it does not take.

(defun literal-expression (literal)
  "The 0/1 value of LITERAL as an expression."
  (let ((name (sat:literal-name literal)))
    (if (sat:literal-positive-p literal)
        name
        (list '- 1 name))))

(defun weighted-expression (weights literals)
  "The sum of WEIGHTS over the true ones of LITERALS as an expression."
  (cons '+ (loop for weight in weights
                 for literal in literals
                 collect (list '* weight (literal-expression literal)))))

(defun formula-relations (formula)
  "The relations that hold together exactly when FORMULA is true. Signals
OPTIMIZE-SYNTAX-ERROR for a formula outside the subset."
  (let* ((operator (sat:formula-operator formula))
         (operands (and (member operator '(:and :or :at-most))
                        (sat:formula-operands formula)))
         (literals-p (every #'sat:literal-p operands)))
    (cond ((sat:literal-p formula)
           (list (list '>= (literal-expression formula) 1)))
          ((eq operator :true)
           '())
          ((eq operator :false)
           (list '(<= 1 0)))
          ((eq operator :and)
           (loop for operand in operands
                 append (formula-relations operand)))
          ((and (eq operator :or) literals-p)
           (list (list '>= (cons '+ (mapcar #'literal-expression operands)) 1)))
          ((and (eq operator :at-most) literals-p)
           (list (list '<=
                       (weighted-expression (sat:formula-weights formula) operands)
                       (sat:formula-bound formula))))
          (t
           (error 'optimize-syntax-error
                  :form (sat:formula->sexp formula)
                  :reason "not a constant, a literal, a clause, an at-most over literals or a conjunction of those")))))

(defun check-cost (objective)
  "Signal OPTIMIZE-SYNTAX-ERROR unless OBJECTIVE is a list of (weight .
literal) with positive integer weights."
  (unless (and (listp objective)
               (null (cdr (last objective)))
               (every (lambda (term)
                        (and (consp term)
                             (typep (car term) '(integer 1))
                             (sat:literal-p (cdr term))))
                      objective))
    (error 'optimize-syntax-error
           :form objective
           :reason "not a list of (weight . literal) with positive integer weights")))

(defun pseudo-boolean-problem (formula objective)
  "The 0-1 problem of the sat-protocol FORMULA and OBJECTIVE, a list of
(weight . literal) or NIL for none: a :BOOLEAN variable per SAT variable of
either, satisfied exactly when FORMULA is true, and an objective to minimise
that is the SAT cost. FORMULA is a constant, a literal, a clause, an at-most
over literals or a conjunction of those; anything else, a malformed OBJECTIVE
and a SAT variable whose name is not one of the grammar signal
OPTIMIZE-SYNTAX-ERROR."
  (check-cost objective)
  (let ((literals (mapcar #'cdr objective)))
    (make-problem
     :variables (loop for name in (remove-duplicates
                                   (append (sat:formula-variables formula)
                                           (mapcar #'sat:literal-name literals))
                                   :test #'equal :from-end t)
                      collect (list name :kind :boolean))
     :constraints (formula-relations formula)
     :objective (and objective
                     (list :minimize
                           (weighted-expression (mapcar #'car objective) literals))))))
