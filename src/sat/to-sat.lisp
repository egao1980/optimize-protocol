(in-package #:optimize-protocol/sat)

;;; A 0-1 problem as formulas. A problem variable is the SAT variable of its
;;; name, true for 1. sat-protocol weighs literals with positive integers, so
;;; a sum is scaled by the lcm of its denominators, and a term with a negative
;;; coefficient moves to the negated literal: a x = a + |a| (not x).

(defun denominators-lcm (numbers)
  (reduce #'lcm numbers :key #'denominator :initial-value 1))

(defun weigh-literals (terms factor)
  "Two values for FACTOR times the sum of TERMS, ((name . coefficient) ...),
whose coefficients FACTOR makes integers: ((weight . literal) ...) with
positive weights, and the offset; the sum is that of the weights of the true
literals plus the offset."
  (let ((offset 0))
    (values (loop for (name . coefficient) in terms
                  for weight = (* factor coefficient)
                  for literal = (sat:sat-var name)
                  if (plusp weight)
                    collect (cons weight literal)
                  else if (minusp weight)
                    collect (cons (- weight) (sat:sat-not literal))
                    and do (incf offset weight))
            offset)))

(defun at-most-formula (terms rhs sign)
  "The formula of SIGN times the sum of TERMS <= SIGN times RHS."
  (let ((factor (* sign (denominators-lcm (cons rhs (mapcar #'cdr terms))))))
    (multiple-value-bind (weighted offset) (weigh-literals terms factor)
      (sat:sat-pb-at-most weighted (- (* factor rhs) offset)))))

(defun row-formula (relation terms rhs)
  "The formula that is true exactly when the row \"sum of TERMS RELATION RHS\"
holds."
  (ecase relation
    (<= (at-most-formula terms rhs 1))
    (>= (at-most-formula terms rhs -1))
    (= (sat:sat-and (at-most-formula terms rhs 1)
                    (at-most-formula terms rhs -1)))))

(defun stage-cost (sense terms constant)
  "Two values for one objective: what to minimise, ((weight . literal) ...),
and the map (factor . offset) from its cost back to the objective."
  (let* ((sign (ecase sense (:minimize 1) (:maximize -1)))
         (scale (* sign (denominators-lcm (mapcar #'cdr terms)))))
    (multiple-value-bind (weighted offset) (weigh-literals terms scale)
      (values weighted
              (cons (/ scale) (+ (/ offset scale) constant))))))

(defparameter *capabilities* '(:linear :integer :exact :lex :core)
  "What the bridge declares. No :STRENGTHS: the stages add an error variable
per soft row, which is not a 0-1 variable.")

(defun problem-pseudo-boolean (problem)
  "The SAT side of the 0-1 problem PROBLEM, as data: a PSEUDO-BOOLEAN.
Signals OPTIMIZE-NOT-ZERO-ONE when a variable is not 0-1, and
OPTIMIZE-UNSUPPORTED for what the bridge does not declare, as a soft row or a
quadratic objective: nothing of a problem is dropped."
  (multiple-value-bind (variable reason) (first-not-zero-one problem)
    (when variable
      (error 'optimize-not-zero-one :backend nil :missing nil
                                    :variable variable :reason reason)))
  (let ((missing (remove-if (lambda (requirement)
                              (member requirement *capabilities*))
                            (problem-requirements problem))))
    (when missing
      (error 'optimize-unsupported :backend nil :missing missing)))
  (let ((named (loop for (id relation terms rhs) in (problem-rows problem)
                     collect (cons id (row-formula relation terms rhs))))
        (parts '())
        (cost-maps '()))
    (loop for (sense terms constant) in (problem-objective-stages problem)
          do (multiple-value-bind (part cost-map) (stage-cost sense terms constant)
               (push part parts)
               (push cost-map cost-maps)))
    (setf parts (nreverse parts))
    (make-instance 'pseudo-boolean
                   :names (mapcar #'variable-name (problem-variables problem))
                   :formula (sat:sat-and* (mapcar #'cdr named))
                   :named named
                   ;; a :lex keeps its empty parts, so that the costs line up
                   :objective (if (eq (first (problem-objective problem)) :lex)
                                  (cons :lex parts)
                                  (first parts))
                   :cost-maps (nreverse cost-maps))))

(defun lex-objective-p (pseudo-boolean)
  "True when the objective of PSEUDO-BOOLEAN is a (:lex part...)."
  (eq (first (pseudo-boolean-objective pseudo-boolean)) :lex))

(defun pseudo-boolean-values (pseudo-boolean model)
  "The values ((name . 0|1) ...) of MODEL, ((name . boolean) ...), for every
variable of the problem in declaration order. A variable that MODEL does not
name is in no formula, so it is free: 0."
  (loop for name in (pseudo-boolean-names pseudo-boolean)
        collect (cons name (if (cdr (assoc name model)) 1 0))))

(defun pseudo-boolean-cost (pseudo-boolean cost)
  "The objective of the problem at the SAT cost COST, exactly; of a :lex
objective a list, for the list of costs COST. NIL for a problem without an
objective; a constant objective has the cost 0."
  (flet ((objective (cost-map cost)
           (+ (* (car cost-map) cost) (cdr cost-map))))
    (let ((cost-maps (pseudo-boolean-cost-maps pseudo-boolean)))
      (cond ((null cost-maps) nil)
            ((lex-objective-p pseudo-boolean)
             (mapcar #'objective cost-maps cost))
            (t
             (objective (first cost-maps) cost))))))
