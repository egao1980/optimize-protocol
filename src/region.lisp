(in-package #:optimize-protocol)

;;; The region of a problem (0.6.0): the points that satisfy every row of
;;; PROBLEM-ROWS, every variable read as real. IMPLIED-BOUNDS, ENTAILS-P and
;;; PROJECT ask about it; CHECK-ENTAILMENT checks the evidence of ENTAILS-P.
;;; The objective, the levels and the soft constraints play no part.
;;;
;;; This is the contract commit: the surface with its final lambda lists, and
;;; nothing behind it. The generic functions have no methods yet.

(defun not-implemented (name)
  (error "~S is not implemented in the contract commit" name))

(defun problem-region (problem)
  "The region of PROBLEM as a problem: its variables in order with their
bounds, every one read as real (a Boolean keeps its range as bounds), its
required constraints with their ids, no soft constraints, no levels and no
objective. Its rows are the rows of PROBLEM."
  (declare (ignore problem))
  (not-implemented 'problem-region))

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

(defun implied-bounds (problem expression &key backend budget)
  "Three values: the least and the greatest value the linear EXPRESSION
takes on the region of PROBLEM, each a rational, or NIL for none on that
side, and the status :BOUNDS, :INFEASIBLE or :BUDGET. BACKEND as in SOLVE;
it must declare :LINEAR and :EXACT."
  (declare (ignore problem expression backend budget))
  (not-implemented 'implied-bounds))

(defun entails-p (problem constraint &key backend budget)
  "Three values: true when every point of the region of PROBLEM satisfies
CONSTRAINT, a relation or (:constraint id relation); the evidence, or NIL
when the backend gives none; and T, or NIL when the budget ran out.
BACKEND as in SOLVE; it must declare :LINEAR and :EXACT."
  (declare (ignore problem constraint backend budget))
  (not-implemented 'entails-p))

(defun check-entailment (problem constraint evidence)
  "Check EVIDENCE, the second value of ENTAILS-P, against PROBLEM and
CONSTRAINT: T, or NIL and a reason. Exact rational arithmetic, no backend,
no search."
  (declare (ignore problem constraint evidence))
  (not-implemented 'check-entailment))

(defun project (problem variables &key backend budget)
  "Two values: the canonical problem over VARIABLES, names of variables of
PROBLEM, whose region is the projection of the region of PROBLEM onto them,
and the status :PROJECTED, :INFEASIBLE or :BUDGET (then the first value is
NIL). BACKEND as in SOLVE; it must declare :LINEAR and :EXACT."
  (declare (ignore problem variables backend budget))
  (not-implemented 'project))
