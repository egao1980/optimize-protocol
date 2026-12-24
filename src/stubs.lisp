(in-package #:optimize-protocol)

;;; Contract stubs for optimize-protocol 0.1.0. Every exported operator is
;;; here with its lambda list and docstring; the bodies signal a plain ERROR.
;;; The implementation replaces the bodies and may reorganise the files under
;;; src/. The contract is the "OP0 contract" section of cl-stack
;;; docs/capabilities/optimize.md.

(defun not-implemented (name)
  (error "optimize-protocol: ~S is not implemented" name))

;;; The problem (immutable)

(defun make-problem (&key variables constraints objective)
  "A problem from its forms, validated against the 0.1.0 grammar.
VARIABLES: names or (name &key lower upper kind). CONSTRAINTS: relations
(<= e e), (>= e e), (= e e), bare or as (:constraint id relation).
OBJECTIVE: NIL, (:minimize e) or (:maximize e). Signals
OPTIMIZE-SYNTAX-ERROR for anything else."
  (declare (ignore variables constraints objective))
  (not-implemented 'make-problem))

(defun problem-variables (problem)
  "The variable forms of PROBLEM, as given."
  (declare (ignore problem))
  (not-implemented 'problem-variables))

(defun problem-constraints (problem)
  "The constraint forms of PROBLEM, as given."
  (declare (ignore problem))
  (not-implemented 'problem-constraints))

(defun problem-objective (problem)
  "The objective form of PROBLEM, as given; NIL when it has none."
  (declare (ignore problem))
  (not-implemented 'problem-objective))

(defun problem-form (problem)
  "PROBLEM as data: (:problem :variables V :constraints C :objective O), with
V, C and O as given. READ-PROBLEM is the inverse."
  (declare (ignore problem))
  (not-implemented 'problem-form))

(defun read-problem (form)
  "The problem a (:problem &key variables constraints objective) form
describes. Keys in any order; a missing key is NIL. Signals
OPTIMIZE-SYNTAX-ERROR as MAKE-PROBLEM does, and for any other shape or key."
  (declare (ignore form))
  (not-implemented 'read-problem))

(defun variable-name (variable)
  "The name of a variable form: the symbol itself, or the first element."
  (declare (ignore variable))
  (not-implemented 'variable-name))

(defun variable-lower (variable)
  "The lower bound of a variable form as a rational, or NIL (no bound)."
  (declare (ignore variable))
  (not-implemented 'variable-lower))

(defun variable-upper (variable)
  "The upper bound of a variable form as a rational, or NIL (no bound)."
  (declare (ignore variable))
  (not-implemented 'variable-upper))

(defun variable-kind (variable)
  "The kind of a variable form: :REAL (the default) or :INTEGER."
  (declare (ignore variable))
  (not-implemented 'variable-kind))

;;; Normal forms

(defun linear-form (expression)
  "EXPRESSION as a linear form. Two values: the terms ((name . coefficient)
...) in order of first occurrence with no zero coefficient, and the constant.
Numbers are exact: a float is read as (rational x). Signals
OPTIMIZE-SYNTAX-ERROR for an expression that is not linear."
  (declare (ignore expression))
  (not-implemented 'linear-form))

(defun problem-rows (problem)
  "The rows of PROBLEM: ((id relation terms rhs) ...), each reading
\"sum of terms RELATION rhs\". One row per constraint, in order (lhs - rhs as
a linear form, the constant moved to the right), then per variable in order
((:lower x) >= ((x . 1)) L) and ((:upper x) <= ((x . 1)) U) where bounded."
  (declare (ignore problem))
  (not-implemented 'problem-rows))

(defun problem-objective-terms (problem)
  "Three values: the sense (:MINIMIZE, :MAXIMIZE or NIL), the terms of the
objective as LINEAR-FORM gives them, and its constant. No objective: NIL,
NIL, 0."
  (declare (ignore problem))
  (not-implemented 'problem-objective-terms))

(defun problem-requirements (problem)
  "The capabilities a backend needs for PROBLEM: (:linear), or
(:linear :integer) when a variable has kind :INTEGER."
  (declare (ignore problem))
  (not-implemented 'problem-requirements))

(defun restrict-problem (problem ids)
  "A problem with the variables, kinds and objective of PROBLEM whose rows
are exactly the rows of PROBLEM with an id in IDS (EQUAL): same ids, same
order. Unknown ids are ignored."
  (declare (ignore problem ids))
  (not-implemented 'restrict-problem))

;;; Solving

(defvar *optimize-backend* nil
  "The default backend: NIL until a backend system is loaded or the caller
binds it.")

(defun default-backend ()
  "The backend SOLVE uses when none is given: the value of
*OPTIMIZE-BACKEND*."
  (not-implemented 'default-backend))

(defgeneric backend-solve (backend problem &key budget)
  (:documentation "Solve PROBLEM with BACKEND and answer with MAKE-SOLUTION.
BUDGET is NIL or a number of steps; before a step that would pass it the
backend calls SIGNAL-BUDGET-EXCEEDED, and answers with a :BUDGET solution
when that returns NIL."))

(defgeneric backend-capabilities (backend)
  (:documentation "What BACKEND can do: a subset of (:linear :integer :exact
:duals :certificate :core)."))

(defgeneric backend-infeasible-core (backend problem &key minimal)
  (:documentation "Two values: the ids of rows of PROBLEM that cannot hold
together, in row order, and T; or NIL and NIL when PROBLEM is feasible. With
MINIMAL the core is irreducible. The default method solves with BACKEND,
starts from the rows with a non-zero Farkas multiplier (all rows when the
backend gives no certificate) and, for MINIMAL, drops rows one by one while
the rest stays infeasible."))

(defmethod backend-infeasible-core (backend problem &key minimal)
  (declare (ignore backend problem minimal))
  (not-implemented 'backend-infeasible-core))

(defun solve (problem &key backend budget)
  "Solve PROBLEM with BACKEND, else (default-backend), and return what
BACKEND-SOLVE returns. Signals OPTIMIZE-NO-BACKEND when there is none and
OPTIMIZE-UNSUPPORTED, before the backend runs, when it lacks a capability
the problem requires; both offer the restart USE-BACKEND, and the checks run
again on the backend it gives. BUDGET is NIL or a non-negative integer."
  (declare (ignore problem backend budget))
  (not-implemented 'solve))

(defun infeasible-core (problem &key backend (minimal t))
  "Two values: row ids of PROBLEM, in row order, whose restriction is
infeasible, and T; or NIL and NIL when PROBLEM is feasible. With MINIMAL
(the default) the core is irreducible. The backend is chosen and checked as
in SOLVE."
  (declare (ignore problem backend minimal))
  (not-implemented 'infeasible-core))

(defun check-certificate (problem certificate)
  "Check CERTIFICATE, the data SOLUTION-CERTIFICATE returns, against PROBLEM
with exact arithmetic, no backend and no search. Returns T; or NIL and a
reason: :MALFORMED, :UNSUPPORTED, :INFEASIBLE-POINT, :DUAL-SIGN,
:STATIONARITY, :DUALITY-GAP, :NOT-A-CONTRADICTION, :NOT-A-RAY or
:NOT-IMPROVING."
  (declare (ignore problem certificate))
  (not-implemented 'check-certificate))

;;; Solutions (immutable)

(defun make-solution (problem status
                      &key (values nil values-p) (duals nil duals-p)
                        (multipliers nil multipliers-p) (ray nil ray-p)
                        (exact-p t))
  "How a backend answers. STATUS is :OPTIMAL, :INFEASIBLE, :UNBOUNDED or
:BUDGET. Normalises VALUES and RAY to declaration order, DUALS and
MULTIPLIERS to row order, zeros dropped except in the values; computes the
objective; builds the certificate: :OPTIMAL when DUALS is supplied (NIL
included), :INFEASIBLE when MULTIPLIERS is, :UNBOUNDED when VALUES and RAY
both are. :OPTIMAL needs a value for every variable, else OPTIMIZE-ERROR. It
does not check the answer."
  (declare (ignore problem status values values-p duals duals-p
                   multipliers multipliers-p ray ray-p exact-p))
  (not-implemented 'make-solution))

(defun solution-problem (solution)
  "The problem SOLUTION answers."
  (declare (ignore solution))
  (not-implemented 'solution-problem))

(defun solution-status (solution)
  ":OPTIMAL, :INFEASIBLE, :UNBOUNDED or :BUDGET."
  (declare (ignore solution))
  (not-implemented 'solution-status))

(defun solution-values (solution)
  "((name . value) ...) for every variable in declaration order; NIL unless
the status is :OPTIMAL."
  (declare (ignore solution))
  (not-implemented 'solution-values))

(defun solution-value (solution name)
  "Two values: the value of the variable NAME and T; or NIL and NIL."
  (declare (ignore solution name))
  (not-implemented 'solution-value))

(defun solution-objective (solution)
  "The objective at the values, its constant included; NIL unless the status
is :OPTIMAL and the problem has an objective."
  (declare (ignore solution))
  (not-implemented 'solution-objective))

(defun solution-duals (solution)
  "((row-id . dual) ...), non-zero duals only, in row order; NIL unless the
status is :OPTIMAL."
  (declare (ignore solution))
  (not-implemented 'solution-duals))

(defun solution-certificate (solution)
  "The certificate, plain data CHECK-CERTIFICATE reads; NIL when the backend
gave none."
  (declare (ignore solution))
  (not-implemented 'solution-certificate))

(defun solution-exact-p (solution)
  "True when the answer is in exact rationals."
  (declare (ignore solution))
  (not-implemented 'solution-exact-p))

;;; For backends

(defun signal-budget-exceeded (budget)
  "Signal OPTIMIZE-BUDGET-EXCEEDED (with SIGNAL) for BUDGET inside a
STORE-VALUE restart. (store-value n), n a positive integer, allows n further
steps: the function returns n. With no handler it returns NIL."
  (declare (ignore budget))
  (not-implemented 'signal-budget-exceeded))

(defun use-backend (backend &optional condition)
  "Invoke the restart USE-BACKEND with BACKEND, as CL:USE-VALUE does with its
restart: returns NIL when no such restart is active."
  (declare (ignore backend condition))
  (not-implemented 'use-backend))
