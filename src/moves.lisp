(in-package #:optimize-protocol)

;;; Moves (0.7.0): the neighbours of a point, as data, so that a backend, a
;;; watcher, a test or an agent can read and apply them.
;;;
;;;   move ::= (:set name value) | (:step name delta) | (:swap name name)
;;;          | (:moves move...)
;;;
;;; A source of moves is a function of (problem values random), a keyword
;;; naming a built-in neighbourhood, or any object with a method of
;;; PROPOSE-MOVE. The built-in sources are stateless: every choice is drawn
;;; from the RANDOM-SOURCE they are given, a fixed number of draws in a
;;; fixed order, and none when there is no move.
;;;
;;;   :flip   a Boolean variable, chosen with one draw of RANDOM-INTEGER
;;;           over the Booleans in declaration order: (:set b 0) when its
;;;           value is 1, else (:set b 1).
;;;   :step   an :INTEGER variable (not a Boolean), one draw over them in
;;;           declaration order, then one draw of (random-integer random 2):
;;;           0 is (:step n 1), 1 is (:step n -1).
;;;   :swap   two different variables among the :INTEGER and :BOOLEAN ones,
;;;           in declaration order, n of them: i by (random-integer random n),
;;;           j by (random-integer random (1- n)), counted over the others:
;;;           (:swap vi vj). Fewer than two: no move.
;;;   :nudge  a :REAL variable, one draw over them in declaration order; a
;;;           scale k by (random-integer random 12); a sign by
;;;           (random-integer random 2), 0 up and 1 down:
;;;           (:step x (* sign (/ span (expt 2 k)))), where span is
;;;           upper - lower when the variable has both bounds and they
;;;           differ, else 1. Exact dyadic fractions of the span: no float.
;;;
;;; Contract commit: stubs. The lambda lists and the docstrings are final.

(defun apply-move (problem values move)
  "VALUES, ((name . number) ...) with every variable of PROBLEM, after MOVE:
a fresh alist in declaration order. (:set name value) gives the variable
that value; (:step name delta) adds DELTA to it; (:swap a b) exchanges the
values of two variables; (:moves move...) applies its moves from left to
right, none being the identity. VALUE and DELTA are read with RATIONAL, and
so is the value a step adds to; a value no move touches is kept as it is. It
checks the move, not the point: a move that is not of the grammar, names a
variable PROBLEM does not declare or carries something that is not a real
number is an OPTIMIZE-SYNTAX-ERROR whose form is that move (the inner one of
a :moves); rows, bounds and kinds are not looked at (PROBLEM-SATISFIED-P and
PROBLEM-INTEGRAL-P do that). A missing variable in VALUES is an
OPTIMIZE-ERROR, as for PROBLEM-SATISFIED-P."
  (declare (ignore problem values move))
  (not-implemented 'apply-move))

(defgeneric propose-move (source problem values random)
  (:documentation "A move of SOURCE for PROBLEM at VALUES, ((name . number)
...) with every variable, drawing its choices from RANDOM, a RANDOM-SOURCE;
or NIL when SOURCE has no move here. Methods of the protocol: a function is
called with (problem values random) and its value is the move; the keywords
:FLIP, :STEP, :SWAP and :NUDGE are the built-in sources, see the head of
this file; any other symbol is an OPTIMIZE-SYNTAX-ERROR whose form is the
symbol. A problem's own neighbourhood is a function, or an object with a
method."))

(defmethod propose-move (source problem values random)
  (declare (ignore problem values random))
  (not-implemented (list 'propose-move source)))

(defun default-moves (problem)
  "The sources of moves a backend uses for PROBLEM when the caller names
none: a fresh list with :FLIP when PROBLEM has a :BOOLEAN variable, :STEP
when it has an :INTEGER one and :NUDGE when it has a :REAL one, in that
order; NIL for a problem without variables."
  (declare (ignore problem))
  (not-implemented 'default-moves))
