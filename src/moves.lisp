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
;;; Rules of this file: a move is checked, a point is not (a search may pass
;;; through points the problem refuses); a proposal changes nothing; exact
;;; arithmetic only; every draw is one of RANDOM-INTEGER and the order of the
;;; draws above is the contract, since tests and seeded runs pin it.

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
  (check-type problem problem)
  (let* ((table (point-table problem values))
         (point (loop for name in (problem-names problem)
                      collect (cons name (gethash name table)))))
    (labels ((refuse (move)
               (syntax-error move "not a move: (:set name number), (:step name number), (:swap name name) or (:moves move...)"))
             (entry (name move)
               (or (assoc name point) (refuse move)))
             (number (object move)
               ;; a rational, or a finite float as its exact value
               (or (exact-number object) (refuse move)))
             (apply-one (move)
               (unless (and (consp move) (proper-list-p move))
                 (refuse move))
               (case (first move)
                 (:moves
                  (mapc #'apply-one (rest move)))
                 ((:set :step :swap)
                  (unless (= (length move) 3)
                    (refuse move))
                  (destructuring-bind (kind name argument) move
                    (let ((entry (entry name move)))
                      (ecase kind
                        (:set (setf (cdr entry) (number argument move)))
                        (:step (let ((delta (number argument move)))
                                 (setf (cdr entry) (+ (rational (cdr entry)) delta))))
                        (:swap (rotatef (cdr entry) (cdr (entry argument move))))))))
                 (t
                  (refuse move)))))
      (apply-one move)
      point)))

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
  (syntax-error source "not a source of moves: a function, :FLIP, :STEP, :SWAP, :NUDGE or an object with a method of PROPOSE-MOVE"))

(defmethod propose-move ((source function) problem values random)
  (funcall source problem values random))

(defun variables-of-kind (problem &rest kinds)
  "The declarations (name lower upper kind) of the variables of PROBLEM
whose kind is among KINDS, in declaration order."
  (remove-if-not (lambda (declaration) (member (fourth declaration) kinds))
                 (%problem-declarations problem)))

(defmethod propose-move ((source symbol) problem values random)
  ;; The built-in sources. The name is read first, then the types of the
  ;; other arguments, then the point, which must name every variable: all
  ;; before a draw. Each returns NIL before its first draw when it has
  ;; nothing to move; the draws and their order are pinned.
  (unless (member source '(:flip :step :swap :nudge))
    (syntax-error source "~S names no source of moves: :FLIP, :STEP, :SWAP or :NUDGE" source))
  (check-type problem problem)
  (check-type random random-source)
  (let ((table (point-table problem values)))
    (flet ((pick (declarations)
             (nth (random-integer random (length declarations)) declarations)))
      (ecase source
        (:flip
         (let ((booleans (variables-of-kind problem :boolean)))
           (when booleans
             (let ((name (first (pick booleans))))
               (list :set name (if (= (gethash name table) 1) 0 1))))))
        (:step
         (let ((integers (variables-of-kind problem :integer)))
           (when integers
             (let ((name (first (pick integers))))
               (list :step name (if (zerop (random-integer random 2)) 1 -1))))))
        (:swap
         (let ((discrete (variables-of-kind problem :integer :boolean)))
           (when (rest discrete)
             (let* ((first (pick discrete))
                    (second (pick (remove first discrete :test #'eq))))
               (list :swap (first first) (first second))))))
        (:nudge
         (let ((reals (variables-of-kind problem :real)))
           (when reals
             (destructuring-bind (name lower upper kind) (pick reals)
               (declare (ignore kind))
               (let* ((span (if (and lower upper (/= lower upper))
                                (- upper lower)
                                1))
                      (scale (random-integer random 12))
                      (sign (if (zerop (random-integer random 2)) 1 -1)))
                 (list :step name (* sign (/ span (expt 2 scale)))))))))))))

(defun default-moves (problem)
  "The sources of moves a backend uses for PROBLEM when the caller names
none: a fresh list with :FLIP when PROBLEM has a :BOOLEAN variable, :STEP
when it has an :INTEGER one and :NUDGE when it has a :REAL one, in that
order; NIL for a problem without variables."
  (check-type problem problem)
  (loop for (source . kind) in '((:flip . :boolean) (:step . :integer) (:nudge . :real))
        when (variables-of-kind problem kind)
          collect source))
