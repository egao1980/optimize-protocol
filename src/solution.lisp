(in-package #:optimize-protocol)

;;; Solutions: how a backend answers. Immutable, as problems are: read-only
;;; slots, and the exported readers return fresh copies.

(define-condition invalid-solution (optimize-error)
  ((problem :initarg :problem :reader invalid-solution-problem)
   (reason :initarg :reason :reader invalid-solution-reason))
  (:report (lambda (condition stream)
             (format stream "Not a solution of ~S: ~A"
                     (invalid-solution-problem condition)
                     (invalid-solution-reason condition))))
  (:documentation "What MAKE-SOLUTION, the readers of a point
(PROBLEM-SATISFIED-P, PROBLEM-VIOLATIONS, PROBLEM-VIOLATION-TOTALS) and
UPDATE signal, as an OPTIMIZE-ERROR, for an answer that does not have the
shape of one: a missing value, an unknown name or row id, an entry given
twice, a value that is not a real number."))

(defun invalid-solution (problem reason &rest arguments)
  (error 'invalid-solution :problem problem
                           :reason (apply #'format nil reason arguments)))

(deftype solution-status ()
  "The statuses of an answer."
  '(member :optimal :feasible :infeasible :unbounded :budget))

(defstruct (solution (:constructor %make-solution)
                     (:conc-name %solution-)
                     (:copier nil))
  "The answer of a backend to a problem."
  (problem nil :type problem :read-only t)
  (status :budget :type solution-status :read-only t)
  (values '() :type list :read-only t)
  (objective nil :type (or null real list) :read-only t) ; a list for a :lex objective
  (violations '() :type list :read-only t)
  (duals '() :type list :read-only t)
  (certificate nil :type list :read-only t)
  (bound nil :type (or null rational) :read-only t)
  (exact-p t :read-only t)
  (accuracy nil :type (or null (rational 0)) :read-only t))

(defmethod print-object ((solution solution) stream)
  (print-unreadable-object (solution stream :type t :identity t)
    (format stream "~(~A~)~@[ ~A~]"
            (%solution-status solution)
            (%solution-objective solution))))

(defun problem-names (problem)
  "The names of the variables of PROBLEM, in declaration order."
  (mapcar #'first (%problem-declarations problem)))

(defun problem-row-ids (problem)
  "The ids of the rows of PROBLEM, in row order."
  (mapcar #'first (%problem-rows problem)))

(defun normalise-entries (problem what entries keys &key drop-zeros)
  "ENTRIES, an alist of numbers by variable name or row id, as a fresh alist
in the order of KEYS, without its zeros when DROP-ZEROS. WHAT names the
entries in the INVALID-SOLUTION signalled for an unknown key, a key given
twice, or a value that is not a real number."
  (unless (proper-list-p entries)
    (invalid-solution problem "the ~A are not a list: ~S" what entries))
  (let ((given (make-hash-table :test 'equal)))
    (dolist (entry entries)
      (unless (consp entry)
        (invalid-solution problem "~S among the ~A is not a (key . number) pair" entry what))
      (destructuring-bind (key . number) entry
        (unless (realp number)
          (invalid-solution problem "~S among the ~A is not a real number" number what))
        (when (nth-value 1 (gethash key given))
          (invalid-solution problem "~S is given twice among the ~A" key what))
        (setf (gethash key given) number)))
    (let ((normal (loop for key in keys
                        for (number given-p) = (multiple-value-list (gethash key given))
                        when given-p
                          do (remhash key given)
                          and unless (and drop-zeros (zerop number))
                                collect (cons key number))))
      (loop for key being the hash-keys of given
            do (invalid-solution problem "~S among the ~A is not known to the problem"
                                 key what))
      normal)))

(defun lex-problem-p (problem)
  "True when the objective of PROBLEM is a (:lex ...)."
  (and (member :lex (%problem-requirements problem)) t))

(defun staged-problem-p (problem)
  "True when PROBLEM has a soft row or a :lex objective: what is optimal for
it is a lexicographic optimum, which has no duals and no certificate."
  (and (intersection '(:strengths :lex) (%problem-requirements problem)) t))

(defun point-table (problem values)
  "VALUES, ((name . number) ...) with every variable of PROBLEM, as an EQ
table of the numbers by name; the first entry of a name counts and other
names are ignored. Signals an OPTIMIZE-ERROR for a variable without a
value and for anything that is not such a list."
  (unless (proper-list-p values)
    (invalid-solution problem "the values are not a list: ~S" values))
  (let ((table (make-hash-table :test 'eq)))
    (dolist (entry values)
      (unless (and (consp entry) (realp (cdr entry)))
        (invalid-solution problem "~S among the values is not a (name . number) pair" entry))
      (unless (nth-value 1 (gethash (car entry) table))
        (setf (gethash (car entry) table) (cdr entry))))
    (dolist (name (problem-names problem))
      (unless (nth-value 1 (gethash name table))
        (invalid-solution problem "no value for the variable ~S" name)))
    table))

(defun row-violation (relation terms rhs table)
  "By how much the row \"sum of TERMS RELATION RHS\" is violated at the point
TABLE: |a.x - b| for =, max(0, a.x - b) for <=, max(0, b - a.x) for >=."
  (let ((left (loop for (name . coefficient) in terms
                    sum (* coefficient (gethash name table)))))
    (ecase relation
      (= (abs (- left rhs)))
      (<= (max 0 (- left rhs)))
      (>= (max 0 (- rhs left))))))

(defun problem-satisfied-p (problem values)
  "T when VALUES, ((name . number) ...) with every variable, satisfy every
row of (problem-rows PROBLEM), the required rows and the bounds; else NIL
and the id of the first row that does not hold. A variable without a value
is an OPTIMIZE-ERROR."
  (check-type problem problem)
  (let ((table (point-table problem values)))
    (loop for (id relation terms rhs) in (%problem-rows problem)
          when (plusp (row-violation relation terms rhs table))
            do (return (values nil (copy-tree id)))
          finally (return t))))

(defun first-fractional (problem table)
  "The name of the first integer variable of PROBLEM, in declaration order,
whose number in TABLE is not an integer; NIL when there is none."
  (find-if-not (lambda (name)
                 (integerp (rational (gethash name table))))
               (problem-integer-variables problem)))

(defun problem-integral-p (problem values)
  "T when every integer variable of PROBLEM has an integer in VALUES,
((name . number) ...) with every variable; else NIL and the name of the
first integer variable, in declaration order, whose value is not one. 2.0 is
an integer; no row and no bound is read."
  (check-type problem problem)
  (let ((name (first-fractional problem (point-table problem values))))
    (if name
        (values nil name)
        t)))

(defun problem-violations (problem values)
  "((id . amount) ...) for the soft rows of PROBLEM with a positive violation
at VALUES, ((name . number) ...) with every variable, in constraint order.
The amounts are not weighted. A variable without a value is an
OPTIMIZE-ERROR."
  (check-type problem problem)
  (let ((table (point-table problem values)))
    (loop for (id relation terms rhs) in (%problem-soft-rows problem)
          for amount = (row-violation relation terms rhs table)
          when (plusp amount)
            collect (cons (copy-tree id) amount))))

(defun problem-violation-totals (problem values)
  "One total per level of PROBLEM, strongest first, over the soft rows of
the level at VALUES, ((name . number) ...) with every variable: the sum of
weight times violation for an absolute level, of weight times the square of
the violation for a squared one. A variable without a value is an
OPTIMIZE-ERROR."
  (check-type problem problem)
  (let ((table (point-table problem values)))
    (loop for (level . kind) in (%problem-kinds problem)
          collect (loop for (nil relation terms rhs row-level weight)
                          in (%problem-soft-rows problem)
                        when (eq row-level level)
                          sum (let ((amount (row-violation relation terms rhs table)))
                                (* weight (if (eq kind :squared)
                                              (* amount amount)
                                              amount)))))))

;;; The objective at a point (0.7.0): the one evaluator of every objective.
;;; Nothing else in the stack computes an objective from a point.

(defun problem-objective-value (problem values)
  "The objective of PROBLEM at VALUES, ((name . number) ...) with every
variable (a missing one is an OPTIMIZE-ERROR): the one way to evaluate an
objective, which MAKE-SOLUTION uses for SOLUTION-OBJECTIVE and backends and
tests use for a candidate point. A number, its constant and its quadratic
part included; a list, one number per objective, for a :lex objective; NIL
without an objective. Of a black-box objective (:function f (name...)): F,
resolved now when it is a symbol, is called once with the values of the
names in that order, and its value is read with RATIONAL; a value that is
not a finite real number (not a number, a complex one, an infinity, a NaN)
is an OPTIMIZE-BLACK-BOX-ERROR with the function form and the value; a
condition F signals, an undefined function included, passes through."
  (check-type problem problem)
  (let ((table (point-table problem values))
        (stages (%problem-stages problem))
        (black-box (%problem-black-box problem)))
    (flet ((value (name)
             (gethash name table)))
      (flet ((at (stage)
               (destructuring-bind (sense terms constant &optional quadratic) stage
                 (declare (ignore sense))
                 (+ constant
                    (loop for (name . coefficient) in terms
                          sum (* coefficient (value name)))
                    (loop for ((first . second) . coefficient) in quadratic
                          sum (* coefficient (value first) (value second)))))))
        (cond (black-box
               (destructuring-bind (f . names) black-box
                 (let ((result (apply f (mapcar #'value names))))
                   (unless (finite-real-p result)
                     (error 'optimize-black-box-error
                            :form (black-box-form problem) :value result))
                   (rational result))))
              ((null stages) nil)
              ((lex-problem-p problem) (mapcar #'at stages))
              (t (at (first stages))))))))

(defun build-solution (problem status
                       &key (values nil values-p) (duals nil duals-p)
                         (multipliers nil multipliers-p) (ray nil ray-p)
                         (exact-p t) accuracy bound (objective nil objective-p))
  "The whole of MAKE-SOLUTION, which see, and one key more, for the
protocol alone: OBJECTIVE, when it is given, is the objective at VALUES as
the caller already has it, a real read with RATIONAL, and the objective is
then not evaluated (REPORT-INCUMBENT, for the value a backend computed). It
is not looked at for a problem without an objective."
  (check-type problem problem)
  (check-type status solution-status)
  (check-type accuracy (or null (real 0)))
  (check-type bound (or null real))
  (let ((staged-p (staged-problem-p problem)))
    (labels ((by-name (what entries &key drop-zeros)
               (normalise-entries problem what entries (problem-names problem)
                                  :drop-zeros drop-zeros))
             (by-row (what entries)
               (normalise-entries problem what entries (problem-row-ids problem)
                                  :drop-zeros t))
             (bound-of (objective)
               ;; Only a single objective has a bound; a proven optimum is one.
               (cond ((or staged-p (null (%problem-objective problem))) nil)
                     (bound (rational bound))
                     ((eq status :optimal) (rational objective))))
             (answer (&key values objective violations duals certificate)
               (%make-solution :problem problem :status status
                               :values values :objective objective
                               :violations violations :duals duals
                               :certificate certificate
                               :bound (bound-of objective)
                               :exact-p (and exact-p t)
                               :accuracy (and accuracy (rational accuracy))))
             (objective-at (values)
               ;; the one evaluation, unless the caller has the value
               (cond ((null (%problem-objective problem)) nil)
                     (objective-p (rational objective))
                     (t (problem-objective-value problem values))))
             (point-answer (values &key duals certificate)
               (dolist (name (problem-names problem))
                 (unless (assoc name values)
                   (invalid-solution problem "an ~S answer without a value for ~S"
                                     status name)))
               (answer :values values
                       :objective (objective-at values)
                       :violations (and (%problem-soft-rows problem)
                                        (problem-violations problem values))
                       :duals duals
                       :certificate certificate))
             (feasible-claim (values)
               (list :feasible :values (copy-alist values))))
      ;; Keywords that do not belong to the status are not looked at.
      (ecase status
        (:optimal
         (let ((values (by-name "values" values)))
           (cond (staged-p
                  (point-answer values))
                 ((%problem-black-box problem)
                  (point-answer values :certificate (feasible-claim values)))
                 (duals-p
                  (let ((duals (by-row "duals" duals)))
                    (point-answer values
                                  :duals duals
                                  :certificate (list :optimal
                                                     :values (copy-alist values)
                                                     :duals (copy-alist duals)))))
                 ((problem-integer-variables problem)
                  (point-answer values :certificate (feasible-claim values)))
                 (t
                  (point-answer values)))))
        (:feasible
         (let ((values (by-name "values" values)))
           (point-answer values :certificate (feasible-claim values))))
        (:infeasible
         (answer :certificate (and multipliers-p
                                   (list :infeasible
                                         :multipliers (by-row "multipliers" multipliers)))))
        (:unbounded
         (answer :certificate (and values-p ray-p (not staged-p)
                                   (list :unbounded
                                         :values (by-name "values" values)
                                         :ray (by-name "ray" ray :drop-zeros t)))))
        (:budget
         (answer))))))

(defun make-solution (problem status
                      &rest keys
                      &key values duals multipliers ray (exact-p t) accuracy bound)
  "How a backend answers. STATUS is :OPTIMAL, :FEASIBLE (the best point
found, not proven optimal), :INFEASIBLE, :UNBOUNDED or :BUDGET. Normalises
VALUES and RAY to declaration order, DUALS and MULTIPLIERS to row order,
zeros dropped except in the values; computes the objective with
PROBLEM-OBJECTIVE-VALUE (a list for a :lex objective) and the violations of
the soft rows; builds the certificate:
:OPTIMAL when DUALS is supplied (NIL included), :INFEASIBLE when MULTIPLIERS
is, :UNBOUNDED when VALUES and RAY both are. A :FEASIBLE answer always has
the certificate (:FEASIBLE :VALUES ...), and so has an :OPTIMAL one without
DUALS when the problem requires :INTEGER: the part of an optimum proven by
search that can be checked. For a problem with a soft row or a :lex
objective DUALS and RAY are ignored: its :OPTIMAL and :UNBOUNDED answers
have no duals and no certificate. For a problem with a black-box objective
DUALS are ignored and an :OPTIMAL answer has the certificate (:FEASIBLE
:VALUES ...): optimality of a function has no certificate. :OPTIMAL and
:FEASIBLE need a value for
every variable, else OPTIMIZE-ERROR. It does not check the answer. ACCURACY
is the backend's statement of how far a number of its answer may be from the
number it stands for, relative to max(1, |number|): a non-negative real (a
float is read with RATIONAL), or NIL for no statement; SOLUTION-ACCURACY
reads it. BOUND, a real or NIL, is the best proven bound on the optimal
objective, with any status; SOLUTION-BOUND reads it and says when it is
dropped."
  (declare (ignore values duals multipliers ray exact-p accuracy bound))
  ;; The keys as given: which of them were supplied is part of the answer.
  (apply #'build-solution problem status keys))

(defun solution-problem (solution)
  "The problem SOLUTION answers."
  (check-type solution solution)
  (%solution-problem solution))

(defun solution-status (solution)
  ":OPTIMAL, proven; :FEASIBLE, a point of the problem that is not proven
optimal; :INFEASIBLE, :UNBOUNDED or :BUDGET."
  (check-type solution solution)
  (%solution-status solution))

(defun solution-values (solution)
  "((name . value) ...) for every variable in declaration order; NIL unless
the status is :OPTIMAL or :FEASIBLE."
  (check-type solution solution)
  (copy-alist (%solution-values solution)))

(defun solution-value (solution name)
  "Two values: the value of the variable NAME and T; or NIL and NIL."
  (check-type solution solution)
  (let ((entry (assoc name (%solution-values solution))))
    (if entry
        (values (cdr entry) t)
        (values nil nil))))

(defun solution-objective (solution)
  "The objective at the values, its constant included; of a :lex objective
a list, one number per objective. NIL unless the status is :OPTIMAL or
:FEASIBLE and the problem has an objective."
  (check-type solution solution)
  (let ((objective (%solution-objective solution)))
    (if (listp objective)
        (copy-list objective)
        objective)))

(defun solution-violations (solution)
  "((id . amount) ...) for the soft rows violated at the values, as
PROBLEM-VIOLATIONS gives them; NIL unless the status is :OPTIMAL or
:FEASIBLE."
  (check-type solution solution)
  (copy-tree (%solution-violations solution)))

(defun solution-duals (solution)
  "((row-id . dual) ...), non-zero duals only, in row order; NIL unless the
status is :OPTIMAL and the backend gave duals."
  (check-type solution solution)
  (copy-tree (%solution-duals solution)))

(defun solution-certificate (solution)
  "The certificate, plain data CHECK-CERTIFICATE reads; NIL when the backend
gave none."
  (check-type solution solution)
  (copy-tree (%solution-certificate solution)))

(defun solution-exact-p (solution)
  "True when the answer is in exact rationals."
  (check-type solution solution)
  (%solution-exact-p solution))

(defun solution-accuracy (solution)
  "How far a number of the answer may be from the number it stands for,
relative to max(1, |number|): 0 when the answer is exact, else the accuracy
its backend stated, as a rational, else NIL. Every status carries it."
  (check-type solution solution)
  (if (%solution-exact-p solution)
      0
      (%solution-accuracy solution)))

;;; The bound and the gap (0.5.0)

(defun solution-bound (solution)
  "The best proven bound on the optimal objective, in the problem's own
sense and with its constant, as a rational: the backend's word, not checked.
Of an :OPTIMAL answer it is the objective unless the backend gave another.
NIL when there is none, and for a problem without an objective, with a :lex
objective or with a soft row."
  (check-type solution solution)
  (%solution-bound solution))

(defun solution-gap (solution)
  "The distance of the objective from the bound, a rational; NIL when
either is missing."
  (check-type solution solution)
  (let ((objective (%solution-objective solution))
        (bound (%solution-bound solution)))
    (and bound (realp objective)
         (abs (- (rational objective) bound)))))

;;; Proof, and a bound from elsewhere (0.7.0). A solution is immutable:
;;; SOLUTION-WITH-BOUND shares the lists of the one it is given.

(defun solution-proven-p (solution)
  "True when the status of SOLUTION is a proven claim: :OPTIMAL, :INFEASIBLE
or :UNBOUNDED. False for :FEASIBLE, a point that is not proven optimal, and
for :BUDGET. The status says it; this is the predicate."
  (check-type solution solution)
  (and (member (%solution-status solution) '(:optimal :infeasible :unbounded))
       t))

(defun rebound (solution bound)
  "A fresh solution equal to SOLUTION but for its bound, which is BOUND, a
rational or NIL. Nothing is checked: SOLUTION-WITH-BOUND and the runs say
when a solution may be given a bound, and which."
  (%make-solution :problem (%solution-problem solution)
                  :status (%solution-status solution)
                  :values (%solution-values solution)
                  :objective (%solution-objective solution)
                  :violations (%solution-violations solution)
                  :duals (%solution-duals solution)
                  :certificate (%solution-certificate solution)
                  :bound bound
                  :exact-p (%solution-exact-p solution)
                  :accuracy (%solution-accuracy solution)))

(defun bound-refuted-p (solution bound)
  "True when SOLUTION refutes BOUND, a rational or NIL, as a bound on the
optimum of its problem: it is an exact point of a problem with one
objective and no soft row, it is not proven (a proven optimum is its own
bound), and its objective is strictly better than BOUND in the problem's
sense: greater under :MAXIMIZE, less under :MINIMIZE. The one comparison of
a bound with a point."
  (let* ((problem (%solution-problem solution))
         (sense (%problem-sense problem))
         (objective (%solution-objective solution)))
    (and bound
         sense
         (not (staged-problem-p problem))
         (not (solution-proven-p solution))
         (%solution-exact-p solution)
         (%solution-values solution)
         (rationalp objective)
         (if (eq sense :maximize) (> objective bound) (< objective bound)))))

(defun read-another-bound ()
  "The argument list of the restart USE-VALUE of a refuted bound, asked of
the user."
  (format *query-io* "~&Another bound (a real number): ")
  (force-output *query-io*)
  (list (read *query-io*)))

(defun settled-bound (solution bound run)
  "BOUND, a rational or NIL, when SOLUTION does not refute it. Else
OPTIMIZE-REFUTED-BOUND is signalled for RUN, whose answer SOLUTION is (NIL
when it is an answer in hand), with the restarts USE-VALUE, whose bound is
read with RATIONAL and settled in its turn, and CONTINUE: no bound, NIL. The
one place the condition is signalled."
  (loop
    (unless (bound-refuted-p solution bound)
      (return bound))
    (setf bound
          (restart-case (error 'optimize-refuted-bound
                               :bound bound
                               :objective (%solution-objective solution)
                               :run run)
            (use-value (another)
              :report "Use another bound."
              :interactive read-another-bound
              (check-type another real)
              (rational another))
            (continue ()
              :report "Go on without a bound."
              nil)))))

(defun solution-with-bound (solution bound)
  "SOLUTION with BOUND as its bound: how an answer in hand is judged against
a bound proven elsewhere (an exact backend's relaxation, IMPLIED-BOUNDS of
the objective). BOUND is NIL (no bound) or a real, read with RATIONAL, else
a TYPE-ERROR. A fresh solution, equal to SOLUTION in everything else (its
problem, status, values, objective, certificate, accuracy), for a :FEASIBLE
or a :BUDGET answer to a problem with a single objective and no soft row.
SOLUTION itself when it is proven (the bound of a proven optimum is its
objective) or when its problem has no objective, a :lex objective or a soft
row (such an answer has no bound).

An exact SOLUTION with values whose objective is strictly better than BOUND,
in the problem's sense, refutes it: OPTIMIZE-REFUTED-BOUND is signalled, as
in a run, with no run in it (since 0.7.1). Restarts USE-VALUE (another
bound, compared in its turn) and CONTINUE (the solution with no bound). An
inexact solution and one without values are not compared: there the bound is
the caller's word, as the BOUND of MAKE-SOLUTION always is."
  (check-type solution solution)
  (check-type bound (or null real))
  (let ((problem (%solution-problem solution)))
    (if (or (solution-proven-p solution)
            (staged-problem-p problem)
            (null (%problem-objective problem)))
        solution
        (rebound solution
                 (settled-bound solution (and bound (rational bound)) nil)))))
