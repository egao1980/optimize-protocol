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

(defstruct (solution (:constructor %make-solution)
                     (:conc-name %solution-)
                     (:copier nil))
  "The answer of a backend to a problem."
  (problem nil :type problem :read-only t)
  (status :budget :type (member :optimal :infeasible :unbounded :budget) :read-only t)
  (values '() :type list :read-only t)
  (objective nil :type (or null real list) :read-only t) ; a list for a :lex objective
  (violations '() :type list :read-only t)
  (duals '() :type list :read-only t)
  (certificate nil :type list :read-only t)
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

(defun objective-at (problem values)
  "The objective of PROBLEM at VALUES, an alist with every variable: a
number, its constant and its quadratic part included; a list of them, one
per objective, for a :lex objective; NIL when the problem has no objective."
  (flet ((value (name)
           (cdr (assoc name values))))
    (flet ((at (stage)
             (destructuring-bind (sense terms constant &optional quadratic) stage
               (declare (ignore sense))
               (+ constant
                  (loop for (name . coefficient) in terms
                        sum (* coefficient (value name)))
                  (loop for ((first . second) . coefficient) in quadratic
                        sum (* coefficient (value first) (value second)))))))
      (let ((stages (%problem-stages problem)))
        (cond ((null stages) nil)
              ((lex-problem-p problem) (mapcar #'at stages))
              (t (at (first stages))))))))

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

(defun make-solution (problem status
                      &key (values nil values-p) (duals nil duals-p)
                        (multipliers nil multipliers-p) (ray nil ray-p)
                        (exact-p t) accuracy bound)
  "How a backend answers. STATUS is :OPTIMAL, :INFEASIBLE, :UNBOUNDED or
:BUDGET. Normalises VALUES and RAY to declaration order, DUALS and
MULTIPLIERS to row order, zeros dropped except in the values; computes the
objective (a list for a :lex objective) and the violations of the soft
rows; builds the certificate: :OPTIMAL when DUALS is supplied (NIL
included), :INFEASIBLE when MULTIPLIERS is, :UNBOUNDED when VALUES and RAY
both are. For a problem with a soft row or a :lex objective DUALS and RAY
are ignored: its :OPTIMAL and :UNBOUNDED answers have no duals and no
certificate. :OPTIMAL needs a value for every variable, else
OPTIMIZE-ERROR. It does not check the answer. ACCURACY is the backend's
statement of how far a number of its answer may be from the number it
stands for, relative to max(1, |number|): a non-negative real (a float is
read with RATIONAL), or NIL for no statement; SOLUTION-ACCURACY reads it."
  (declare (ignore bound))
  (check-type problem problem)
  (check-type status (member :optimal :infeasible :unbounded :budget))
  (check-type accuracy (or null (real 0)))
  (let ((staged-p (staged-problem-p problem)))
    (flet ((by-name (what entries &key drop-zeros)
             (normalise-entries problem what entries (problem-names problem)
                                :drop-zeros drop-zeros))
           (by-row (what entries)
             (normalise-entries problem what entries (problem-row-ids problem)
                                :drop-zeros t))
           (answer (&key values objective violations duals certificate)
             (%make-solution :problem problem :status status
                             :values values :objective objective
                             :violations violations :duals duals
                             :certificate certificate
                             :exact-p (and exact-p t)
                             :accuracy (and accuracy (rational accuracy)))))
      ;; Keywords that do not belong to the status are not looked at.
      (ecase status
        (:optimal
         (let* ((values (by-name "values" values))
                (duals-p (and duals-p (not staged-p)))
                (duals (and duals-p (by-row "duals" duals))))
           (dolist (name (problem-names problem))
             (unless (assoc name values)
               (invalid-solution problem "an :OPTIMAL answer without a value for ~S" name)))
           (answer :values values
                   :objective (objective-at problem values)
                   :violations (and (%problem-soft-rows problem)
                                    (problem-violations problem values))
                   :duals duals
                   :certificate (and duals-p
                                     (list :optimal
                                           :values (copy-alist values)
                                           :duals (copy-alist duals))))))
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

(defun solution-problem (solution)
  "The problem SOLUTION answers."
  (check-type solution solution)
  (%solution-problem solution))

(defun solution-status (solution)
  ":OPTIMAL, :INFEASIBLE, :UNBOUNDED or :BUDGET."
  (check-type solution solution)
  (%solution-status solution))

(defun solution-values (solution)
  "((name . value) ...) for every variable in declaration order; NIL unless
the status is :OPTIMAL."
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
a list, one number per objective. NIL unless the status is :OPTIMAL and the
problem has an objective."
  (check-type solution solution)
  (let ((objective (%solution-objective solution)))
    (if (listp objective)
        (copy-list objective)
        objective)))

(defun solution-violations (solution)
  "((id . amount) ...) for the soft rows violated at the values, as
PROBLEM-VIOLATIONS gives them; NIL unless the status is :OPTIMAL."
  (check-type solution solution)
  (copy-tree (%solution-violations solution)))

(defun solution-duals (solution)
  "((row-id . dual) ...), non-zero duals only, in row order; NIL unless the
status is :OPTIMAL."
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

;;; The bound and the gap (0.5.0). Stubs of the contract commit: the OP3
;;; section of the brief says what they return. MAKE-SOLUTION takes :BOUND
;;; and ignores it, and knows no :FEASIBLE status yet.

(defun solution-bound (solution)
  "The best proven bound on the optimal objective, in the problem's own
sense, as a rational; NIL when there is none."
  (declare (ignore solution))
  (error "optimize-protocol 0.5.0: SOLUTION-BOUND is not built yet"))

(defun solution-gap (solution)
  "The distance of the objective from the bound, a rational; NIL when
either is missing."
  (declare (ignore solution))
  (error "optimize-protocol 0.5.0: SOLUTION-GAP is not built yet"))
