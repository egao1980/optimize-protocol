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
  (:documentation "What MAKE-SOLUTION signals, as an OPTIMIZE-ERROR, for an
answer that does not have the shape of one: a missing value, an unknown name
or row id, an entry given twice, a value that is not a real number."))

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
  (objective nil :type (or null real) :read-only t)
  (duals '() :type list :read-only t)
  (certificate nil :type list :read-only t)
  (exact-p t :read-only t))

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

(defun objective-at (problem values)
  "The objective of PROBLEM at VALUES, an alist with every variable; NIL
when the problem has no objective."
  (and (%problem-sense problem)
       (+ (%problem-constant problem)
          (loop for (name . coefficient) in (%problem-terms problem)
                sum (* coefficient (cdr (assoc name values)))))))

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
  (check-type problem problem)
  (check-type status (member :optimal :infeasible :unbounded :budget))
  (flet ((by-name (what entries &key drop-zeros)
           (normalise-entries problem what entries (problem-names problem)
                              :drop-zeros drop-zeros))
         (by-row (what entries)
           (normalise-entries problem what entries (problem-row-ids problem)
                              :drop-zeros t))
         (answer (&key values objective duals certificate)
           (%make-solution :problem problem :status status
                           :values values :objective objective :duals duals
                           :certificate certificate
                           :exact-p (and exact-p t))))
    ;; Keywords that do not belong to the status are not looked at.
    (ecase status
      (:optimal
       (let ((values (by-name "values" values))
             (duals (and duals-p (by-row "duals" duals))))
         (dolist (name (problem-names problem))
           (unless (assoc name values)
             (invalid-solution problem "an :OPTIMAL answer without a value for ~S" name)))
         (answer :values values
                 :objective (objective-at problem values)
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
       (answer :certificate (and values-p ray-p
                                 (list :unbounded
                                       :values (by-name "values" values)
                                       :ray (by-name "ray" ray :drop-zeros t)))))
      (:budget
       (answer)))))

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
  "The objective at the values, its constant included; NIL unless the status
is :OPTIMAL and the problem has an objective."
  (check-type solution solution)
  (%solution-objective solution))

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
