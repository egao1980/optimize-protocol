(in-package #:optimize-protocol)

;;; CHECK-CERTIFICATE: sums over the rows in exact rational arithmetic. No
;;; backend, no search.
;;;
;;;   (:optimal    :values ((name . v) ...) :duals ((row-id . y) ...))
;;;   (:infeasible :multipliers ((row-id . y) ...))
;;;   (:unbounded  :values ((name . v) ...) :ray ((name . d) ...))

;;; Reading the data. Nothing here signals on bad data: it answers NIL, and
;;; the certificate is :MALFORMED.

(defun key-table (keys)
  (let ((table (make-hash-table :test 'equal)))
    (dolist (key keys table)
      (setf (gethash key table) t))))

(defun read-entries (object known)
  "OBJECT, an alist of real numbers by key, as an EQUAL table of rationals;
NIL unless it is a proper list of (key . finite real) pairs whose keys are in
the table KNOWN, each once."
  (when (proper-list-p object)
    (let ((table (make-hash-table :test 'equal)))
      (dolist (entry object table)
        (unless (consp entry)
          (return nil))
        (let ((key (car entry))
              (number (exact-number (cdr entry))))
          (unless (and number
                       (gethash key known)
                       (not (nth-value 1 (gethash key table))))
            (return nil))
          (setf (gethash key table) number))))))

(defun read-parts (plist keys)
  "The values of KEYS in PLIST, in the order of KEYS, and T; NIL and NIL
unless PLIST has exactly those keys, each once."
  (if (= (length plist) (* 2 (length keys)))
      (let ((parts (loop for key in keys
                         collect (loop for (indicator value) on plist by #'cddr
                                       when (eq indicator key)
                                         return (list value)))))
        (if (every #'identity parts)
            (values (mapcar #'first parts) t)
            (values nil nil)))
      (values nil nil)))

(defun read-certificate (problem certificate)
  "Three values: the claim of CERTIFICATE (:OPTIMAL, :INFEASIBLE or
:UNBOUNDED) and its one or two alists as tables of rationals. NIL when
CERTIFICATE does not have the shape of a certificate of PROBLEM."
  (when (and (consp certificate) (proper-list-p certificate))
    (let* ((claim (first certificate))
           (keys (case claim
                   (:optimal '(:values :duals))
                   (:infeasible '(:multipliers))
                   (:unbounded '(:values :ray)))))
      (multiple-value-bind (parts found-p) (read-parts (rest certificate) keys)
        (when (and keys found-p)
          (let* ((names (problem-names problem))
                 (tables (loop for key in keys
                               for part in parts
                               collect (read-entries
                                        part
                                        (key-table (if (member key '(:values :ray))
                                                       names
                                                       (problem-row-ids problem)))))))
            (when (and (every #'identity tables)
                       ;; :values names every variable
                       (or (eq claim :infeasible)
                           (= (hash-table-count (first tables)) (length names))))
              (values claim (first tables) (second tables)))))))))

;;; The sums

(defun dot (terms table)
  "The sum of coefficient times the entry of TABLE, zero where it has none."
  (loop for (name . coefficient) in terms
        sum (* coefficient (gethash name table 0))))

(defun relation-holds-p (relation left right)
  (ecase relation
    (<= (<= left right))
    (>= (>= left right))
    (= (= left right))))

(defun point-feasible-p (problem point)
  "True when POINT satisfies every row of PROBLEM."
  (loop for (nil relation terms rhs) in (%problem-rows problem)
        always (relation-holds-p relation (dot terms point) rhs)))

(defun signs-right-p (problem multipliers not-negative)
  "True when no entry of MULTIPLIERS is negative on a row whose relation is
NOT-NEGATIVE, <= or >=, and none positive on a row of the other inequality.
Equalities take either sign."
  (loop for (id relation) in (%problem-rows problem)
        for multiplier = (gethash id multipliers 0)
        always (cond ((eq relation '=) t)
                     ((eq relation not-negative) (>= multiplier 0))
                     (t (<= multiplier 0)))))

(defun combine-rows (problem multipliers)
  "The rows of PROBLEM, each times its entry of MULTIPLIERS, added up. Two
values: a table of the coefficient of every variable that occurs, and the
right-hand side."
  (let ((coefficients (make-hash-table :test 'eq))
        (right 0))
    (loop for (id nil terms rhs) in (%problem-rows problem)
          for multiplier = (gethash id multipliers 0)
          unless (zerop multiplier)
            do (loop for (name . coefficient) in terms
                     do (incf (gethash name coefficients 0) (* multiplier coefficient)))
               (incf right (* multiplier rhs)))
    (values coefficients right)))

(defun stationary-p (problem duals)
  "True when the rows combined with DUALS have the objective's coefficient
on every variable: zero where there is no objective."
  (let ((coefficients (combine-rows problem duals))
        (objective (%problem-terms problem)))
    (loop for name in (problem-names problem)
          always (= (gethash name coefficients 0)
                    (or (cdr (assoc name objective)) 0)))))

(defun no-gap-p (problem point duals)
  "True when the objective at POINT is the right-hand sides combined with
DUALS. The objective's constant is on both sides."
  (= (dot (%problem-terms problem) point)
     (nth-value 1 (combine-rows problem duals))))

(defun contradiction-p (problem multipliers)
  "True when the rows combined with MULTIPLIERS read 0 <= a negative number."
  (multiple-value-bind (coefficients right) (combine-rows problem multipliers)
    (and (loop for coefficient being the hash-values of coefficients
               always (zerop coefficient))
         (minusp right))))

(defun ray-p (problem ray)
  "True when moving along RAY keeps every row of PROBLEM."
  (loop for (nil relation terms) in (%problem-rows problem)
        always (relation-holds-p relation (dot terms ray) 0)))

(defun improving-p (problem ray)
  "True when the objective of PROBLEM gets better along RAY: never without
an objective."
  (let ((slope (dot (%problem-terms problem) ray)))
    (ecase (%problem-sense problem)
      (:minimize (minusp slope))
      (:maximize (plusp slope))
      ((nil) nil))))

(defun check-certificate (problem certificate)
  "Check CERTIFICATE, the data SOLUTION-CERTIFICATE returns, against PROBLEM
with exact arithmetic, no backend and no search. Returns T; or NIL and a
reason: :MALFORMED, :UNSUPPORTED, :INFEASIBLE-POINT, :DUAL-SIGN,
:STATIONARITY, :DUALITY-GAP, :NOT-A-CONTRADICTION, :NOT-A-RAY or
:NOT-IMPROVING."
  (check-type problem problem)
  (multiple-value-bind (claim first second) (read-certificate problem certificate)
    (cond ((null claim)
           (values nil :malformed))
          ;; Integer variables: as in 0.1.0. A soft row or a :lex objective:
          ;; only infeasibility, a fact about the required rows and the
          ;; bounds, has a certificate.
          ((or (member :integer (%problem-requirements problem))
               (and (staged-problem-p problem)
                    (not (eq claim :infeasible))))
           (values nil :unsupported))
          (t
           ;; The table of the brief: per claim, the reasons in order, each
           ;; with the test that must hold.
           (let ((reason
                   (ecase claim
                     (:optimal
                      (let ((point first)
                            (duals second))
                        (cond ((not (point-feasible-p problem point))
                               :infeasible-point)
                              ;; no objective counts as minimising 0
                              ((not (signs-right-p problem duals
                                                   (if (eq (%problem-sense problem) :maximize)
                                                       '<=
                                                       '>=)))
                               :dual-sign)
                              ((not (stationary-p problem duals))
                               :stationarity)
                              ((not (no-gap-p problem point duals))
                               :duality-gap))))
                     (:infeasible
                      (let ((multipliers first))
                        (cond ((not (signs-right-p problem multipliers '<=))
                               :dual-sign)
                              ((not (contradiction-p problem multipliers))
                               :not-a-contradiction))))
                     (:unbounded
                      (let ((point first)
                            (ray second))
                        (cond ((not (point-feasible-p problem point))
                               :infeasible-point)
                              ((not (ray-p problem ray))
                               :not-a-ray)
                              ((not (improving-p problem ray))
                               :not-improving)))))))
             (if reason
                 (values nil reason)
                 t))))))
