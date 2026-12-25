(in-package #:optimize-protocol)

;;; CHECK-CERTIFICATE: sums over the rows in exact rational arithmetic. No
;;; backend, no search.
;;;
;;;   (:feasible   :values ((name . v) ...))
;;;   (:optimal    :values ((name . v) ...) :duals ((row-id . y) ...))
;;;   (:infeasible :multipliers ((row-id . y) ...))
;;;   (:unbounded  :values ((name . v) ...) :ray ((name . d) ...))
;;;
;;; One checker for linear and quadratic objectives: the checks of an
;;; :optimal claim are the KKT conditions, with the gradient c + H x of the
;;; objective where a linear problem has its coefficients c.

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
  "Three values: the claim of CERTIFICATE (:FEASIBLE, :OPTIMAL, :INFEASIBLE
or :UNBOUNDED) and its one or two alists as tables of rationals. NIL when
CERTIFICATE does not have the shape of a certificate of PROBLEM."
  (when (and (consp certificate) (proper-list-p certificate))
    (let* ((claim (first certificate))
           (keys (case claim
                   (:feasible '(:values))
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

(defun point-reason (problem point)
  "Why POINT is not a point of PROBLEM: :INFEASIBLE-POINT or :NOT-INTEGRAL;
NIL when it is one."
  (cond ((not (point-feasible-p problem point))
         :infeasible-point)
        ((first-fractional problem point)
         :not-integral)))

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

(defun gradient (problem point)
  "The gradient of the objective of PROBLEM at POINT, a table of numbers by
name, as a table by name: c + H x, with H_xx = 2 q_xx and H_xy = q_xy. For
a linear objective it is its coefficients."
  (let ((gradient (make-hash-table :test 'eq)))
    (loop for (name . coefficient) in (%problem-terms problem)
          do (incf (gethash name gradient 0) coefficient))
    ;; q x y: q y towards x and q x towards y; twice q x for a square
    (loop for ((first . second) . coefficient) in (%problem-quadratic problem)
          do (incf (gethash first gradient 0) (* coefficient (gethash second point 0)))
             (incf (gethash second gradient 0) (* coefficient (gethash first point 0))))
    gradient))

(defun curvature-along (problem ray)
  "The quadratic part of the objective of PROBLEM along RAY: the sum of
q.d.d over its pairs."
  (loop for ((first . second) . coefficient) in (%problem-quadratic problem)
        sum (* coefficient (gethash first ray 0) (gethash second ray 0))))

(defun stationary-p (problem point duals)
  "True when the rows combined with DUALS have the gradient of the objective
at POINT on every variable: zero where there is no objective."
  (let ((coefficients (combine-rows problem duals))
        (gradient (gradient problem point)))
    (loop for name in (problem-names problem)
          always (= (gethash name coefficients 0)
                    (gethash name gradient 0)))))

(defun no-gap-p (problem point duals)
  "True when the gradient of the objective at POINT times POINT is the
right-hand sides combined with DUALS: with stationarity, complementary
slackness. For a linear objective the left side is the objective at POINT
without its constant."
  (let ((gradient (gradient problem point)))
    (= (loop for name being the hash-keys of gradient using (hash-value slope)
             sum (* slope (gethash name point 0)))
       (nth-value 1 (combine-rows problem duals)))))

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
  "True when the objective of PROBLEM gets better for ever along RAY: its
linear part gets better and its quadratic part has no curvature there.
Never without an objective."
  (let ((slope (dot (%problem-terms problem) ray)))
    (and (zerop (curvature-along problem ray))
         (ecase (%problem-sense problem)
           (:minimize (minusp slope))
           (:maximize (plusp slope))
           ((nil) nil)))))

(defun check-certificate (problem certificate)
  "Check CERTIFICATE, the data SOLUTION-CERTIFICATE returns, against PROBLEM
with exact arithmetic, no backend and no search. Returns T; or NIL and a
reason: :MALFORMED, :UNSUPPORTED, :INFEASIBLE-POINT, :NOT-INTEGRAL,
:DUAL-SIGN, :STATIONARITY, :DUALITY-GAP, :NOT-A-CONTRADICTION, :NOT-A-RAY or
:NOT-IMPROVING. A :FEASIBLE claim is checked for any problem: its values are
a point of it, and nothing is said of optimality. An :OPTIMAL claim is
checked by the KKT conditions, with the gradient c + H x of a quadratic
objective at the values; an :UNBOUNDED claim needs a ray along which the
quadratic part has no curvature. For a problem with integer variables the
point must be integral and the rest is checked on the relaxation, which
proves the claim for the problem. For a problem with a soft row, a :lex
objective, an objective that is not convex or a black-box objective
:OPTIMAL and :UNBOUNDED claims are :UNSUPPORTED."
  (check-type problem problem)
  (multiple-value-bind (claim first second) (read-certificate problem certificate)
    (cond ((null claim)
           (values nil :malformed))
          ;; A soft row, a :lex objective, an objective that is not convex
          ;; or a function: what is a fact about the required rows, the
          ;; bounds and the kinds has a certificate, optimality has none.
          ((and (member claim '(:optimal :unbounded))
                (or (staged-problem-p problem)
                    (%problem-convexity problem)
                    (%problem-black-box problem)))
           (values nil :unsupported))
          (t
           ;; The table of the brief: per claim, the reasons in order, each
           ;; with the test that must hold.
           (let ((reason
                   (ecase claim
                     (:feasible
                      (point-reason problem first))
                     (:optimal
                      (let ((point first)
                            (duals second))
                        (cond ((point-reason problem point))
                              ;; no objective counts as minimising 0
                              ((not (signs-right-p problem duals
                                                   (if (eq (%problem-sense problem) :maximize)
                                                       '<=
                                                       '>=)))
                               :dual-sign)
                              ((not (stationary-p problem point duals))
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
                        ;; The ray need not be integral: a rational one
                        ;; scales to one that is.
                        (cond ((point-reason problem point))
                              ((not (ray-p problem ray))
                               :not-a-ray)
                              ((not (improving-p problem ray))
                               :not-improving)))))))
             (if reason
                 (values nil reason)
                 t))))))
