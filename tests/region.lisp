(in-package #:optimize-protocol/tests)

;;; The region of a problem (0.6.0): PROBLEM-REGION, and what the tests of
;;; IMPLIED-BOUNDS, ENTAILS-P, CHECK-ENTAILMENT and PROJECT share: an oracle
;;; that knows no elimination (public SOLVE on the reference backend), the
;;; stand-in backends, and the refusals the three operations have in common.

(defvar *region-sink* nil
  "Receives the value of a call that must signal, so that the compiler
cannot drop the call.")

(defun reference ()
  (make-instance 'reference-backend))

;;; The oracle

(defun real-twin (problem)
  "PROBLEM written again by hand as its region: every variable real with
its bounds, the required constraints as bare relations, nothing else. It
reads only the forms and the variable readers of 0.5.0."
  (make-problem
   :variables (loop for form in (problem-variables problem)
                    collect (list (variable-name form)
                                  :lower (variable-lower form)
                                  :upper (variable-upper form)))
   :constraints (loop for form in (problem-constraints problem)
                      for explicit = (and (consp form) (eq (first form) :constraint))
                      unless (and explicit
                                  (not (eq (getf (cdddr form) :strength :required)
                                           :required)))
                        collect (if explicit (third form) form))))

(defun terms-form (terms)
  (cons '+ (loop for (name . coefficient) in terms
                 collect (list '* coefficient name))))

(defun terms-at (terms values)
  (loop for (name . coefficient) in terms
        sum (* coefficient (rational (cdr (assoc name values))))))

(defun optimum (twin sense terms &optional (more '()))
  "The optimum of TERMS over the rows of TWIN and the relations MORE: a
rational, :UNBOUNDED or :INFEASIBLE. One SOLVE on the reference backend."
  (let ((solution (solve (make-problem :variables (problem-variables twin)
                                       :constraints (append (problem-constraints twin) more)
                                       :objective (list sense (terms-form terms)))
                         :backend (reference))))
    (ecase (solution-status solution)
      (:optimal (solution-objective solution))
      (:unbounded :unbounded)
      (:infeasible :infeasible))))

(defun oracle-bounds (problem terms constant)
  "What IMPLIED-BOUNDS must return for TERMS plus CONSTANT, as a list."
  (let* ((twin (real-twin problem))
         (lower (optimum twin :minimize terms))
         (upper (optimum twin :maximize terms)))
    (if (eq lower :infeasible)
        (list nil nil :infeasible)
        (list (if (eq lower :unbounded) nil (+ lower constant))
              (if (eq upper :unbounded) nil (+ upper constant))
              :bounds))))

(defun oracle-entailed-p (problem relation terms rhs)
  "True when every point of the region of PROBLEM has TERMS RELATION RHS."
  (let ((twin (real-twin problem)))
    (flet ((at-most-p ()
             (let ((upper (optimum twin :maximize terms)))
               (or (eq upper :infeasible) (and (rationalp upper) (<= upper rhs)))))
           (at-least-p ()
             (let ((lower (optimum twin :minimize terms)))
               (or (eq lower :infeasible) (and (rationalp lower) (>= lower rhs))))))
      (ecase relation
        (<= (at-most-p))
        (>= (at-least-p))
        (= (and (at-most-p) (at-least-p)))))))

(defun feasible-at-p (twin point)
  "True when TWIN has a point whose variables in POINT, ((name . value)
...), have those values."
  (let ((solution (solve (make-problem
                          :variables (problem-variables twin)
                          :constraints (append (problem-constraints twin)
                                               (loop for (name . value) in point
                                                     collect (list '= name value))))
                         :backend (reference))))
    (not (eq (solution-status solution) :infeasible))))

(defun budget-reports (thunk allowance)
  "Call THUNK. Each time the budget runs out, ALLOWANCE more steps are
allowed with STORE-VALUE, or none when ALLOWANCE is NIL. Two values: the
values of THUNK as a list, and the budgets the condition reported."
  (let ((reported '()))
    (values (handler-bind ((optimize-budget-exceeded
                             (lambda (condition)
                               (push (optimize-budget-exceeded-budget condition) reported)
                               (when allowance
                                 (store-value allowance condition)))))
              (multiple-value-list (funcall thunk)))
            (reverse reported))))

;;; Stand-in backends

(defclass inexact-backend (recording-backend)
  ()
  (:default-initargs :capabilities (list :linear :duals :certificate))
  (:documentation "A float backend's capabilities: everything but :EXACT.
It must never be asked."))

(defclass unlimited-backend ()
  ((solves :initform 0 :accessor unlimited-backend-solves))
  (:documentation "The reference backend's answers with no budget: its
solves never run out, so only the protocol's own count can."))

(defmethod backend-capabilities ((backend unlimited-backend))
  (list :linear :exact :duals :certificate))

(defmethod backend-solve ((backend unlimited-backend) problem &key budget)
  (declare (ignore budget))
  (incf (unlimited-backend-solves backend))
  (backend-solve (reference) problem))

(defclass own-bounds-backend (recording-backend)
  ((bounds-calls :initform '() :accessor own-bounds-backend-bounds-calls)
   (entails-calls :initform '() :accessor own-bounds-backend-entails-calls))
  (:default-initargs :capabilities (list :linear :exact :bounds))
  (:documentation "A backend with its own BACKEND-IMPLIED-BOUNDS and
BACKEND-ENTAILS-P: it records (problem argument budget) per call and
answers through the reference backend. Its BACKEND-SOLVE must not be
asked."))

(defmethod backend-implied-bounds ((backend own-bounds-backend) problem expression
                                   &key budget)
  (push (list problem expression budget) (own-bounds-backend-bounds-calls backend))
  (implied-bounds problem expression :backend (reference)))

(defmethod backend-entails-p ((backend own-bounds-backend) problem constraint &key budget)
  (push (list problem constraint budget) (own-bounds-backend-entails-calls backend))
  (entails-p problem constraint :backend (reference)))

(defclass own-project-backend (recording-backend)
  ((project-calls :initform '() :accessor own-project-backend-project-calls))
  (:default-initargs :capabilities (list :linear :exact :project))
  (:documentation "A backend with its own BACKEND-PROJECT: it records
(problem variables budget) per call and answers through the reference
backend."))

(defmethod backend-project ((backend own-project-backend) problem variables &key budget)
  (push (list problem variables budget) (own-project-backend-project-calls backend))
  (project problem variables :backend (reference)))

;;; Fixed problems. The arithmetic is in the docstrings.

(defun kite-problem (&key soft)
  "c1: x + y <= 4, c2: x - y <= 2, x >= 0, y >= 0: the quadrilateral with
the vertices (0 0), (2 0), (3 1) and (0 4). So x is in [0, 3] (c1 + c2
reads 2x <= 6), y in [0, 4], x + y in [0, 4], x - y in [-4, 2] and 2x + y
at most 7, at (3 1). With SOFT, a weak wish and an objective that point
outside the region: they must change nothing."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints (append '((:constraint c1 (<= (+ x y) 4)))
                                     (and soft '((:constraint wish (= x 100) :strength :weak)))
                                     '((:constraint c2 (<= (- x y) 2))))
                :objective (and soft '(:maximize (+ x y)))))

(defun thirds-problem ()
  "s: x + y <= 1, t: x - 2y = 0, x >= 0, y >= 0. On the line x = 2y the
row s reads 3y <= 1: y is in [0, 1/3], x in [0, 2/3], x + y in [0, 1]."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint s (<= (+ x y) 1))
                               (:constraint tie (= (- x (* 2 y)) 0)))))

(defun crossed-problem ()
  "lo: x >= 5 against hi: x <= 3; y is free. The region is empty, and
lo - hi reads 0 >= 2: the Farkas multipliers are lo: -1, hi: 1."
  (make-problem :variables '(x y)
                :constraints '((:constraint lo (>= x 5))
                               (:constraint hi (<= x 3)))))

(defun wedge-problem ()
  "r: x - y <= 1, x >= 0, y >= 0: unbounded along (1 1). x and y have no
upper bound, x - y is in (-inf, 1]."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint r (<= (- x y) 1)))))

(defun halves-problem ()
  "The relaxation is not the integer problem. n is an integer in [0, 3]
and b a Boolean; r: 2n <= 3, g: 3b >= 1. Over the reals n is in [0, 3/2]
and b in [1/3, 1]; over the integers n is in {0, 1} and b is 1."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 3) (b :kind :boolean))
                :constraints '((:constraint r (<= (* 2 n) 3))
                               (:constraint g (>= (* 3 b) 1)))))

;;; PROBLEM-REGION

(deftest region-of-a-plain-problem-is-the-problem
  (let* ((problem (kite-problem))
         (region (problem-region problem)))
    (ok (equal (problem-rows region) (problem-rows problem)))
    (ok (equal (problem-variables region) '((x :lower 0) (y :lower 0))))
    (ok (equal (problem-constraints region)
               '((:constraint c1 (<= (+ x y) 4)) (:constraint c2 (<= (- x y) 2)))))
    (ok (null (problem-objective region)))
    (ok (equal (problem-requirements region) '(:linear)))))

(deftest region-has-no-soft-rows-no-levels-and-no-objective
  (let* ((problem (make-problem
                   :variables '(x y)
                   :constraints '((<= x 4)
                                  (:constraint wish (= x 9) :strength :loose)
                                  (>= y 1)
                                  (:constraint more (>= y 7) :strength (:firm 2))
                                  (:constraint cap (<= (+ x y) 6) :strength :required))
                   :levels '(:firm :loose)
                   :objective '(:lex (:maximize x) (:minimize y))))
         (region (problem-region problem)))
    ;; the rows keep their ids: 0, 2 and cap
    (ok (equal (problem-rows region) (problem-rows problem)))
    (ok (equal (mapcar #'first (problem-rows region)) '(0 2 cap)))
    (ok (null (problem-soft-rows region)))
    (ok (null (problem-objective region)))
    (ok (null (problem-objective-stages region)))
    (ok (equal (problem-levels region) '(:strong :medium :weak)))
    (ok (null (getf (rest (problem-form region)) :levels)))
    (ok (equal (problem-requirements region) '(:linear)))))

(deftest region-reads-every-variable-as-real
  (let* ((problem (halves-problem))
         (region (problem-region problem)))
    (ok (equal (problem-rows region) (problem-rows problem)))
    (ok (equal (mapcar #'variable-kind (problem-variables region)) '(:real :real)))
    (ok (null (problem-integer-variables region)))
    (ok (equal (problem-requirements region) '(:linear)))
    ;; a Boolean keeps its range as bounds
    (ok (equal (mapcar #'variable-lower (problem-variables region)) '(0 0)))
    (ok (equal (mapcar #'variable-upper (problem-variables region)) '(3 1)))))

(deftest-parametrize region-variable-forms
    ((given expected)
     :rows '((x x)
             ((x :lower 0.5d0) (x :lower 0.5d0))
             ((x :kind :real :upper 2) (x :kind :real :upper 2))
             ((x :kind :integer) x)
             ((x :kind :integer :lower 2) (x :lower 2))
             ((x :kind :integer :upper 7/2) (x :upper 7/2))
             ((x :upper 3 :kind :integer :lower 0.5d0) (x :lower 1/2 :upper 3))
             ((x :kind :boolean) (x :lower 0 :upper 1))
             ((x :kind :boolean :lower 1/2) (x :lower 1/2 :upper 1))
             ((x :kind :boolean :lower -3 :upper 9) (x :lower 0 :upper 1))
             ;; an empty range is kept: the region is empty, not an error
             ((x :kind :boolean :lower 2) (x :lower 2 :upper 1))))
  ;; A real variable keeps its form as given. Any other is the name alone
  ;; when it has no bound, else (name :lower L :upper U) with the bounds it
  ;; has, as rationals.
  (let ((region (problem-region (make-problem :variables (list given)))))
    (ok (equal (problem-variables region) (list expected)))))

(deftest region-of-a-quadratic-problem
  (let* ((problem (make-problem :variables '((x :lower 0) y)
                                :constraints '((<= (+ x y) 3))
                                :objective '(:minimize (+ (square x) (square (- y 1))))))
         (region (problem-region problem)))
    (ok (equal (problem-rows region) (problem-rows problem)))
    (ok (equal (problem-requirements region) '(:linear)))))

(deftest region-of-a-region-is-itself
  (dolist (problem (list (kite-problem :soft t) (halves-problem) (crossed-problem)))
    (let ((region (problem-region problem)))
      (ok (equal (problem-form (problem-region region)) (problem-form region))))))

(deftest region-wants-a-problem
  (ok (signals (setf *region-sink* (problem-region '(:problem :variables (x)))) 'type-error)))

(deftest-parametrize region-of-generated-problems
    ((seed) :rows (loop for seed from 0 below 12 collect (list seed)))
  (dolist (problem (list (random-soft-problem seed)
                         (random-integer-problem seed)
                         (random-squared-problem seed)))
    (let ((region (problem-region problem)))
      (ok (equal (problem-rows region) (problem-rows problem)))
      ;; and, up to the ids, those of the problem written again by hand
      (ok (equal (mapcar #'rest (problem-rows region))
                 (mapcar #'rest (problem-rows (real-twin problem)))))
      (ok (equal (problem-requirements region) '(:linear)))
      (ok (null (problem-soft-rows region)))
      (ok (null (problem-objective region))))))

;;; What the three operations share: the backend is chosen as SOLVE chooses
;;; it and must declare :LINEAR and :EXACT; the arguments are read first.

(defun region-operations ()
  "((name function) ...): each function takes a problem and the backend
keywords, calls one operation on the kite and returns its values as a
list."
  (list (list :implied-bounds
              (lambda (problem &rest keys)
                (multiple-value-list (apply #'implied-bounds problem 'x keys)))
              '(0 3 :bounds))
        (list :entails-p
              (lambda (problem &rest keys)
                (multiple-value-list (apply #'entails-p problem '(<= x 3) keys)))
              '(t (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) t))
        (list :project
              (lambda (problem &rest keys)
                (multiple-value-bind (result status) (apply #'project problem '(x) keys)
                  (list (and result (problem-form result)) status)))
              '((:problem :variables ((x :lower 0 :upper 3)) :constraints nil :objective nil)
                :projected))))

(deftest-parametrize region-operations-answer-on-the-reference-backend
    ((index) :rows '((0) (1) (2)))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    (ok (equal (funcall operation (kite-problem) :backend (reference)) expected))
    ;; and on the default backend
    (ok (equal (let ((*optimize-backend* (reference)))
                 (funcall operation (kite-problem)))
               expected))))

(deftest-parametrize region-operations-without-a-backend
    ((index) :rows '((0) (1) (2)))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    (ok (signals (let ((*optimize-backend* nil))
                   (setf *region-sink* (funcall operation (kite-problem))))
            'optimize-no-backend))
    ;; USE-BACKEND goes on with the backend it is given
    (let* ((restart-seen nil)
           (values (let ((*optimize-backend* nil))
                     (handler-bind ((optimize-no-backend
                                      (lambda (condition)
                                        (setf restart-seen
                                              (and (find-restart 'use-backend condition) t))
                                        (use-backend (reference) condition))))
                       (funcall operation (kite-problem))))))
      (ok restart-seen)
      (ok (equal values expected)))))

(deftest-parametrize region-operations-refuse-an-inexact-backend
    ((index) :rows '((0) (1) (2)))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    (let* ((inexact (make-instance 'inexact-backend))
           (seen nil)
           (values (handler-bind ((optimize-unsupported
                                    (lambda (condition)
                                      (setf seen
                                            (list (optimize-unsupported-backend condition)
                                                  (optimize-unsupported-missing condition)
                                                  (and (find-restart 'use-backend condition)
                                                       t)))
                                      (use-backend (reference) condition))))
                     (funcall operation (kite-problem) :backend inexact))))
      ;; refused before it runs, for what it lacks; the answer is the
      ;; other backend's
      (ok (equal seen (list inexact '(:exact) t)))
      (ok (null (recording-backend-calls inexact)))
      (ok (equal values expected))
      (ok (signals (setf *region-sink* (funcall operation (kite-problem) :backend inexact))
              'optimize-unsupported)))))

(deftest-parametrize region-operations-check-the-backend-use-backend-gives
    ((index) :rows '((0) (1) (2)))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    (let* ((first-inexact (make-instance 'inexact-backend))
           (second-inexact (make-instance 'inexact-backend))
           (refused '())
           (values (handler-bind ((optimize-unsupported
                                    (lambda (condition)
                                      (push (optimize-unsupported-backend condition) refused)
                                      (use-backend (if (rest refused)
                                                       (reference)
                                                       second-inexact)
                                                   condition))))
                     (funcall operation (kite-problem) :backend first-inexact))))
      (ok (equal (reverse refused) (list first-inexact second-inexact)))
      (ok (equal values expected)))))

(deftest-parametrize region-operations-need-no-integer-capability
    ((index) :rows '((0) (1) (2)))
  ;; Only the region is solved: a backend without :INTEGER takes a problem
  ;; with integer variables, and its solves see none.
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name expected))
    (let* ((backend (make-instance 'plain-backend))
           (problem (make-problem :variables '((x :kind :integer :lower 0) (y :kind :boolean))
                                  :constraints '((:constraint c1 (<= (+ x y) 4))
                                                 (:constraint c2 (<= (- x y) 2))))))
      (ok (not (member :integer (backend-capabilities backend))))
      (ok (funcall operation problem :backend backend))
      (ok (plusp (plain-backend-solves backend))))))

(deftest-parametrize region-operations-ignore-soft-rows-and-objectives
    ((index) :rows '((0) (1) (2)))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    (ok (equal (funcall operation (kite-problem :soft t) :backend (reference)) expected))))

(deftest-parametrize region-operations-run-out-of-budget
    ((index out) :rows '((0 (nil nil :budget))
                         (1 (nil nil nil))
                         (2 (nil :budget))))
  (destructuring-bind (name operation expected) (nth index (region-operations))
    (declare (ignore name))
    ;; every operation runs at least one solve, and every solve takes at
    ;; least one step: a budget of 0 always runs out
    (multiple-value-bind (values reported)
        (budget-reports (lambda () (funcall operation (kite-problem)
                                            :backend (reference) :budget 0))
                        nil)
      (ok (equal (first values) out))
      (ok (plusp (length reported)))
      (ok (every #'zerop reported)))
    ;; STORE-VALUE goes on to the answer an unlimited run gives
    (multiple-value-bind (values reported)
        (budget-reports (lambda () (funcall operation (kite-problem)
                                            :backend (reference) :budget 0))
                        1000000)
      (ok (equal (first values) expected))
      (ok (plusp (length reported)))
      (ok (every #'zerop reported)))
    ;; a generous budget is never reported
    (multiple-value-bind (values reported)
        (budget-reports (lambda () (funcall operation (kite-problem)
                                            :backend (reference) :budget 1000000))
                        nil)
      (ok (equal (first values) expected))
      (ok (null reported)))))

(deftest budget-exceeded-is-not-an-error-for-the-region-operations
  ;; an ERROR handler sees nothing: OPTIMIZE-BUDGET-EXCEEDED is signalled
  ;; with SIGNAL and is a status when nobody handles it
  (ok (equal (handler-case (multiple-value-list
                            (implied-bounds (kite-problem) 'x :backend (reference) :budget 0))
               (error () :an-error))
             '(nil nil :budget)))
  (ok (equal (handler-case (multiple-value-list
                            (entails-p (kite-problem) '(<= x 3) :backend (reference) :budget 0))
               (error () :an-error))
             '(nil nil nil)))
  (ok (equal (handler-case (multiple-value-list
                            (project (kite-problem) '(x) :backend (reference) :budget 0))
               (error () :an-error))
             '(nil :budget))))
