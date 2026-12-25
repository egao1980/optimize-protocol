(in-package #:optimize-protocol/conformance)

;;; Conformance, 0.6.0: the region of a problem. IMPLIED-BOUNDS, ENTAILS-P
;;; and PROJECT on the backend under test, which gets them from the protocol
;;; when it declares :LINEAR and :EXACT, with or without methods of its own
;;; (:BOUNDS, :PROJECT). Bounds and projections are exact and canonical, so
;;; they are compared with EQUAL: with values worked by hand, and with the
;;; reference backend's on generated problems. Evidence is not unique: it is
;;; given to CHECK-ENTAILMENT.

(defmacro with-exact-backend (&body body)
  `(cond ((not (capable-p :exact))
          (skip "the backend does not declare :exact"))
         (t ,@body)))

(defun region-reference ()
  (make-instance 'reference-backend))

(defun region-bounds (problem expression &key (backend *backend*) budget)
  (multiple-value-list (implied-bounds problem expression :backend backend :budget budget)))

(defun region-entailment (problem constraint &key (backend *backend*) budget)
  (multiple-value-list (entails-p problem constraint :backend backend :budget budget)))

(defun region-projection (problem variables &key (backend *backend*) budget)
  "(form status); the form is NIL when there is no result."
  (multiple-value-bind (result status)
      (project problem variables :backend backend :budget budget)
    (list (and result (problem-form result)) status)))

(defun evidence-expected-p ()
  (and (capable-p :duals) (capable-p :certificate)))

(defun expect-entailment (problem constraint entailed-p)
  "The backend decides CONSTRAINT on the region of PROBLEM as ENTAILED-P.
Evidence, which a backend with :DUALS and :CERTIFICATE must give, is of the
kind the answer needs and is accepted by CHECK-ENTAILMENT."
  (destructuring-bind (answer evidence decided-p) (region-entailment problem constraint)
    (ok (eq (and answer t) entailed-p))
    (ok (eq decided-p t))
    (when (evidence-expected-p)
      (ok (consp evidence)))
    (when evidence
      (ok (member (first evidence)
                  (if entailed-p '(:entailed :infeasible) '(:not-entailed))))
      (ok (eq (check-entailment problem constraint evidence) t)))))

;;; Fixed problems, with the answers worked by hand

(defun region-kite-problem ()
  "c1: x + y <= 4, c2: x - y <= 2, x >= 0, y >= 0: the quadrilateral with
the vertices (0 0), (2 0), (3 1), (0 4). x is in [0, 3], y in [0, 4],
x + y in [0, 4], x - y in [-4, 2], 2x + y in [0, 7] (7 at (3 1))."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint c1 (<= (+ x y) 4))
                               (:constraint c2 (<= (- x y) 2)))
                :objective '(:minimize (+ x y))))

(defun region-wedge-problem ()
  "r: x - y <= 1, x >= 0, y >= 0: unbounded along (1 1)."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint r (<= (- x y) 1)))))

(defun region-crossed-problem ()
  "lo: x >= 5 against hi: x <= 3: no point."
  (make-problem :variables '(x y)
                :constraints '((:constraint lo (>= x 5)) (:constraint hi (<= x 3)))))

(defun region-tent-problem ()
  "a: z <= x, b: z <= y, c: x + y + z <= 6, z >= 0. Without z: the triangle
x >= 0, y >= 0, x + y <= 6. Without y: z >= 0, z <= x, x + 2z <= 6."
  (make-problem :variables '(x y (z :lower 0))
                :constraints '((:constraint a (<= z x))
                               (:constraint b (<= z y))
                               (:constraint c (<= (+ x y z) 6)))))

(defun region-halves-problem ()
  "n an integer in [0, 3] with r: 2n <= 3, b a Boolean with g: 3b >= 1. Over
the integers n is 0 or 1 and b is 1; the region, which reads them as real,
has n in [0, 3/2] and b in [1/3, 1]."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 3) (b :kind :boolean))
                :constraints '((:constraint r (<= (* 2 n) 3))
                               (:constraint g (>= (* 3 b) 1)))))

(defun region-fixed-problem (name)
  (ecase name
    (kite (region-kite-problem))
    (wedge (region-wedge-problem))
    (crossed (region-crossed-problem))
    (tent (region-tent-problem))
    (halves (region-halves-problem))))

;;; IMPLIED-BOUNDS

(deftest-parametrize implied-bounds-of-fixed-problems
    ((name expression expected)
     :rows '((kite x (0 3 :bounds))
             (kite y (0 4 :bounds))
             (kite (+ x y) (0 4 :bounds))
             (kite (- x y) (-4 2 :bounds))
             ;; the constant of the expression is in the bounds
             (kite (+ (* 2 x) y 1) (1 8 :bounds))
             (kite 5 (5 5 :bounds))
             ;; NIL is no bound
             (wedge x (0 nil :bounds))
             (wedge (- x y) (nil 1 :bounds))
             (wedge (- y x) (-1 nil :bounds))
             ;; an empty region has no bounds
             (crossed x (nil nil :infeasible))
             (crossed y (nil nil :infeasible))
             ;; x + y + z <= 6 with z <= x and z <= y: z is at most 2
             (tent z (0 2 :bounds))
             (tent (+ x y) (0 6 :bounds))
             ;; integer variables are read as real: 3/2, not 1
             (halves n (0 3/2 :bounds))
             (halves b (1/3 1 :bounds))
             (halves (+ n b) (1/3 5/2 :bounds))))
  (with-exact-backend
    (ok (equal (region-bounds (region-fixed-problem name) expression) expected))))

;;; ENTAILS-P

(deftest-parametrize entailment-on-fixed-problems
    ((name constraint entailed-p)
     :rows '((kite (<= x 3) t)
             (kite (<= x 4) t)
             (kite (<= x 5/2) nil)
             (kite (>= (- x y) -4) t)
             (kite (>= (- x y) -3) nil)
             (kite (<= (+ (* 2 x) y) 7) t)
             (kite (:constraint named (<= (+ (* 2 x) y) 13/2)) nil)
             (kite (= x 3) nil)
             (kite (<= 0 1) t)
             (kite (<= 1 0) nil)
             ;; the counterexample is along the ray
             (wedge (<= x 100) nil)
             (wedge (<= (- x y) 1) t)
             (wedge (>= (+ x y) 0) t)
             ;; an empty region entails everything
             (crossed (<= y 0) t)
             (crossed (= x 4) t)
             (crossed (<= 1 0) t)
             (tent (<= z 2) t)
             (tent (<= (* 3 z) 5) nil)
             ;; true of every integer point, not of the region
             (halves (<= n 1) nil)
             (halves (= b 1) nil)
             (halves (<= (* 2 n) 3) t)))
  (with-exact-backend
    (expect-entailment (region-fixed-problem name) constraint entailed-p)))

(deftest an-equality-is-entailed-with-both-sides
  (with-exact-backend
    (let ((problem (make-problem :variables '(x y)
                                 :constraints '((:constraint e (= (+ x y) 2))
                                                (:constraint f (= (- x y) 0))))))
      (expect-entailment problem '(= x 1) t)
      (expect-entailment problem '(= (+ (* 3 x) y) 4) t)
      (expect-entailment problem '(= x 2) nil)
      (when (evidence-expected-p)
        (let ((evidence (second (region-entailment problem '(= x 1)))))
          (ok (eq (first evidence) :entailed))
          (ok (and (getf (rest evidence) :at-most) (getf (rest evidence) :at-least) t)))))))

(deftest evidence-of-an-empty-region-is-its-certificate
  (with-exact-backend
    (when (evidence-expected-p)
      (let ((evidence (second (region-entailment (region-crossed-problem) '(<= y 0)))))
        (ok (eq (first evidence) :infeasible))
        (ok (check-certificate (region-crossed-problem) evidence))))))

;;; PROJECT

(deftest-parametrize projections-of-fixed-problems
    ((name variables expected-variables expected-constraints)
     :rows '((kite (x) ((x :lower 0 :upper 3)) ())
             (kite (y) ((y :lower 0 :upper 4)) ())
             (kite (y x) ((x :lower 0) (y :lower 0))
              ((<= (+ (* 1 x) (* -1 y)) 2) (<= (+ (* 1 x) (* 1 y)) 4)))
             (kite () () ())
             (wedge (x) ((x :lower 0)) ())
             (tent (x y) ((x :lower 0) (y :lower 0)) ((<= (+ (* 1 x) (* 1 y)) 6)))
             (tent (x z) (x (z :lower 0))
              ((<= (+ (* -1 x) (* 1 z)) 0) (<= (+ (* 1 x) (* 2 z)) 6)))
             (tent (z) ((z :lower 0 :upper 2)) ())
             ;; the relaxation, the kinds kept
             (halves (n) ((n :lower 0 :upper 3/2 :kind :integer)) ())
             (halves (b) ((b :lower 1/3 :upper 1 :kind :boolean)) ())))
  (with-exact-backend
    (ok (equal (region-projection (region-fixed-problem name) variables)
               (list (list :problem :variables expected-variables
                                    :constraints expected-constraints :objective nil)
                     :projected)))))

(deftest projection-of-an-empty-region
  (with-exact-backend
    (ok (equal (region-projection (region-crossed-problem) '(y))
               '((:problem :variables (y) :constraints ((<= 0 -1)) :objective nil)
                 :infeasible)))
    (ok (equal (region-projection
                (make-problem :variables '((n :kind :integer :lower 2 :upper 1) y))
                '(n y))
               '((:problem :variables ((n :kind :integer) y) :constraints ((<= 0 -1))
                  :objective nil)
                 :infeasible)))))

(deftest projection-finds-the-equalities
  (with-exact-backend
    ;; x <= y <= z <= x is the line x = y = z
    (ok (equal (region-projection (make-problem :variables '(x y z)
                                                :constraints '((<= x y) (<= y z) (<= z x)))
                                  '(x y z))
               '((:problem :variables (x y z)
                  :constraints ((= (+ (* 1 x) (* -1 z)) 0) (= (+ (* 1 y) (* -1 z)) 0))
                  :objective nil)
                 :projected)))
    ;; x + y = 3 and x - y = 1 is the point (2 1)
    (ok (equal (region-projection (make-problem :variables '(x y)
                                                :constraints '((= (+ x y) 3) (= (- x y) 1)))
                                  '(x y))
               '((:problem :variables ((x :lower 2 :upper 2) (y :lower 1 :upper 1))
                  :constraints nil :objective nil)
                 :projected)))))

(deftest projection-writes-coprime-integers-in-order
  (with-exact-backend
    ;; In coprime integers, written <=:
    ;;   x/2 + y/3 <= 1     3x + 2y <= 6
    ;;   4x + 6y >= 2      -2x - 3y <= -1
    ;;   x - y <= 1/2       2x - 2y <= 1
    ;;   x - y >= -1/4     -4x + 4y <= 1
    ;; in ascending order of (coefficient of x, coefficient of y)
    (ok (equal (region-projection
                (make-problem :variables '(x y)
                              :constraints '((<= (+ (/ x 2) (/ y 3)) 1)
                                             (>= (+ (* 4 x) (* 6 y)) 2)
                                             (<= (- x y) 1/2)
                                             (>= (- x y) -0.25d0)))
                '(x y))
               '((:problem :variables (x y)
                  :constraints ((<= (+ (* -4 x) (* 4 y)) 1)
                                (<= (+ (* -2 x) (* -3 y)) -1)
                                (<= (+ (* 2 x) (* -2 y)) 1)
                                (<= (+ (* 3 x) (* 2 y)) 6))
                  :objective nil)
                 :projected)))))

(deftest projection-keeps-only-the-rows-that-are-needed
  (with-exact-backend
    ;; l1: z >= x, l2: z >= y, u1: z <= 4, u2: z <= x + y, far: x + y <= 10.
    ;; Without z: x <= 4, y <= 4, y >= 0, x >= 0; on that square x + y is at
    ;; most 8, so far is not needed. All four rows are bounds.
    (ok (equal (region-projection
                (make-problem :variables '(x y z)
                              :constraints '((>= z x) (>= z y) (<= z 4) (<= z (+ x y))
                                             (<= (+ x y) 10)))
                '(x y))
               '((:problem :variables ((x :lower 0 :upper 4) (y :lower 0 :upper 4))
                  :constraints nil :objective nil)
                 :projected)))
    ;; a row given twice, a multiple of it and a weaker one are one row
    (ok (equal (region-projection
                (make-problem :variables '(x y)
                              :constraints '((<= (+ x y) 6) (<= (+ y x) 6)
                                             (<= (+ (* 2 x) (* 2 y)) 12) (<= (+ x y) 8)))
                '(x y))
               '((:problem :variables (x y) :constraints ((<= (+ (* 1 x) (* 1 y)) 6))
                  :objective nil)
                 :projected)))))

;;; The oracle: generated problems, against the reference backend

(defun region-names (problem)
  (mapcar #'variable-name (problem-variables problem)))

(defun region-candidates (expression lower upper)
  "Constraints on EXPRESSION around its bounds: some hold on the region,
some do not."
  (append (and upper (list (list '<= expression upper)
                           (list '<= expression (- upper 1/2))
                           (list '= expression upper)))
          (and lower (list (list '>= expression lower)
                           (list '>= expression (+ lower 1/3))))
          (list (list '<= expression 0)
                (list '>= expression -1000))))

(defun expect-reference-region (problem)
  (let* ((names (region-names problem))
         (expressions (list (first names)
                            (list '+ (first names) (list '* -2 (second names)))
                            (cons '+ names))))
    (dolist (expression expressions)
      (let ((expected (region-bounds problem expression :backend (region-reference))))
        (ok (equal (region-bounds problem expression) expected))
        (dolist (constraint (region-candidates expression (first expected) (second expected)))
          (expect-entailment problem constraint
                             (and (first (region-entailment problem constraint
                                                            :backend (region-reference)))
                                  t)))))
    (dolist (variables (list names (list (first names)) (rest names) '()))
      (ok (equal (region-projection problem variables)
                 (region-projection problem variables :backend (region-reference)))))))

(deftest-parametrize generated-regions-equal-the-reference
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (with-exact-backend
    (expect-reference-region (random-problem seed))))

(deftest-parametrize generated-regions-of-integer-problems-equal-the-reference
    ((seed) :rows (loop for seed from 0 below 8 collect (list seed)))
  (with-exact-backend
    (expect-reference-region (random-integer-problem seed))))

(deftest-parametrize generated-regions-ignore-soft-rows
    ((seed) :rows (loop for seed from 0 below 8 collect (list seed)))
  (with-exact-backend
    (expect-reference-region (random-soft-problem seed))))

;;; Budget

(defun region-budget-run (thunk allowance)
  "Call THUNK. Each time the budget runs out ALLOWANCE more steps are
allowed with STORE-VALUE, or none when ALLOWANCE is NIL. Two values: what
THUNK returned, and the budgets the condition reported."
  (let ((reported '()))
    (values (handler-bind ((optimize-budget-exceeded
                             (lambda (condition)
                               (push (optimize-budget-exceeded-budget condition) reported)
                               (when allowance
                                 (store-value allowance condition)))))
              (funcall thunk))
            (reverse reported))))

(defun region-budget-cases ()
  "((thunk-of-budget answer-out-of-budget) ...) over the three operations."
  (list (list (lambda (budget)
                (region-bounds (region-tent-problem) '(+ x z) :budget budget))
              '(nil nil :budget))
        (list (lambda (budget)
                (let ((answer (region-entailment (region-tent-problem) '(<= z 2)
                                                 :budget budget)))
                  ;; the evidence is not unique: its kind is
                  (list (first answer) (first (second answer)) (third answer))))
              '(nil nil nil))
        (list (lambda (budget)
                (region-projection (region-tent-problem) '(x y) :budget budget))
              '(nil :budget))))

(deftest a-region-operation-without-budget-left-says-so
  (with-exact-backend
    (loop for (run out-of-budget) in (region-budget-cases)
          do (multiple-value-bind (answer reported)
                 (region-budget-run (lambda () (funcall run 0)) nil)
               (ok (equal answer out-of-budget))
               ;; signalled, at least once, with the budget of the caller
               (ok (consp reported))
               (ok (every (lambda (budget) (eql budget 0)) reported))))))

(deftest store-value-goes-on-to-the-answer-about-the-region
  (with-exact-backend
    (loop for (run out-of-budget) in (region-budget-cases)
          for unlimited = (funcall run nil)
          do (ok (not (equal unlimited out-of-budget)))
             (multiple-value-bind (answer reported)
                 (region-budget-run (lambda () (funcall run 0)) 1000)
               (ok (equal answer unlimited))
               (ok (consp reported))
               (ok (every (lambda (budget) (eql budget 0)) reported)))
             ;; a budget that is enough is never reported
             (multiple-value-bind (answer reported)
                 (region-budget-run (lambda () (funcall run 100000)) nil)
               (ok (equal answer unlimited))
               (ok (null reported))))))

;;; For every backend: without :EXACT there is no region operation

(defun region-refusal (thunk)
  "Two values: the OPTIMIZE-UNSUPPORTED condition THUNK signals, or NIL,
and whether USE-BACKEND was there to take."
  (handler-case
      (handler-bind ((optimize-unsupported
                       (lambda (condition)
                         (return-from region-refusal
                           (values condition
                                   (and (find-restart 'use-backend condition) t))))))
        (funcall thunk)
        (values nil nil))
    (optimize-error () (values nil nil))))

(deftest a-backend-without-exact-is-refused-the-region-operations
  (cond ((capable-p :exact)
         (skip "the backend declares :exact"))
        (t
         (dolist (thunk (list (lambda () (region-bounds (region-kite-problem) 'x))
                              (lambda () (region-entailment (region-kite-problem) '(<= x 3)))
                              (lambda () (region-projection (region-kite-problem) '(x)))))
           (multiple-value-bind (condition use-backend-p) (region-refusal thunk)
             (ok (typep condition 'optimize-unsupported))
             (ok (and condition (eq (optimize-unsupported-backend condition) *backend*)))
             (ok (and condition (member :exact (optimize-unsupported-missing condition)) t))
             (ok use-backend-p))))))
