(in-package #:optimize-protocol/tests)

;;; ENTAILS-P (0.6.0): does every point of the region satisfy a constraint,
;;; and the evidence for the answer. Three values: entailed-p, evidence,
;;; decided-p. The evidence is checked by CHECK-ENTAILMENT and, apart from
;;; that, by hand: a counterexample is put into the rows with
;;; PROBLEM-SATISFIED-P and into the constraint with LINEAR-FORM.

(defun entailment (problem constraint &rest keys)
  (multiple-value-list
   (apply #'entails-p problem constraint :backend (reference) keys)))

(defun relation-parts (relation)
  "The relation symbol, the terms and the right-hand side of RELATION, by
LINEAR-FORM: lhs - rhs with the constant moved right."
  (multiple-value-bind (terms constant)
      (linear-form (list '- (second relation) (third relation)))
    (values (first relation) terms (- constant))))

(defun counterexample-p (problem relation evidence)
  "True when EVIDENCE is (:not-entailed :values V) with V a point of the
region of PROBLEM, a value for every variable, at which RELATION is false."
  (and (consp evidence)
       (eq (first evidence) :not-entailed)
       (let ((point (getf (rest evidence) :values)))
         (multiple-value-bind (symbol terms rhs) (relation-parts relation)
           (and (equal (mapcar #'car point)
                       (mapcar #'variable-name (problem-variables problem)))
                (problem-satisfied-p problem point)
                (not (funcall symbol (terms-at terms point) rhs)))))))

;;; Worked by hand, with the evidence. Each problem has one dual solution
;;; for the constraint asked, so the multipliers are fixed.

(deftest entailed-at-most-with-its-multipliers
  ;; c1 + c2 is 2x <= 6: half of each gives x <= 3
  (ok (equal (entailment (kite-problem) '(<= x 3))
             '(t (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) t)))
  ;; a weaker constraint has the same proof
  (ok (equal (entailment (kite-problem) '(<= x 7/2))
             '(t (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) t)))
  ;; a row of the problem is its own proof
  (ok (equal (entailment (kite-problem) '(<= (+ x y) 4))
             '(t (:entailed :at-most ((c1 . 1))) t)))
  ;; a multiple of a row: 3x - 3y <= 6 is three times c2
  (ok (equal (entailment (kite-problem) '(<= (* 3 (- x y)) 6))
             '(t (:entailed :at-most ((c2 . 3))) t)))
  ;; a bound is a row: y >= 0 written -y <= 0 is minus the row (:lower y)
  (ok (equal (entailment (kite-problem) '(<= (- y) 0))
             '(t (:entailed :at-most (((:lower y) . -1))) t))))

(deftest not-entailed-with-its-counterexample
  ;; x reaches 3 only at (3 1)
  (ok (equal (entailment (kite-problem) '(<= x 5/2))
             '(nil (:not-entailed :values ((x . 3) (y . 1))) t)))
  ;; x + y >= 1 fails only where x + y is least, at (0 0)
  (ok (equal (entailment (kite-problem) '(>= (+ x y) 1))
             '(nil (:not-entailed :values ((x . 0) (y . 0))) t))))

(deftest entailed-at-least-with-its-multipliers
  ;; g: x + y >= 2 and y <= 1 give x >= 1: g minus the row (:upper y)
  (let ((problem (make-problem :variables '(x (y :upper 1))
                               :constraints '((:constraint g (>= (+ x y) 2))))))
    (ok (equal (entailment problem '(>= x 1))
               '(t (:entailed :at-least ((g . 1) ((:upper y) . -1))) t)))
    (ok (equal (entailment problem '(>= x 0))
               '(t (:entailed :at-least ((g . 1) ((:upper y) . -1))) t)))
    ;; the same constraint written the other way round is an at-most
    (ok (equal (entailment problem '(<= 1 x))
               '(t (:entailed :at-most ((g . -1) ((:upper y) . 1))) t)))
    (ok (equal (entailment problem '(>= x 2))
               '(nil (:not-entailed :values ((x . 1) (y . 1))) t)))))

(deftest entailed-equalities-have-a-set-per-direction
  ;; e: x + y = 2, f: x - y = 0: the one point (1 1)
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((:constraint e (= (+ x y) 2))
                                              (:constraint f (= (- x y) 0))))))
    (ok (equal (entailment problem '(= x 1))
               '(t (:entailed :at-most ((e . 1/2) (f . 1/2)) :at-least ((e . 1/2) (f . 1/2))) t)))
    (ok (equal (entailment problem '(= (+ x (* 3 y)) 4))
               '(t (:entailed :at-most ((e . 2) (f . -1)) :at-least ((e . 2) (f . -1))) t)))
    (ok (equal (entailment problem '(= x 2))
               '(nil (:not-entailed :values ((x . 1) (y . 1))) t)))
    (ok (equal (entailment problem '(<= x 1))
               '(t (:entailed :at-most ((e . 1/2) (f . 1/2))) t)))))

(deftest an-equality-needs-both-directions
  ;; on the kite x + y <= 4 holds and x + y >= 4 does not
  (destructuring-bind (entailed-p evidence decided-p)
      (entailment (kite-problem) '(= (+ x y) 4))
    (ok (null entailed-p))
    (ok (eq decided-p t))
    (ok (counterexample-p (kite-problem) '(= (+ x y) 4) evidence))
    (ok (eq (check-entailment (kite-problem) '(= (+ x y) 4) evidence) t)))
  ;; on the line of the thirds problem x - 2y = 0 holds both ways
  (ok (equal (entailment (thirds-problem) '(= x (* 2 y)))
             '(t (:entailed :at-most ((tie . 1)) :at-least ((tie . 1))) t))))

(deftest entailment-with-exact-thirds
  (ok (equal (entailment (thirds-problem) '(<= x 2/3))
             ;; x = 2/3 (x + y) + 1/3 (x - 2y) <= 2/3
             '(t (:entailed :at-most ((s . 2/3) (tie . 1/3))) t)))
  (ok (equal (entailment (thirds-problem) '(<= (* 3 y) 1))
             ;; 3y = (x + y) - (x - 2y) <= 1
             '(t (:entailed :at-most ((s . 1) (tie . -1))) t)))
  (ok (equal (entailment (thirds-problem) '(<= x 0.5d0))
             '(nil (:not-entailed :values ((x . 2/3) (y . 1/3))) t))))

(deftest constant-constraints
  ;; true whatever the point: the empty combination proves it
  (ok (equal (entailment (kite-problem) '(<= 0 1)) '(t (:entailed :at-most ()) t)))
  (ok (equal (entailment (kite-problem) '(>= 1 0)) '(t (:entailed :at-least ()) t)))
  (ok (equal (entailment (kite-problem) '(= (- x x) 0))
             '(t (:entailed :at-most () :at-least ()) t)))
  ;; false whatever the point: any point of the region is a counterexample
  (destructuring-bind (entailed-p evidence decided-p) (entailment (kite-problem) '(<= 1 0))
    (ok (null entailed-p))
    (ok (eq decided-p t))
    (ok (counterexample-p (kite-problem) '(<= 1 0) evidence))))

(deftest a-named-constraint-is-its-relation
  (ok (equal (entailment (kite-problem) '(:constraint narrow (<= x 3)))
             '(t (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) t)))
  ;; the id plays no part: one the problem already uses is fine
  (ok (equal (entailment (kite-problem) '(:constraint c1 (<= x 5/2)))
             '(nil (:not-entailed :values ((x . 3) (y . 1))) t)))
  (ok (equal (entailment (kite-problem) '(:constraint 0 (<= x 3)))
             '(t (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) t))))

;;; An empty region entails everything

(deftest an-empty-region-entails-everything
  (dolist (constraint '((<= x 0) (>= y 100) (= (+ x y) 7) (<= 1 0)))
    (destructuring-bind (entailed-p evidence decided-p)
        (entailment (crossed-problem) constraint)
      (ok (eq entailed-p t))
      (ok (eq decided-p t))
      ;; the evidence is the Farkas certificate of the region: lo: -1, hi: 1
      ;; up to a positive factor
      (ok (and (consp evidence) (eq (first evidence) :infeasible)))
      (ok (eq (check-entailment (crossed-problem) constraint evidence) t))
      (ok (eq (check-certificate (crossed-problem) evidence) t))))
  (let ((multipliers (getf (rest (second (entailment (crossed-problem) '(<= x 0))))
                           :multipliers)))
    ;; lo: -1 and hi: 1 up to a positive factor: -x <= -5 and x <= 3 add up
    ;; to 0 <= -2
    (ok (equal (mapcar #'car multipliers) '(lo hi)))
    (ok (and (minusp (cdr (first multipliers)))
             (= (cdr (second multipliers)) (- (cdr (first multipliers))))))))

;;; Unbounded regions: the counterexample is built from a point and a ray

(deftest-parametrize a-counterexample-far-along-a-ray
    ((constraint)
     :rows '(((<= x 10))
             ((<= (+ x y) 1000000))
             ((>= (- x y) -50))
             ((= y 3))
             ((<= (+ x (* 1/3 y)) 77/3))))
  ;; On the wedge each of these fails only far from the origin, where no
  ;; vertex is: the solve is :UNBOUNDED and the point is the solve's point
  ;; moved along its ray until the constraint is false.
  (destructuring-bind (entailed-p evidence decided-p) (entailment (wedge-problem) constraint)
    (ok (null entailed-p))
    (ok (eq decided-p t))
    (ok (counterexample-p (wedge-problem) constraint evidence))
    (ok (eq (check-entailment (wedge-problem) constraint evidence) t))))

(deftest what-an-unbounded-region-does-entail
  (ok (equal (entailment (wedge-problem) '(<= (- x y) 1))
             '(t (:entailed :at-most ((r . 1))) t)))
  (ok (equal (entailment (wedge-problem) '(>= (+ x y) 0))
             '(t (:entailed :at-least (((:lower x) . 1) ((:lower y) . 1))) t))))

;;; Integer variables: the answer is about the relaxation

(deftest entailment-is-that-of-the-relaxation
  ;; T is true of the integer problem too, and the multipliers prove it
  (ok (equal (entailment (halves-problem) '(<= n 3/2))
             '(t (:entailed :at-most ((r . 1/2))) t)))
  ;; n <= 1 and b >= 1 hold for every integer point (n is 0 or 1, b is 1)
  ;; and not on the region: NIL, with a counterexample that is a point of
  ;; the relaxation and no integer point
  (dolist (constraint '((<= n 1) (>= b 1) (= b 1)))
    (destructuring-bind (entailed-p evidence decided-p)
        (entailment (halves-problem) constraint)
      (ok (null entailed-p))
      (ok (eq decided-p t))
      (ok (counterexample-p (halves-problem) constraint evidence))
      (ok (not (problem-integral-p (halves-problem) (getf (rest evidence) :values))))
      (ok (eq (check-entailment (halves-problem) constraint evidence) t)))))

(deftest entailment-ignores-soft-rows-and-the-objective
  ;; the wish x = 100 is not a row of the region
  (ok (equal (entailment (kite-problem :soft t) '(<= x 3))
             '(t (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) t)))
  (destructuring-bind (entailed-p evidence decided-p)
      (entailment (kite-problem :soft t) '(= x 100))
    (ok (null entailed-p))
    (ok (eq decided-p t))
    (ok (counterexample-p (kite-problem :soft t) '(= x 100) evidence))))

;;; A backend that gives no duals or no certificates: an answer, no evidence

(deftest-parametrize no-evidence-without-duals-and-certificates
    ((problem-name constraint entailed-p)
     :rows '((kite (<= x 3) t)
             (kite (<= x 5/2) nil)
             (kite (= (+ x y) 4) nil)
             (crossed (<= x 0) t)
             (wedge (<= x 10) nil)
             (wedge (<= (- x y) 1) t)))
  (let ((problem (ecase problem-name
                   (kite (kite-problem))
                   (crossed (crossed-problem))
                   (wedge (wedge-problem)))))
    (ok (equal (multiple-value-list
                (entails-p problem constraint :backend (make-instance 'plain-backend)))
               (list entailed-p nil t)))))

;;; What is refused

(deftest-parametrize constraints-that-are-refused
    ((constraint form)
     :rows '(;; a strength: the question is about a required constraint
             ((:constraint c (<= x 3) :strength :weak) (:constraint c (<= x 3) :strength :weak))
             ((:constraint c (<= x 3) :strength :required)
              (:constraint c (<= x 3) :strength :required))
             ((:constraint c) (:constraint c))
             ;; not a relation
             ((< x 3) (< x 3))
             ((<= x) (<= x))
             ((<= x 1 2) (<= x 1 2))
             (x x)
             ;; an unknown variable
             ((<= (+ x q) 3) q)
             ((:constraint c (>= q 0)) q)
             ((= (- q q) 0) q)
             ;; not an id
             ((:constraint nil (<= x 3)) nil)
             ((:constraint "c" (<= x 3)) "c")))
  (let ((condition (syntax-error-from
                    (lambda () (entails-p (kite-problem) constraint :backend (reference))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (and condition (equal (optimize-syntax-error-form condition) form)))))

(deftest-parametrize constraints-that-are-not-linear
    ((constraint)
     :rows '(((<= (* x y) 3))
             ((>= (square x) 0))
             ((= (/ 1 x) 2))))
  (ok (signals (setf *region-sink* (entails-p (kite-problem) constraint :backend (reference)))
          'optimize-syntax-error)))

(deftest entails-p-reads-the-constraint-before-it-looks-for-a-backend
  (ok (signals (let ((*optimize-backend* nil))
                 (setf *region-sink* (entails-p (kite-problem) '(<= q 1))))
          'optimize-syntax-error)))

;;; The backend side

(deftest a-backend-s-own-entailment-method-is-used
  (let ((backend (make-instance 'own-bounds-backend))
        (problem (halves-problem)))
    (ok (equal (multiple-value-list
                (entails-p problem '(:constraint named (<= n 3/2)) :backend backend :budget 9))
               '(t (:entailed :at-most ((r . 1/2))) t)))
    (let ((calls (own-bounds-backend-entails-calls backend)))
      (ok (= (length calls) 1))
      (destructuring-bind (region constraint budget) (first calls)
        ;; it is given the region, the relation without its name, the budget
        (ok (equal (problem-rows region) (problem-rows problem)))
        (ok (null (problem-integer-variables region)))
        (ok (equal constraint '(<= n 3/2)))
        (ok (eql budget 9))))
    (ok (null (recording-backend-calls backend)))))

(deftest the-default-entailment-method-asks-backend-solve
  (let ((backend (make-instance 'recording-backend :capabilities (list :linear :exact))))
    (ok (equal (multiple-value-list
                (entails-p (halves-problem) '(<= n 1) :backend backend :budget 5))
               '(nil nil nil)))
    (let ((calls (recording-backend-calls backend)))
      (ok (plusp (length calls)))
      (ok (every (lambda (call) (eql (second call) 5)) calls))
      (ok (every (lambda (call) (null (problem-integer-variables (first call)))) calls))
      (ok (every (lambda (call)
                   (equal (problem-rows (first call)) (problem-rows (halves-problem))))
                 calls)))))

;;; The oracle: generated problems and generated constraints

(defun candidate-constraints (problem seed)
  "A few relations over the variables of PROBLEM, some of them rows of
PROBLEM loosened or tightened, so that both answers occur."
  (let ((names (mapcar #'variable-name (problem-variables problem)))
        (rows (problem-rows problem)))
    (append
     (loop for (nil relation terms rhs) in rows
           for shift in '(0 1 -1 1/3 0 -2)
           collect (list relation (terms-form terms) (+ rhs shift)))
     (list (list '<= (first names) (- (mod seed 7) 2))
           (list '>= (cons '+ names) (- (mod seed 5) 3))
           (list '= (list '- (first names) (second names)) (mod seed 3))
           (list '<= (list '+ (first names) (list '* 2 (second names))) (+ 4 (mod seed 9)))))))

(defun expect-oracle-entailment (problem seed)
  (dolist (constraint (candidate-constraints problem seed))
    (multiple-value-bind (relation terms rhs) (relation-parts constraint)
      (multiple-value-bind (entailed-p evidence decided-p)
          (entails-p problem constraint :backend (reference))
        (let ((expected (oracle-entailed-p problem relation terms rhs)))
          (ok (eq decided-p t))
          (ok (eq entailed-p expected))
          ;; the reference backend declares :DUALS and :CERTIFICATE: there
          ;; is evidence, and it is accepted
          (ok (eq (check-entailment problem constraint evidence) t))
          (ok (member (first evidence) (if expected
                                           '(:entailed :infeasible)
                                           '(:not-entailed))))
          (unless expected
            (ok (counterexample-p problem constraint evidence))))))))

(deftest-parametrize entailment-of-generated-problems-equals-the-oracle
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (expect-oracle-entailment (random-problem seed) seed))

(deftest-parametrize entailment-of-generated-integer-problems-is-the-relaxation-s
    ((seed) :rows (loop for seed from 0 below 10 collect (list seed)))
  (expect-oracle-entailment (random-integer-problem seed) seed))
