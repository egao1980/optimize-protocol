(in-package #:optimize-protocol/conformance)

;;; Conformance, 0.5.0: integer and Boolean variables. For a backend that
;;; declares :INTEGER; the tests are skipped for one that does not, which
;;; is refused instead (the last test checks the refusal).
;;;
;;; An integer optimum found by search has no small proof, so what is asked
;;; of every answer with values is the checkable part: the values satisfy
;;; every row, every integer variable has an integer, and the :FEASIBLE
;;; certificate of those values is accepted. A certificate the backend
;;; gives, of whatever claim, must be accepted too. An answer the budget cut
;;; short is :FEASIBLE (it has values, not proven best) or :BUDGET (none).

(defmacro with-integer-backend (&body body)
  `(cond ((not (capable-p :integer))
          (skip "the backend does not declare :integer"))
         (t ,@body)))

(defun integral-p (problem values)
  (eq t (values (problem-integral-p problem values))))

(defun expect-integer-sound (problem solution)
  "The assertions that hold for the answer to any problem with integer
variables and at most one objective: the shape of the solution for its
status, a feasible and integral point and its objective for :OPTIMAL and
:FEASIBLE, a certificate that holds when there is one."
  (let ((status (solution-status solution))
        (names (mapcar #'variable-name (problem-variables problem)))
        (certificate (solution-certificate solution)))
    (ok (eq (solution-problem solution) problem))
    (ok (member status '(:optimal :feasible :infeasible :unbounded)))
    (cond ((member status '(:optimal :feasible))
           (let ((values (solution-values solution)))
             (ok (equal (mapcar #'car values) names))
             (ok (feasible-point-p problem values))
             (ok (integral-p problem values))
             (ok (eql (solution-objective solution) (objective-at problem values)))
             (ok (every (lambda (name)
                          (equal (multiple-value-list (solution-value solution name))
                                 (list (cdr (assoc name values)) t)))
                        names))
             (when (capable-p :exact)
               (ok (every #'rationalp (mapcar #'cdr values))))
             ;; the checkable part of the answer
             (ok (eq t (check-certificate problem (list :feasible :values values))))
             (when (eq status :feasible)
               (ok (null (solution-duals solution))))))
          (t
           (ok (null (solution-values solution)))
           (ok (null (solution-objective solution)))
           (ok (null (solution-duals solution)))))
    (when (capable-p :exact)
      (ok (solution-exact-p solution)))
    ;; A certificate is of the status, or the :FEASIBLE one of an optimum
    ;; proven by search; and it holds.
    (when certificate
      (ok (member (first certificate)
                  (case status
                    (:optimal '(:optimal :feasible))
                    (t (list status)))))
      (ok (eq t (check-certificate problem certificate))))
    (when (and (capable-p :certificate)
               (member status '(:optimal :feasible :unbounded)))
      (ok (consp certificate)))))

(defun expect-integer-optimum (problem objective &optional (values nil values-p))
  "The backend finds PROBLEM :OPTIMAL with OBJECTIVE; at VALUES, its only
optimal point, when they are given."
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eql (solution-objective solution) objective))
    (when values-p
      (ok (equal (solution-values solution) values)))
    (expect-integer-sound problem solution)
    ;; proven: the bound is the objective
    (when objective
      (ok (eql (solution-bound solution) objective))
      (ok (eql (solution-gap solution) 0)))
    solution))

;;; Fixed problems, each with its answer worked out by hand

(defun knapsack-problem ()
  "Maximise 5a + 4b + 3c over Booleans on weight: 2a + 3b + c <= 5. The
sets that fit: {a b} worth 9, {a c} 8, {b c} 7, and the single ones: 9 at
(1 1 0). The relaxation takes c, a and two thirds of b: 32/3 at (1 2/3 1),
not integral."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
                :constraints '((:constraint weight (<= (+ (* 2 a) (* 3 b) c) 5)))
                :objective '(:maximize (+ (* 5 a) (* 4 b) (* 3 c)))))

(defun integral-relaxation-problem ()
  "Maximise 3x + 2y over integers in [0, 5] on c: x + y <= 4, d: x <= 3.
The relaxation has one optimum, the vertex (3 1) where c and d meet, worth
11, and it is integral: the duals 2 on c and 1 on d prove it for the
integers too."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 5)
                             (y :kind :integer :lower 0 :upper 5))
                :constraints '((:constraint c (<= (+ x y) 4))
                               (:constraint d (<= x 3)))
                :objective '(:maximize (+ (* 3 x) (* 2 y)))))

(defun odd-problem (&key objective)
  "odd: 2x = 1 with x an integer in [0, 3]: the relaxation holds at 1/2, no
integer does. With y >= 0 beside it, an objective on y is unbounded on the
relaxation and the problem is still infeasible."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 3) (y :lower 0))
                :constraints '((:constraint odd (= (* 2 x) 1)))
                :objective objective))

(defun integer-conflict-problem ()
  "lo: x >= 5 and hi: x <= 3 over an integer in [0, 9]: the relaxation is
infeasible, with the Farkas multipliers -1 on lo and 1 on hi."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 9))
                :constraints '((:constraint lo (>= x 5))
                               (:constraint hi (<= x 3)))))

(defun integer-open-problem ()
  "Maximise n + y on r: y - n >= 1/2, n an integer in [0, 2], y >= 0:
feasible at (0 1/2), and y grows for ever."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 2) (y :lower 0))
                :constraints '((:constraint r (>= (- y n) 1/2)))
                :objective '(:maximize (+ n y))))

(defun cover-problem ()
  "Minimise s1 + s2 + s3 over Booleans on e1: s1 + s2 >= 1, e2: s2 + s3 >= 1,
e3: s1 + s3 >= 1: one set covers two of the three, so 2 (three ways). The
relaxation is 3/2 at (1/2 1/2 1/2)."
  (make-problem :variables '((s1 :kind :boolean) (s2 :kind :boolean) (s3 :kind :boolean))
                :constraints '((:constraint e1 (>= (+ s1 s2) 1))
                               (:constraint e2 (>= (+ s2 s3) 1))
                               (:constraint e3 (>= (+ s1 s3) 1)))
                :objective '(:minimize (+ s1 s2 s3))))

(defun mixed-third-problem ()
  "Maximise n + y on tie: 3y = n, s: 2n <= 3, n an integer in [0, 2], y
free: n is 0 or 1, so 4/3 at (1 1/3). The relaxation is 2 at (3/2 1/2)."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 2) y)
                :constraints '((:constraint tie (= (* 3 y) n))
                               (:constraint s (<= (* 2 n) 3)))
                :objective '(:maximize (+ n y))))

(defun integer-equality-problem ()
  "Minimise x + y over integers in [0, 10] on line: 3x + 2y = 11: the
integer points are (1 4) and (3 1), so 4 at (3 1). The relaxation is 11/3
at (11/3 0)."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 10)
                             (y :kind :integer :lower 0 :upper 10))
                :constraints '((:constraint line (= (+ (* 3 x) (* 2 y)) 11)))
                :objective '(:minimize (+ x y))))

(defun negative-bounds-problem ()
  "Minimise 3x + y on c: 2x + 2y >= -5, x an integer in [-3, -1], y an
integer in [-2, 2]: x + y >= -2 over the integers, so x = -3 needs y >= 1:
-8 at (-3 1). The relaxation is -17/2 at (-3 1/2)."
  (make-problem :variables '((x :kind :integer :lower -3 :upper -1)
                             (y :kind :integer :lower -2 :upper 2))
                :constraints '((:constraint c (>= (+ (* 2 x) (* 2 y)) -5)))
                :objective '(:minimize (+ (* 3 x) y))))

(deftest a-knapsack-whose-relaxation-is-fractional
  (with-integer-backend
    (expect-integer-optimum (knapsack-problem) 9 '((a . 1) (b . 1) (c . 0)))))

(deftest an-integral-relaxation-is-the-answer-with-its-duals
  (with-integer-backend
    (let ((solution (expect-integer-optimum (integral-relaxation-problem) 11
                                            '((x . 3) (y . 1)))))
      (when (capable-p :duals)
        (ok (equal (solution-duals solution) '((c . 2) (d . 1)))))
      (when (capable-p :certificate)
        (ok (equal (solution-certificate solution)
                   '(:optimal :values ((x . 3) (y . 1)) :duals ((c . 2) (d . 1)))))))))

(deftest a-feasible-relaxation-without-an-integer-point
  (with-integer-backend
    (let* ((problem (odd-problem))
           (solution (answer problem)))
      (ok (eq (solution-status solution) :infeasible))
      (expect-integer-sound problem solution)
      ;; there is no Farkas certificate: the relaxation is feasible
      (ok (null (solution-certificate solution))))
    ;; an objective that is unbounded on the relaxation changes nothing
    (let* ((problem (odd-problem :objective '(:maximize y)))
           (solution (answer problem)))
      (ok (eq (solution-status solution) :infeasible))
      (expect-integer-sound problem solution))))

(deftest an-infeasible-relaxation-keeps-its-farkas-certificate
  (with-integer-backend
    (let* ((problem (integer-conflict-problem))
           (solution (answer problem)))
      (ok (eq (solution-status solution) :infeasible))
      (expect-integer-sound problem solution)
      (when (capable-p :certificate)
        (ok (eq t (check-certificate problem (solution-certificate solution))))))))

(deftest an-unbounded-integer-problem
  (with-integer-backend
    (let* ((problem (integer-open-problem))
           (solution (answer problem)))
      (ok (eq (solution-status solution) :unbounded))
      (expect-integer-sound problem solution)
      (when (capable-p :certificate)
        (let ((certificate (solution-certificate solution)))
          (ok (eq (first certificate) :unbounded))
          ;; the point of the certificate is an integer point
          (ok (integral-p problem (getf (rest certificate) :values))))))))

(deftest booleans
  (with-integer-backend
    ;; three optimal points: only the objective is determined
    (expect-integer-optimum (cover-problem) 2)
    ;; a Boolean is 0 or 1 whatever is asked of it
    (expect-integer-optimum (make-problem :variables '((b :kind :boolean))
                                          :objective '(:maximize (* 7 b)))
                            7 '((b . 1)))
    (expect-integer-optimum (make-problem :variables '((b :kind :boolean))
                                          :objective '(:minimize (* 7 b)))
                            0 '((b . 0)))
    ;; its own bounds are met with [0, 1]
    (expect-integer-optimum (make-problem :variables '((b :kind :boolean :lower 1)
                                                       (c :kind :boolean :lower -4 :upper 9))
                                          :objective '(:minimize (+ b c)))
                            1 '((b . 1) (c . 0)))
    (let ((solution (answer (make-problem :variables '((b :kind :boolean :lower 2))))))
      (ok (eq (solution-status solution) :infeasible)))
    ;; half a Boolean is not an answer
    (expect-integer-optimum (make-problem :variables '((b :kind :boolean))
                                          :constraints '((:constraint half (<= (* 2 b) 1)))
                                          :objective '(:maximize b))
                            0 '((b . 0)))))

(deftest a-mixed-problem-with-an-exact-third
  (with-integer-backend
    (let ((solution (answer (mixed-third-problem))))
      (ok (eq (solution-status solution) :optimal))
      (expect-integer-sound (solution-problem solution) solution)
      (when (capable-p :exact)
        (ok (eql (solution-objective solution) 4/3))
        (ok (equal (solution-values solution) '((n . 1) (y . 1/3))))))))

(deftest integer-equalities
  (with-integer-backend
    (expect-integer-optimum (integer-equality-problem) 4 '((x . 3) (y . 1)))))

(deftest negative-integer-bounds
  (with-integer-backend
    (expect-integer-optimum (negative-bounds-problem) -8 '((x . -3) (y . 1)))))

(deftest integer-feasibility-without-an-objective
  (with-integer-backend
    (let* ((problem (make-problem :variables '((x :kind :integer :lower 0 :upper 10)
                                               (y :kind :integer :lower 0 :upper 10))
                                  :constraints '((:constraint line (= (+ (* 3 x) (* 2 y)) 11)))))
           (solution (answer problem)))
      (ok (eq (solution-status solution) :optimal))
      (ok (null (solution-objective solution)))
      (ok (null (solution-bound solution)))
      (expect-integer-sound problem solution))))

;;; Certificates: accepted as given, refused when tampered with

(deftest tampered-feasibility-certificate-is-refused
  (with-integer-backend
    (let* ((problem (knapsack-problem))
           (solution (answer problem))
           (values (solution-values solution)))
      (ok (eq t (check-certificate problem (list :feasible :values values))))
      ;; half an item more: still inside the weight, and not an integer point
      (ok (equal (multiple-value-list
                  (check-certificate problem '(:feasible :values ((a . 1) (b . 1/2) (c . 1)))))
                 '(nil :not-integral)))
      ;; every item: integral, and too heavy
      (ok (equal (multiple-value-list
                  (check-certificate problem '(:feasible :values ((a . 1) (b . 1) (c . 1)))))
                 '(nil :infeasible-point)))
      ;; the relaxation's optimum with its duals proves nothing about integers
      (ok (equal (multiple-value-list
                  (check-certificate problem
                                     '(:optimal :values ((a . 1) (b . 2/3) (c . 1))
                                       :duals ((weight . 4/3)
                                               ((:upper a) . 7/3)
                                               ((:upper c) . 5/3)))))
                 '(nil :not-integral))))))

;;; The oracle: generated bounded integer problems

(defun expect-integer-oracle-answer (problem)
  (let ((expected (oracle problem))
        (actual (answer problem)))
    (ok (eq (solution-status actual) (solution-status expected)))
    (ok (eql (solution-objective actual) (solution-objective expected)))
    (expect-integer-sound problem actual)
    (when (eq (solution-status actual) :optimal)
      ;; one integer variable moved by a half: no longer an integer point,
      ;; or no longer a point of the rows
      (let ((name (first (problem-integer-variables problem))))
        (ng (check-certificate
             problem
             (list :feasible
                   :values (loop for (variable . value) in (solution-values actual)
                                 collect (cons variable
                                               (if (eq variable name)
                                                   (+ value 1/2)
                                                   value))))))))))

(deftest-parametrize generated-integer-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 40 collect (list seed)))
  (with-integer-backend
    (expect-integer-oracle-answer (random-integer-problem seed))))

(deftest-parametrize generated-pure-integer-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 100 below 130 collect (list seed)))
  (with-integer-backend
    (expect-integer-oracle-answer (random-integer-problem seed :variables 4 :reals 0))))

(deftest-parametrize generated-zero-one-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (with-integer-backend
    (expect-integer-oracle-answer (random-zero-one-problem seed))))

;;; Strengths and :lex, through the stages where the backend lacks them

(deftest strengths-with-an-integer-variable
  (with-integer-backend
    ;; want: 2n = 5 cannot hold for an integer: n = 2 and n = 3 both miss it
    ;; by 1, and the weak row picks 3.
    (let* ((problem (make-problem
                     :variables '((n :kind :integer :lower 0 :upper 5))
                     :constraints '((:constraint cap (<= n 4))
                                    (:constraint want (= (* 2 n) 5) :strength :strong)
                                    (:constraint more (>= n 3) :strength :weak))))
           (solution (answer problem)))
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) '((n . 3))))
      (ok (equal (solution-violations solution) '((want . 1))))
      (ok (eq (solution-problem solution) problem)))
    ;; a soft row an integer can meet
    (let ((solution (answer (make-problem
                             :variables '((n :kind :integer :lower 0 :upper 5) (b :kind :boolean))
                             :constraints '((:constraint sum (<= (+ n b) 4))
                                            (:constraint high (= n 4) :strength :medium)
                                            (:constraint on (= b 1) :strength :weak))))))
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) '((n . 4) (b . 0))))
      (ok (equal (solution-violations solution) '((on . 1)))))))

(deftest lex-objectives-with-integer-variables
  (with-integer-backend
    ;; two items fit, three ways; the lightest pair is {a c}, of weight 3
    (let ((solution (answer (make-problem
                             :variables '((a :kind :boolean) (b :kind :boolean)
                                          (c :kind :boolean))
                             :constraints '((:constraint weight
                                             (<= (+ (* 2 a) (* 3 b) c) 5)))
                             :objective '(:lex (:maximize (+ a b c))
                                          (:minimize (+ (* 2 a) (* 3 b) c)))))))
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) '((a . 1) (b . 0) (c . 1))))
      (ok (equal (solution-objective solution) '(2 3)))
      ;; no single bound for a :lex objective
      (ok (null (solution-bound solution))))))

;;; A session with integer variables

(deftest a-session-with-integer-variables
  (with-integer-backend
    (flet ((update-of (session)
             (multiple-value-list (update session))))
      (let ((session (make-session
                      (make-problem :variables '((n :kind :integer :lower 0 :upper 5))
                                    :constraints '((:constraint cap (<= (* 2 n) 7)))
                                    :objective '(:maximize n))
                      :backend *backend*)))
        (ok (equal (update-of session) '(((n nil 3)) :optimal)))
        (ok (equal (session-values session) '((n . 3))))
        (ok (eq (add-constraint session '(:constraint tight (<= (* 2 n) 3))) 'tight))
        (ok (equal (update-of session) '(((n 3 1)) :optimal)))
        ;; a Boolean added, and needed
        (ok (eq (add-variable session '(b :kind :boolean)) 'b))
        (ok (eq (add-constraint session '(:constraint both (>= (+ n b) 2))) 'both))
        (ok (equal (update-of session) '(((b nil 1)) :optimal)))
        (ok (equal (session-values session) '((n . 1) (b . 1))))
        (ok (equal (problem-variables (session-problem session))
                   '((n :kind :integer :lower 0 :upper 5) (b :kind :boolean))))
        ;; nothing changed: an empty delta
        (ok (equal (update-of session) '(nil :optimal)))
        ;; no integer point left: the values stay
        (ok (eq (add-constraint session '(:constraint odd (= (* 2 n) 1))) 'odd))
        (ok (equal (update-of session) '(nil :infeasible)))
        (ok (equal (session-values session) '((n . 1) (b . 1))))
        (ok (eq t (remove-constraint session 'odd)))
        (ok (equal (update-of session) '(nil :optimal)))))))

;;; Budget: the best answer so far, with an honest status

(defun budget-knapsack-problem ()
  "Maximise 10a + 13b + 7c + 8d + 4e over Booleans on weight:
4a + 6b + 3c + 5d + 2e <= 10. By enumeration: 23 at (1 1 0 0 0), the only
set worth it."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean)
                             (d :kind :boolean) (e :kind :boolean))
                :constraints '((:constraint weight
                                (<= (+ (* 4 a) (* 6 b) (* 3 c) (* 5 d) (* 2 e)) 10)))
                :objective '(:maximize (+ (* 10 a) (* 13 b) (* 7 c) (* 8 d) (* 4 e)))))

(deftest an-integer-answer-the-budget-cut-short
  (with-integer-backend
    (let ((problem (budget-knapsack-problem)))
      ;; every solve takes a step, and no step gives no answer
      (let ((solution (answer problem :budget 0)))
        (ok (eq (solution-status solution) :budget))
        (ok (null (solution-values solution))))
      (dolist (budget '(1 2 3 5 8 13 21 34 55 89 144 233 377 610 987 1597 2584 4181 6765 10946 17711))
        (let* ((solution (answer problem :budget budget))
               (status (solution-status solution))
               (bound (solution-bound solution)))
          (ok (member status '(:optimal :feasible :budget)))
          (ok (eq (solution-problem solution) problem))
          (ecase status
            (:optimal
             (ok (eql (solution-objective solution) 23))
             (ok (eql bound 23)))
            (:feasible
             (expect-integer-sound problem solution)
             ;; not better than the optimum, and the bound not worse
             (ok (<= (solution-objective solution) 23))
             (when bound
               (ok (>= bound 23))
               (ok (eql (solution-gap solution)
                        (- bound (solution-objective solution))))))
            (:budget
             (ok (null (solution-values solution)))
             (ok (null (solution-objective solution)))
             (ok (null (solution-certificate solution)))
             (ok (null (solution-gap solution)))
             (when bound
               (ok (>= bound 23))))))))))

(deftest store-value-goes-on-to-the-integer-optimum
  (with-integer-backend
    (multiple-value-bind (solution reported) (budget-run (budget-knapsack-problem) 0 1000000)
      (ok (eq (solution-status solution) :optimal))
      (ok (eql (solution-objective solution) 23))
      (ok (equal (solution-values solution) '((a . 1) (b . 1) (c . 0) (d . 0) (e . 0))))
      (ok (equal reported '(0))))
    ;; in small steps: the same answer
    (multiple-value-bind (solution reported) (budget-run (budget-knapsack-problem) 1 7)
      (ok (eq (solution-status solution) :optimal))
      (ok (eql (solution-objective solution) 23))
      (ok (every (lambda (budget) (eql budget 1)) reported)))))

;;; For every backend: what it does not declare is refused

(deftest a-backend-without-integer-is-refused
  (cond ((capable-p :integer)
         (skip "the backend declares :integer"))
        (t
         (dolist (problem (list (knapsack-problem) (integral-relaxation-problem)
                                (mixed-third-problem)))
           (multiple-value-bind (condition use-backend-p) (refusal (lambda () (answer problem)))
             (ok (typep condition 'optimize-unsupported))
             (ok (eq (optimize-unsupported-backend condition) *backend*))
             (ok (member :integer (optimize-unsupported-missing condition)))
             (ok use-backend-p))
           (ok (typep (refusal (lambda () (make-session problem :backend *backend*)))
                      'optimize-unsupported))))))
