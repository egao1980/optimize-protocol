(in-package #:optimize-protocol/sat/tests)

;;; optimize-protocol/sat 0.5.0: a 0-1 problem answered by sat-protocol's
;;; MINIMIZE, and a pseudo-Boolean MINIMIZE as a 0-1 problem. The oracle is
;;; the reference backend, and brute force over the assignments.

(defun item-problem (&key (objective '(:maximize (+ (* 5 a) (* 4 b) (* 3 c)))))
  "Maximise 5a + 4b + 3c over Booleans on weight: 2a + 3b + c <= 5: 9 at
(1 1 0)."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
                :constraints '((:constraint weight (<= (+ (* 2 a) (* 3 b) c) 5)))
                :objective objective))

;;; The backend

(deftest the-bridge-is-a-backend
  (let ((backend (bridge)))
    (ok (equal (backend-capabilities backend) '(:linear :integer :exact :lex :core)))
    ;; a SAT backend of its own, and sat-protocol's default strategy
    (ok (typep (sat-bridge-backend-sat-backend backend) 'cdcl:cdcl-backend))
    (ok (null (sat-bridge-backend-strategy backend))))
  (ok (not (eq (sat-bridge-backend-sat-backend (bridge))
               (sat-bridge-backend-sat-backend (bridge)))))
  (let* ((cdcl (make-instance 'cdcl:cdcl-backend))
         (backend (make-instance 'sat-bridge-backend :sat-backend cdcl :strategy :core-guided)))
    (ok (eq (sat-bridge-backend-sat-backend backend) cdcl))
    (ok (eq (sat-bridge-backend-strategy backend) :core-guided)))
  ;; loading the bridge chose no backend for anyone
  (ok (not (typep *optimize-backend* 'sat-bridge-backend))))

(deftest a-knapsack-through-sat
  (let* ((problem (item-problem))
         (solution (solve problem :backend (bridge))))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((a . 1) (b . 1) (c . 0))))
    (ok (eql (solution-objective solution) 9))
    (ok (solution-exact-p solution))
    ;; proven by search: the point is what can be checked; no duals
    (ok (null (solution-duals solution)))
    (ok (equal (solution-certificate solution)
               '(:feasible :values ((a . 1) (b . 1) (c . 0)))))
    (ok (eq t (check-certificate problem (solution-certificate solution))))
    (ok (eql (solution-bound solution) 9))
    (ok (eql (solution-gap solution) 0))))

(deftest-parametrize fixed-zero-one-problems
    ((keys status objective values)
     :rows '(;; a set cover: three optimal points, the objective is 2
             ((:variables ((s1 :kind :boolean) (s2 :kind :boolean) (s3 :kind :boolean))
               :constraints ((>= (+ s1 s2) 1) (>= (+ s2 s3) 1) (>= (+ s1 s3) 1))
               :objective (:minimize (+ s1 s2 s3)))
              :optimal 2 nil)
             ;; rational coefficients and a constant: exact. 1/2 + 1/3 - 1/6
             ((:variables ((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
               :constraints ((<= (+ (* 1/2 a) (* 1/3 b) (* 1/6 c)) 5/6))
               :objective (:maximize (- (+ (* 1/2 a) (* 1/3 b) (* 1/4 c)) 1/6)))
              :optimal 2/3 ((a . 1) (b . 1) (c . 0)))
             ;; negative coefficients, an equality
             ((:variables ((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
               :constraints ((= (- a b) 0) (>= (- c a) 0))
               :objective (:maximize (- (+ (* 3 a) b) (* 5 c))))
              :optimal 0 ((a . 0) (b . 0) (c . 0)))
             ;; no objective: a point of the rows
             ((:variables ((a :kind :boolean) (b :kind :boolean))
               :constraints ((= (+ a b) 2)))
              :optimal nil ((a . 1) (b . 1)))
             ;; bounds fix a Boolean; an :integer inside [0, 1] is one
             ((:variables ((a :kind :boolean :lower 1) (b :kind :boolean :upper 0)
                           (n :kind :integer :lower 0 :upper 1)
                           (m :kind :integer :lower 1/2 :upper 1))
               :objective (:minimize (- (+ a b m) n)))
              :optimal 1 ((a . 1) (b . 0) (n . 1) (m . 1)))
             ;; no rows, no variables
             ;; no point
             ((:variables ((a :kind :boolean) (b :kind :boolean))
               :constraints ((>= (+ a b) 3)))
              :infeasible nil nil)
             ((:variables ((a :kind :boolean) (b :kind :boolean))
               :constraints ((= (* 2 a) 1))
               :objective (:maximize b))
              :infeasible nil nil)
             ;; a Boolean with an empty range
             ((:variables ((a :kind :boolean :lower 2)))
              :infeasible nil nil)
             ;; a trivially false row, and nothing else
             ((:variables ((a :kind :boolean))
               :constraints ((<= 1 0)))
              :infeasible nil nil)))
  (let* ((problem (apply #'make-problem keys))
         (solution (solve problem :backend (bridge))))
    (ok (eq (solution-status solution) status))
    (ok (eql (solution-objective solution) objective))
    (ok (solution-exact-p solution))
    (ok (null (solution-duals solution)))
    (cond ((eq status :optimal)
           (when values
             (ok (equal (solution-values solution) values)))
           (ok (equal (solution-certificate solution)
                      (list :feasible :values (solution-values solution))))
           (ok (eq t (check-certificate problem (solution-certificate solution))))
           (ok (eql (solution-bound solution) objective)))
          (t
           ;; a refutation by search is not a Farkas certificate
           (ok (null (solution-values solution)))
           (ok (null (solution-certificate solution)))))))

(defun expect-reference-answer (problem)
  (let ((expected (solve problem :backend (reference)))
        (actual (solve problem :backend (bridge))))
    (ok (eq (solution-status actual) (solution-status expected)))
    (ok (equal (solution-objective actual) (solution-objective expected)))
    (ok (eq (solution-problem actual) problem))
    (when (eq (solution-status actual) :optimal)
      (ok (equal (mapcar #'car (solution-values actual)) (names-of problem)))
      (ok (every (lambda (entry) (member (cdr entry) '(0 1))) (solution-values actual)))
      (ok (eq t (check-certificate problem
                                   (list :feasible :values (solution-values actual))))))))

(deftest-parametrize generated-zero-one-problems-equal-the-reference
    ((seed) :rows (loop for seed from 0 below 60 collect (list seed)))
  (expect-reference-answer (random-zero-one-problem seed)))

(deftest-parametrize larger-zero-one-problems-equal-the-reference
    ((seed) :rows (loop for seed from 200 below 210 collect (list seed)))
  ;; five variables: the reference backend's relaxation is a vertex
  ;; enumeration, and a sixth variable costs it half a minute
  (expect-reference-answer (random-zero-one-problem seed :variables 5 :constraints 4)))

(deftest-parametrize generated-lex-problems-equal-the-reference
    ((seed) :rows (loop for seed from 300 below 330 collect (list seed)))
  ;; the bridge declares :lex: the problem goes to sat-protocol as it is
  (expect-reference-answer (random-zero-one-problem seed :lex t)))

(deftest a-lex-objective-through-sat
  ;; two items fit, three ways; the lightest pair is {a c}
  (let* ((problem (item-problem :objective '(:lex (:maximize (+ a b c))
                                             (:minimize (+ (* 2 a) (* 3 b) c)))))
         (solution (solve problem :backend (bridge))))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((a . 1) (b . 0) (c . 1))))
    (ok (equal (solution-objective solution) '(2 3)))
    (ok (null (solution-bound solution)))))

(deftest a-problem-without-variables-through-sat
  (let ((solution (solve (make-problem) :backend (bridge))))
    (ok (eq (solution-status solution) :optimal))
    (ok (null (solution-values solution)))
    (ok (null (solution-objective solution)))))

;;; What it does not take

(defun refusal (thunk)
  "The OPTIMIZE-NOT-ZERO-ONE that THUNK signals, and whether USE-BACKEND
was offered; NIL when it signals none."
  (handler-case
      (handler-bind ((optimize-not-zero-one
                       (lambda (condition)
                         (return-from refusal
                           (values condition
                                   (and (find-restart 'use-backend condition) t))))))
        (funcall thunk)
        nil)
    (error () nil)))

(deftest-parametrize a-problem-that-is-not-zero-one-is-refused
    ((variables name)
     :rows '(;; a real variable
             (((a :kind :boolean) x) x)
             (((y :lower 0 :upper 1) (a :kind :boolean)) y)
             ;; an integer with a wider range, or none
             (((a :kind :boolean) (n :kind :integer :lower 0 :upper 3)) n)
             (((n :kind :integer :lower -1 :upper 1)) n)
             (((n :kind :integer :lower 0)) n)
             (((n :kind :integer)) n)
             ;; the first one, in declaration order
             (((a :kind :boolean) (n :kind :integer) x) n)))
  (let ((problem (make-problem :variables variables)))
    (multiple-value-bind (condition use-backend-p)
        (refusal (lambda () (solve problem :backend (bridge))))
      (ok (typep condition 'optimize-not-zero-one))
      ;; one of the protocol's refusals
      (ok (typep condition 'optimize-unsupported))
      (ok (eq (optimize-not-zero-one-variable condition) name))
      (ok (stringp (optimize-not-zero-one-reason condition)))
      (ok (stringp (princ-to-string condition)))
      (ok use-backend-p))
    ;; the mapping refuses it too
    (ok (signals (setf *sink* (problem-pseudo-boolean problem)) 'optimize-not-zero-one))))

(deftest use-backend-answers-what-the-bridge-refuses
  (let* ((problem (make-problem :variables '((a :kind :boolean) (n :kind :integer :lower 0 :upper 3))
                                :constraints '((:constraint c (<= (+ a n) 3)))
                                :objective '(:maximize (+ (* 2 a) n))))
         (solution (handler-bind ((optimize-not-zero-one
                                    (lambda (condition)
                                      (use-backend (reference) condition))))
                     (solve problem :backend (bridge)))))
    (ok (eq (solution-status solution) :optimal))
    (ok (eql (solution-objective solution) 4))
    (ok (equal (solution-values solution) '((a . 1) (n . 2))))))

(deftest soft-rows-are-not-zero-one
  ;; the bridge declares no :strengths: the stages add an error variable
  ;; per soft row, and that is not a 0-1 variable
  (let ((problem (make-problem :variables '((a :kind :boolean) (b :kind :boolean))
                               :constraints '((:constraint one (<= (+ a b) 1))
                                              (:constraint both (= (+ a b) 2) :strength :weak)))))
    (ok (signals (setf *sink* (solve problem :backend (bridge))) 'optimize-not-zero-one))
    ;; a quadratic objective is refused as for any backend without :quadratic
    (let ((curved (make-problem :variables '((a :kind :boolean) (b :kind :boolean))
                                :objective '(:minimize (* a b)))))
      (ok (signals (setf *sink* (solve curved :backend (bridge))) 'optimize-unsupported)))))

;;; The mapping, as data: PROBLEM-PSEUDO-BOOLEAN

(defun expect-faithful-mapping (problem)
  "The SAT side of PROBLEM says what PROBLEM says, on every assignment."
  (let* ((pb (problem-pseudo-boolean problem))
         (formula (pseudo-boolean-formula pb))
         (objective (pseudo-boolean-objective pb))
         (named (pseudo-boolean-named pb))
         (rows (problem-rows problem)))
    (ok (typep pb 'pseudo-boolean))
    (ok (sat:formula-p formula))
    ;; one SAT variable per problem variable, of its name; none other
    (ok (subsetp (sat:formula-variables formula) (names-of problem)))
    ;; the rows by name, in row order, for cores
    (ok (equal (mapcar #'car named) (mapcar #'first rows)))
    (ok (every #'sat:formula-p (mapcar #'cdr named)))
    (dolist (assignment (assignments (names-of problem)))
      (let ((values (values-of-assignment problem assignment)))
        ;; a model is a point of the rows, and the other way round
        (ok (eq (and (sat:formula-eval formula assignment) t)
                (eq t (values (problem-satisfied-p problem values)))))
        (ok (equal (pseudo-boolean-values pb assignment) values))
        ;; row by row
        (ok (loop for row in rows
                  for (nil . guarded) in named
                  always (eq (and (sat:formula-eval guarded assignment) t)
                             (row-holds-p row values))))
        ;; the cost maps back to the objective, exactly
        (cond ((null objective)
               ;; nothing to minimise: no objective, or a constant one
               (ok (equal (pseudo-boolean-cost pb 0) (objective-at problem values))))
              ((eq (first objective) :lex)
               (ok (equal (pseudo-boolean-cost
                           pb (loop for part in (rest objective)
                                    collect (sat-cost part assignment)))
                          (objective-at problem values))))
              (t
               (ok (eql (pseudo-boolean-cost pb (sat-cost objective assignment))
                        (objective-at problem values)))))))
    ;; what MINIMIZE takes: positive integer weights on literals
    (flet ((objective-p (part)
             (every (lambda (term)
                      (and (typep (car term) '(integer 1))
                           (sat:literal-p (cdr term))))
                    part)))
      (cond ((null objective))
            ((eq (first objective) :lex)
             (ok (every #'objective-p (rest objective))))
            (t
             (ok (objective-p objective)))))))

(deftest the-mapping-of-a-knapsack
  (let* ((problem (item-problem))
         (pb (problem-pseudo-boolean problem)))
    (expect-faithful-mapping problem)
    ;; :maximize is the negation: every item left out costs its worth
    (ok (eql (pseudo-boolean-cost pb 0) 12))
    (ok (eql (pseudo-boolean-cost pb 3) 9))
    (ok (equal (pseudo-boolean-values pb '((c . t) (a) (b . t))) '((a . 0) (b . 1) (c . 1))))
    ;; sat-protocol's answer, mapped back, is the bridge's
    (multiple-value-bind (model cost optimal-p)
        (sat:minimize (pseudo-boolean-formula pb) (pseudo-boolean-objective pb)
                      :backend (make-instance 'cdcl:cdcl-backend))
      (ok optimal-p)
      (ok (equal (pseudo-boolean-values pb model) '((a . 1) (b . 1) (c . 0))))
      (ok (eql (pseudo-boolean-cost pb cost) 9)))))

(deftest-parametrize the-mapping-is-faithful
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (expect-faithful-mapping (random-zero-one-problem seed))
  (expect-faithful-mapping (random-zero-one-problem (+ seed 300) :lex t)))

;;; And back: PSEUDO-BOOLEAN-PROBLEM

(defun literal (name &optional (positive t))
  (if positive (sat:sat-var name) (sat:sat-not (sat:sat-var name))))

(defun expect-faithful-problem (formula objective)
  "The 0-1 problem of FORMULA and OBJECTIVE says what they say: on every
assignment, and in what the reference backend and sat-protocol answer."
  (let* ((problem (pseudo-boolean-problem formula objective))
         (names (names-of problem)))
    (ok (equal (problem-form (read-problem (problem-form problem))) (problem-form problem)))
    ;; a Boolean per SAT variable, of the formula or of the objective
    (ok (null (set-exclusive-or
               names
               (union (sat:formula-variables formula)
                      (loop for (nil . literal) in objective
                            append (sat:formula-variables literal))))))
    (ok (every (lambda (variable) (eq (variable-kind variable) :boolean))
               (problem-variables problem)))
    (ok (equal (problem-requirements problem) '(:linear :integer)))
    (dolist (assignment (assignments names))
      (let ((values (values-of-assignment problem assignment)))
        (ok (eq (and (sat:formula-eval formula assignment) t)
                (eq t (values (problem-satisfied-p problem values)))))
        (if objective
            (ok (eql (objective-at problem values) (sat-cost objective assignment)))
            (ok (null (objective-at problem values))))))
    ;; branch and bound's answer is MINIMIZE's
    (multiple-value-bind (model cost)
        (if objective
            (sat:minimize formula objective :backend (make-instance 'cdcl:cdcl-backend))
            (sat:solve formula :backend (make-instance 'cdcl:cdcl-backend)))
      (let ((solution (solve problem :backend (reference))))
        (cond ((if objective model (or model cost))
               (ok (eq (solution-status solution) :optimal))
               (when objective
                 (ok (eql (solution-objective solution) cost))))
              (t
               (ok (eq (solution-status solution) :infeasible))))))
    problem))

(deftest a-pseudo-boolean-minimize-as-a-problem
  (let ((x (literal 'x)) (y (literal 'y)) (z (literal 'z)) (w (literal 'w)))
    ;; clauses
    (expect-faithful-problem (sat:sat-and (sat:sat-or x y) (sat:sat-or (sat:sat-not x) z))
                             (list (cons 2 x) (cons 3 y) (cons 1 z)))
    ;; cardinality and pseudo-Boolean nodes, weights on negated literals
    (expect-faithful-problem (sat:sat-and (sat:sat-at-most-k (list x y z w) 2)
                                          (sat:sat-at-least-k (list x y z) 1)
                                          (sat:sat-pb-at-most (list (cons 3 x) (cons 2 (sat:sat-not y))
                                                                    (cons 2 z) (cons 1 w))
                                                              4))
                             (list (cons 4 (sat:sat-not x)) (cons 1 y) (cons 2 (sat:sat-not w))))
    (expect-faithful-problem (sat:sat-exactly-one (list x y z))
                             (list (cons 5 x) (cons 3 y) (cons 4 z)))
    ;; one literal, one clause, a constant
    (expect-faithful-problem x (list (cons 1 x)))
    (expect-faithful-problem (sat:sat-or x (sat:sat-not y)) (list (cons 1 x) (cons 1 (sat:sat-not y))))
    (expect-faithful-problem (sat:sat-true) (list (cons 2 x) (cons 1 (sat:sat-not x))))
    ;; unsatisfiable
    (expect-faithful-problem (sat:sat-and x (sat:sat-not x)) (list (cons 1 x)))
    (expect-faithful-problem (sat:sat-and (sat:sat-false) y) (list (cons 1 y)))
    ;; no objective: a plain SOLVE
    (let ((problem (expect-faithful-problem (sat:sat-and (sat:sat-or x y) (sat:sat-not x)) nil)))
      (ok (null (problem-objective problem))))
    ;; a variable of the objective alone is a variable of the problem
    (let ((problem (expect-faithful-problem (sat:sat-or x y) (list (cons 1 x) (cons 7 w)))))
      (ok (member 'w (names-of problem))))))

(deftest-parametrize a-formula-outside-the-subset-is-a-syntax-error
    ((sexp)
     :rows '(((:not (:and x y)))
             ((:iff x y))
             ((:implies x (:and y z)))
             ((:or x (:and y z)))
             ((:and x (:not (:or y z))))))
  ;; constants, literals, clauses, at-most nodes and conjunctions of those
  (ok (signals (setf *sink* (pseudo-boolean-problem (sat:sexp->formula sexp) nil))
               'optimize-syntax-error)))

(deftest a-malformed-objective-is-a-syntax-error
  (let ((x (literal 'x)) (y (literal 'y)))
    (dolist (objective (list (list (cons 0 x))
                             (list (cons -1 x))
                             (list (cons 1/2 x))
                             (list (cons 1 (sat:sat-or x y)))
                             (list x)
                             :cost))
      (ok (signals (setf *sink* (pseudo-boolean-problem (sat:sat-or x y) objective))
                   'optimize-syntax-error)))
    ;; a problem variable is named by a symbol
    (ok (signals (setf *sink* (pseudo-boolean-problem (sat:sat-var '(cell 1 2)) nil))
                 'optimize-syntax-error))))

(deftest there-and-back
  ;; a formula as a problem, and that problem as a formula again
  (let* ((x (literal 'x)) (y (literal 'y)) (z (literal 'z))
         (formula (sat:sat-and (sat:sat-or x y)
                               (sat:sat-pb-at-most (list (cons 3 x) (cons 2 y) (cons 2 z)) 4)))
         (objective (list (cons 2 (sat:sat-not x)) (cons 3 y) (cons 1 z)))
         (problem (pseudo-boolean-problem formula objective))
         (pb (problem-pseudo-boolean problem)))
    (expect-faithful-mapping problem)
    (dolist (assignment (assignments '(x y z)))
      (ok (eq (and (sat:formula-eval formula assignment) t)
              (and (sat:formula-eval (pseudo-boolean-formula pb) assignment) t)))
      (ok (eql (pseudo-boolean-cost pb (sat-cost (pseudo-boolean-objective pb) assignment))
               (sat-cost objective assignment))))
    ;; and the bridge answers it as sat-protocol answers the formula
    (let ((solution (solve problem :backend (bridge))))
      (ok (eq (solution-status solution) :optimal))
      (ok (eql (solution-objective solution)
               (nth-value 1 (sat:minimize formula objective
                                          :backend (make-instance 'cdcl:cdcl-backend))))))))

;;; Cores

(defun expect-irreducible-core (problem core)
  "CORE, row ids of PROBLEM in row order, cannot hold together, and every
proper part of it obtained by leaving one row out can (by the reference
backend)."
  (let ((ids (mapcar #'first (problem-rows problem))))
    (ok (consp core))
    (ok (subsetp core ids :test #'equal))
    (ok (equal core (remove-if-not (lambda (id) (member id core :test #'equal)) ids)))
    (ok (eq :infeasible
            (solution-status (solve (restrict-problem problem core) :backend (reference)))))
    (ok (every (lambda (id)
                 (eq :optimal
                     (solution-status
                      (solve (restrict-problem problem (remove id core :test #'equal))
                             :backend (reference)))))
               core))))

(deftest the-core-of-a-zero-one-problem
  ;; r2 puts a and c at 0, r1 needs a: r3 plays no part
  (let ((problem (make-problem :variables '((a :kind :boolean) (b :kind :boolean)
                                            (c :kind :boolean))
                               :constraints '((:constraint r1 (>= (+ a b) 2))
                                              (:constraint r2 (<= (+ a c) 0))
                                              (:constraint r3 (>= (+ b c) 1))))))
    (ok (equal (multiple-value-list (infeasible-core problem :backend (bridge)))
               '((r1 r2) t)))
    (expect-irreducible-core problem (infeasible-core problem :backend (bridge)))
    ;; not minimal: a core all the same
    (multiple-value-bind (core found-p) (infeasible-core problem :backend (bridge) :minimal nil)
      (ok found-p)
      (ok (subsetp '(r1 r2) core))
      (ok (subsetp core '(r1 r2 r3)))))
  ;; a bound of its own is a row of the core; the range of a Boolean is not
  (let ((problem (make-problem :variables '((a :kind :boolean) (d :kind :boolean :lower 1))
                               :constraints '((:constraint r (<= (+ a d) 0))
                                              (:constraint s (<= a 1))))))
    (ok (equal (multiple-value-list (infeasible-core problem :backend (bridge)))
               '((r (:lower d)) t))))
  ;; one row that no assignment meets
  (let ((problem (make-problem :variables '((a :kind :boolean) (b :kind :boolean))
                               :constraints '((:constraint low (>= a 0))
                                              (:constraint three (>= (+ a b) 3))))))
    (ok (equal (multiple-value-list (infeasible-core problem :backend (bridge)))
               '((three) t))))
  ;; nothing to find
  (ok (equal (multiple-value-list (infeasible-core (item-problem) :backend (bridge)))
             '(nil nil))))

(deftest-parametrize generated-cores-are-irreducible
    ((seed) :rows (loop for seed from 400 below 440 collect (list seed)))
  (let* ((problem (random-zero-one-problem seed :constraints 5 :integers nil))
         (expected (solve problem :backend (reference))))
    (multiple-value-bind (core found-p) (infeasible-core problem :backend (bridge))
      (cond ((eq (solution-status expected) :infeasible)
             (ok found-p)
             (expect-irreducible-core problem core))
            (t
             (ok (null found-p))
             (ok (null core)))))))

(deftest a-core-needs-booleans
  ;; The range of an :integer variable is two rows of the problem, and a
  ;; core may need one of them; sat-protocol cannot leave a range out. So
  ;; the bridge finds cores of problems of :boolean variables only.
  (let ((problem (make-problem :variables '((a :kind :boolean)
                                            (n :kind :integer :lower 0 :upper 1))
                               :constraints '((:constraint r (>= (+ a n) 3))))))
    (ok (eq :infeasible (solution-status (solve problem :backend (bridge)))))
    (ok (signals (setf *sink* (infeasible-core problem :backend (bridge)))
                 'optimize-not-zero-one))
    (ok (eq 'n (handler-case (infeasible-core problem :backend (bridge))
                 (optimize-not-zero-one (condition)
                   (optimize-not-zero-one-variable condition)))))))

;;; Budget: SAT decisions

(defun crowded-problem ()
  "Twelve Booleans; maximise a weighted sum on two knapsack rows and a
cardinality row. Too much for a handful of decisions."
  (make-problem
   :variables (loop for name in '(b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11)
                    collect (list name :kind :boolean))
   :constraints '((:constraint k1 (<= (+ (* 5 b0) (* 7 b1) (* 4 b2) (* 3 b3) (* 6 b4) (* 5 b5)
                                         (* 8 b6) (* 2 b7) (* 9 b8) (* 4 b9) (* 6 b10) (* 3 b11))
                                      23))
                  (:constraint k2 (<= (+ (* 3 b0) (* 2 b1) (* 6 b2) (* 5 b3) (* 4 b4) (* 7 b5)
                                         (* 2 b6) (* 6 b7) (* 3 b8) (* 5 b9) (* 2 b10) (* 7 b11))
                                      19))
                  (:constraint few (<= (+ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) 5)))
   :objective '(:maximize (+ (* 10 b0) (* 13 b1) (* 7 b2) (* 8 b3) (* 12 b4) (* 9 b5)
                             (* 15 b6) (* 6 b7) (* 16 b8) (* 9 b9) (* 11 b10) (* 8 b11)))))

(defparameter *budgets* '(0 1 2 3 5 8 13 21 34 55 89 144 233 377 610 987 1597 100000))

(deftest an-answer-under-a-budget-has-an-honest-status
  (let* ((problem (crowded-problem))
         (optimum (best-objective problem))
         (statuses '()))
    ;; the trivial bound: every item, whatever the rows say
    (dolist (budget *budgets*)
      (let* ((solution (solve problem :backend (bridge) :budget budget))
             (status (solution-status solution)))
        (push status statuses)
        (ok (member status '(:optimal :feasible :budget)))
        (ecase status
          (:optimal
           (ok (eql (solution-objective solution) optimum))
           (ok (eql (solution-bound solution) optimum)))
          (:feasible
           ;; values that hold, not proven: not better than the optimum
           (ok (eq t (check-certificate problem (solution-certificate solution))))
           (ok (equal (solution-certificate solution)
                      (list :feasible :values (solution-values solution))))
           (ok (<= (solution-objective solution) optimum))
           (ok (null (solution-duals solution)))
           ;; the bound that needs no search: the objective over the box
           (ok (eql (solution-bound solution) 124))
           (ok (eql (solution-gap solution) (- 124 (solution-objective solution)))))
          (:budget
           (ok (null (solution-values solution)))
           (ok (null (solution-certificate solution)))))))
    (setf statuses (reverse statuses))
    ;; no decision, no answer; enough of them, the optimum
    (ok (eq (first statuses) :budget))
    (ok (eq (first (last statuses)) :optimal))
    ;; and in between sat-protocol's anytime answer is passed on
    (ok (member :feasible statuses))
    ;; a status never gets worse with a larger budget
    (ok (equal statuses
               (sort (copy-list statuses) #'<
                     :key (lambda (status) (position status '(:budget :feasible :optimal))))))))

(deftest the-budget-condition-of-the-bridge
  (let* ((problem (crowded-problem))
         (optimum (best-objective problem)))
    ;; out of budget with no answer at all: the protocol's condition
    (let ((reported '()))
      (let ((solution (handler-bind ((optimize-budget-exceeded
                                       (lambda (condition)
                                         (push (optimize-budget-exceeded-budget condition)
                                               reported))))
                        (solve problem :backend (bridge) :budget 0))))
        (ok (eq (solution-status solution) :budget))
        (ok (equal reported '(0)))))
    ;; STORE-VALUE goes on, to the optimum
    (let ((solution (handler-bind ((optimize-budget-exceeded
                                     (lambda (condition)
                                       (store-value 100000 condition))))
                      (solve problem :backend (bridge) :budget 0))))
      (ok (eq (solution-status solution) :optimal))
      (ok (eql (solution-objective solution) optimum)))
    ;; in small steps too: the condition is signalled again and again
    (let* ((signals 0)
           (solution (handler-bind ((optimize-budget-exceeded
                                      (lambda (condition)
                                        (incf signals)
                                        (store-value 50 condition))))
                       (solve problem :backend (bridge) :budget 1))))
      (ok (eq (solution-status solution) :optimal))
      (ok (eql (solution-objective solution) optimum))
      (ok (>= signals 1)))
    ;; a feasibility problem under a budget: no incumbent, so never :FEASIBLE
    (let* ((rows (make-problem :variables (problem-variables problem)
                               :constraints '((:constraint k (= (+ (* 5 b0) (* 7 b1) (* 4 b2)
                                                                   (* 3 b3) (* 6 b4) (* 5 b5)
                                                                   (* 8 b6) (* 2 b7) (* 9 b8)
                                                                   (* 4 b9) (* 6 b10) (* 3 b11))
                                                                31)))))
           (solution (solve rows :backend (bridge) :budget 0)))
      (ok (member (solution-status solution) '(:budget :optimal)))
      (ok (eq :optimal (solution-status (solve rows :backend (bridge))))))))
