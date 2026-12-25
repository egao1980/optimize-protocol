(in-package #:optimize-protocol/conformance)

;;; The conformance suite: what every optimize-protocol backend must do.
;;; (run-conformance backend) binds *BACKEND* and runs the tests of this
;;; package. A test that needs a capability the backend does not declare is
;;; skipped. The reference backend is the oracle.

(defvar *backend* nil
  "The backend under test. RUN-CONFORMANCE binds it.")

(defvar *heuristic-relative-gap* 1/10
  "How far from the exact optimum the heuristic suite lets an answer to one
of its fixed problems be: the limit on the relative gap, the gap over the
objective. A positive rational. RUN-CONFORMANCE binds it.")

(defvar *heuristic-budget* 2000
  "The steps the heuristic suite gives the backend for one answer: a
positive integer. RUN-CONFORMANCE binds it.")

(defun run-conformance (backend &key (suite (let ((capabilities (backend-capabilities backend)))
                                              (cond ((member :heuristic capabilities) :heuristic)
                                                    ((member :exact capabilities) :both)
                                                    (t :accepted))))
                                  (relative-gap *heuristic-relative-gap*)
                                  (budget *heuristic-budget*))
  "Run the conformance suite on BACKEND. True when every test passed.
SUITE is :EXACT (the exact suite: answers equal to the expected ones,
certificates accepted by CHECK-CERTIFICATE), :ACCEPTED (the accepted suite:
statuses equal to the reference backend's, answers accepted by the
acceptance criteria of the suite), :BOTH, or :HEURISTIC (0.7.0, the
heuristic suite: honest statuses, feasible incumbents, seeds, the laws of a
run, and answers to its fixed problems within RELATIVE-GAP of the exact
optimum after BUDGET steps). The default is :HEURISTIC for a backend that
declares :HEURISTIC, else :BOTH for one that declares :EXACT and :ACCEPTED
for one that does not. RELATIVE-GAP, a positive rational, and BUDGET, a
positive integer, are those of the heuristic suite:
*HEURISTIC-RELATIVE-GAP* and *HEURISTIC-BUDGET*. The problems of the
heuristic suite are linear and integer: a backend that does not declare
:LINEAR and :INTEGER is refused before any test, with OPTIMIZE-UNSUPPORTED
naming what it lacks and the restart USE-BACKEND, which runs the suite on
the backend it is given."
  (check-type suite (member :exact :accepted :both :heuristic))
  (check-type relative-gap (rational (0)))
  (check-type budget (integer 1))
  (when (eq suite :heuristic)
    (loop for missing = (set-difference '(:linear :integer) (backend-capabilities backend))
          while missing
          do (restart-case (error 'optimize-unsupported
                                  :backend backend
                                  ;; in the order above
                                  :missing (remove-if-not (lambda (capability)
                                                            (member capability missing))
                                                          '(:linear :integer)))
               (use-backend (new-backend)
                 :report "Run the suite on another backend."
                 (setf backend new-backend)))))
  (let ((*backend* backend)
        (*heuristic-relative-gap* relative-gap)
        (*heuristic-budget* budget))
    (if (eq suite :heuristic)
        (and (rove:run-suite '#:optimize-protocol/conformance/heuristic) t)
        (and (or (eq suite :accepted)
                 (rove:run-suite '#:optimize-protocol/conformance))
             (or (eq suite :exact)
                 (rove:run-suite '#:optimize-protocol/conformance/accepted))
             t))))

;;; Helpers

(defun capable-p (capability)
  (and (member capability (backend-capabilities *backend*)) t))

(defun answer (problem &rest keys)
  "PROBLEM solved by the backend under test."
  (apply #'solve problem :backend *backend* keys))

(defun oracle (problem)
  "PROBLEM solved by the reference backend."
  (solve problem :backend (make-instance 'reference-backend)))

(defun row-holds-p (row values)
  (destructuring-bind (id relation terms right-hand-side) row
    (declare (ignore id))
    (funcall relation
             (loop for (name . coefficient) in terms
                   sum (* coefficient (cdr (assoc name values))))
             right-hand-side)))

(defun feasible-point-p (problem values)
  "True when VALUES, an alist over every variable, satisfies every row."
  (every (lambda (row) (row-holds-p row values)) (problem-rows problem)))

(defun quadratic-at (quadratic values)
  "The quadratic part QUADRATIC, (((x . y) . coefficient) ...), at VALUES."
  (loop for ((first . second) . coefficient) in quadratic
        sum (* coefficient (cdr (assoc first values)) (cdr (assoc second values)))))

(defun objective-at (problem values)
  "The objective of PROBLEM at VALUES, its constant and its quadratic part
included; NIL without an objective."
  (multiple-value-bind (sense terms constant quadratic) (problem-objective-terms problem)
    (when sense
      (+ constant
         (loop for (name . coefficient) in terms
               sum (* coefficient (cdr (assoc name values))))
         (quadratic-at quadratic values)))))

(defun subsequence-p (items sequence)
  "True when ITEMS are distinct elements of SEQUENCE (EQUAL) in its order."
  (cond ((null items) t)
        (t (let ((tail (member (first items) sequence :test #'equal)))
             (and tail (subsequence-p (rest items) (rest tail)))))))

(defun expect-sound (problem solution)
  "The assertions that hold for the answer to any problem: the shape of the
solution for its status, a feasible point and its objective for :OPTIMAL,
and what the declared capabilities promise."
  (let ((status (solution-status solution))
        (names (mapcar #'variable-name (problem-variables problem))))
    (ok (eq (solution-problem solution) problem))
    (ok (member status '(:optimal :infeasible :unbounded)))
    (cond ((eq status :optimal)
           (let ((values (solution-values solution)))
             (ok (equal (mapcar #'car values) names))
             (ok (feasible-point-p problem values))
             (ok (eql (solution-objective solution) (objective-at problem values)))
             (ok (every (lambda (name)
                          (equal (multiple-value-list (solution-value solution name))
                                 (list (cdr (assoc name values)) t)))
                        names))
             (when (capable-p :exact)
               (ok (every #'rationalp (mapcar #'cdr values))))
             (when (capable-p :duals)
               ;; The duals, with the values, are an optimality certificate.
               (ok (eq t (check-certificate
                          problem
                          (list :optimal :values values
                                         :duals (solution-duals solution))))))))
          (t
           (ok (null (solution-values solution)))
           (ok (null (solution-objective solution)))
           (ok (null (solution-duals solution)))))
    (when (capable-p :exact)
      (ok (solution-exact-p solution)))
    (when (capable-p :certificate)
      (let ((certificate (solution-certificate solution)))
        (ok (and (consp certificate) (eq (first certificate) status)))
        (ok (eq t (check-certificate problem certificate)))))))

(defun expect-optimum (problem objective values)
  "The backend finds PROBLEM :OPTIMAL with OBJECTIVE at VALUES, its only
optimal point."
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eql (solution-objective solution) objective))
    (ok (equal (solution-values solution) values))
    (expect-sound problem solution)
    solution))

(defun expect-status (problem status)
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) status))
    (expect-sound problem solution)
    solution))

(defun expect-duals (problem duals)
  "The backend's duals for PROBLEM, which has one optimal point and one dual
solution, are DUALS."
  (let ((solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-duals solution) duals))))

(defun changed-certificate (certificate key function)
  "A copy of CERTIFICATE with the numbers under KEY replaced by FUNCTION of
each."
  (let ((copy (copy-list certificate)))
    (setf (getf (rest copy) key)
          (loop for (name . number) in (getf (rest certificate) key)
                collect (cons name (funcall function number))))
    copy))

;;; Fixed problems. Each has its answer worked out by hand in the comment.

(defun production-problem (&key (second-limit 9) (objective '(:maximize (+ (* 3 x) (* 2 y)))))
  "Maximise 3x + 2y on x + y <= 4, x + 3y <= 9, x <= 3, x, y >= 0. The
vertices are (0 0) (3 0) (3 1) (3/2 5/2) (0 3) with objectives 0 9 11 19/2
6: the optimum is 11 at (3 1), where only c1 and c3 are tight. The duals
solve y1 (1 1) + y3 (1 0) = (3 2): y1 = 2, y3 = 1, and 2 * 4 + 1 * 3 = 11.
With SECOND-LIMIT 6, c2 is tight at (3 1) as well: a degenerate vertex."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints `((:constraint c1 (<= (+ x y) 4))
                               (:constraint c2 (<= (+ x (* 3 y)) ,second-limit))
                               (:constraint c3 (<= x 3)))
                :objective objective))

(defun diet-problem ()
  "Minimise 2x + 3y on x + y >= 4, x + 2y >= 6, x, y >= 0. The vertices are
(6 0) (2 2) (0 4) with objectives 12 10 12: the optimum is 10 at (2 2). The
duals solve ya (1 1) + yb (1 2) = (2 3): ya = 1, yb = 1, and 4 + 6 = 10."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint a (>= (+ x y) 4))
                               (:constraint b (>= (+ x (* 2 y)) 6)))
                :objective '(:minimize (+ (* 2 x) (* 3 y)))))

(defun free-problem ()
  "Minimise 2y - x on x + y = 2, x <= 5, both free. On the line y = 2 - x
the objective is 4 - 3x, least at x = 5: -11 at (5 -3). The duals solve
ye (1 1) + yu (1 0) = (-1 2): ye = 2, yu = -3, and 2 * 2 - 3 * 5 = -11."
  (make-problem :variables '(x y)
                :constraints '((:constraint e (= (+ x y) 2))
                               (:constraint u (<= x 5)))
                :objective '(:minimize (- (* 2 y) x))))

(defun boxed-problem ()
  "Maximise x - y on 1 <= x <= 4, -2 <= y <= 2, no constraints: 6 at
(4 -2). Duals: 1 on (:upper x), -1 on (:lower y); 1 * 4 + -1 * -2 = 6."
  (make-problem :variables '((x :lower 1 :upper 4) (y :lower -2 :upper 2))
                :objective '(:maximize (- x y))))

(defun equalities-problem (&key repeated)
  "Minimise x on x + y = 10, x - y = 2: the one point (6 4). The duals solve
y1 (1 1) + y2 (1 -1) = (1 0): 1/2 each, and 10/2 + 2/2 = 6. With REPEATED
the first equality is there twice: a redundant row, the same answer."
  (make-problem :variables '(x y)
                :constraints `((:constraint sum (= (+ x y) 10))
                               ,@(when repeated '((:constraint again (= (+ y x) 10))))
                               (:constraint difference (= (- x y) 2)))
                :objective '(:minimize x)))

(defun third-problem ()
  "Maximise x + y on x + 2y <= 1, 2x + y <= 1, both free: the two lines meet
at (1/3 1/3), objective 2/3. The duals solve yp (1 2) + yq (2 1) = (1 1):
1/3 each, and 1/3 + 1/3 = 2/3. The coefficient 2 is written as a float."
  (make-problem :variables '(x y)
                :constraints '((:constraint p (<= (+ x (* 2.0d0 y)) 1))
                               (:constraint q (<= (+ (* 2 x) y) 1)))
                :objective '(:maximize (+ x y))))

(defun conflict-problem (&key objective)
  "x >= 5 and x <= 3 cannot both hold; y <= 10 has no part in it. The only
irreducible core is (lo hi). Farkas: -1 on lo, 1 on hi: 0 <= -2."
  (make-problem :variables '(x y)
                :constraints '((:constraint lo (>= x 5))
                               (:constraint hi (<= x 3))
                               (:constraint other (<= y 10)))
                :objective objective))

(defun crossed-bounds-problem ()
  "lower > upper is not a syntax error: the problem is infeasible, and its
core is the two bounds."
  (make-problem :variables '((x :lower 4 :upper 1) (y :lower 0))
                :constraints '((:constraint fine (<= (+ x y) 100)))
                :objective '(:minimize x)))

(defun never-problem ()
  "A constant row that is false, (<= 1 0), makes any problem infeasible,
alone: the core is (never)."
  (make-problem :variables '(x)
                :constraints '((:constraint fine (<= x 1))
                               (:constraint never (<= 1 0)))
                :objective '(:minimize x)))

(defun open-problem ()
  "Maximise x + y on x - y <= 1, x, y >= 0: feasible at (0 0), and (1 1) is
a direction that keeps every row and improves the objective for ever."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint r (<= (- x y) 1)))
                :objective '(:maximize (+ x y))))

;;; Statuses and optima of fixed problems

(deftest optimum-of-a-maximisation
  (expect-optimum (production-problem) 11 '((x . 3) (y . 1))))

(deftest optimum-of-a-minimisation
  (expect-optimum (diet-problem) 10 '((x . 2) (y . 2))))

(deftest free-variables-take-negative-values
  (expect-optimum (free-problem) -11 '((x . 5) (y . -3)))
  ;; minimise x on x >= -7, x free and not bounded as a variable
  (expect-optimum (make-problem :variables '(x)
                                :constraints '((>= x -7))
                                :objective '(:minimize x))
                  -7 '((x . -7))))

(deftest bounds-are-rows
  (expect-optimum (boxed-problem) 6 '((x . 4) (y . -2))))

(deftest equalities
  (expect-optimum (equalities-problem) 6 '((x . 6) (y . 4))))

(deftest objective-constant-is-part-of-the-objective
  ;; minimise x + 10 on x >= 2: 12 at x = 2
  (expect-optimum (make-problem :variables '(x)
                                :constraints '((>= x 2))
                                :objective '(:minimize (+ x 10)))
                  12 '((x . 2))))

(deftest redundant-rows
  ;; c1 twice and once doubled: the region and the optimum of
  ;; PRODUCTION-PROBLEM are unchanged
  (expect-optimum (make-problem :variables '((x :lower 0) (y :lower 0))
                                :constraints '((:constraint c1 (<= (+ x y) 4))
                                               (:constraint c2 (<= (+ x (* 3 y)) 9))
                                               (:constraint c3 (<= x 3))
                                               (:constraint c1-again (<= (+ x y) 4))
                                               (:constraint c1-doubled
                                                (<= (+ (* 2 x) (* 2 y)) 8)))
                                :objective '(:maximize (+ (* 3 x) (* 2 y))))
                  11 '((x . 3) (y . 1)))
  ;; a repeated equality: the rows are linearly dependent
  (expect-optimum (equalities-problem :repeated t) 6 '((x . 6) (y . 4))))

(deftest constant-rows
  ;; rows with no variable left: (<= 0 1) and x - x = 0 always hold
  (expect-optimum (make-problem :variables '(x)
                                :constraints '((<= 0 1) (= (- x x) 0) (>= x 2))
                                :objective '(:minimize x))
                  2 '((x . 2)))
  ;; (<= 1 0) never does
  (expect-status (never-problem) :infeasible))

(deftest degenerate-vertex
  ;; three rows tight at (3 1) in two dimensions
  (expect-optimum (production-problem :second-limit 6) 11 '((x . 3) (y . 1))))

(deftest infeasible-is-an-answer
  (expect-status (conflict-problem) :infeasible)
  ;; infeasible wins over an objective that would be unbounded: y has no
  ;; lower limit
  (expect-status (conflict-problem :objective '(:minimize y)) :infeasible)
  ;; two equalities that disagree
  (expect-status (make-problem :variables '(x)
                               :constraints '((= x 1) (= x 2))
                               :objective '(:minimize x))
                 :infeasible))

(deftest lower-above-upper-is-infeasible
  (expect-status (crossed-bounds-problem) :infeasible))

(deftest unbounded-is-an-answer
  (expect-status (open-problem) :unbounded)
  ;; minimise x on x <= 3
  (expect-status (make-problem :variables '(x)
                               :constraints '((<= x 3))
                               :objective '(:minimize x))
                 :unbounded)
  ;; maximise x on x = y: the line itself is the direction
  (expect-status (make-problem :variables '(x y)
                               :constraints '((= x y))
                               :objective '(:maximize x))
                 :unbounded))

(deftest no-objective-is-feasibility
  ;; any feasible point is :OPTIMAL, and there is no objective value
  (let* ((problem (production-problem :objective nil))
         (solution (expect-status problem :optimal)))
    (ok (null (solution-objective solution)))
    (ok (feasible-point-p problem (solution-values solution))))
  (expect-status (conflict-problem) :infeasible)
  ;; never :UNBOUNDED, whatever the region
  (expect-status (make-problem :variables '(x y) :constraints '((<= x y))) :optimal))

(deftest no-constraints
  ;; the bound alone decides: minimise x on x >= 2
  (expect-optimum (make-problem :variables '((x :lower 2)) :objective '(:minimize x))
                  2 '((x . 2)))
  ;; nothing stops x
  (expect-status (make-problem :variables '(x) :objective '(:minimize x)) :unbounded)
  ;; no rows and no objective: any point will do
  (let ((solution (expect-status (make-problem :variables '(x y)) :optimal)))
    (ok (equal (mapcar #'car (solution-values solution)) '(x y)))))

;;; Duals, on problems with one optimal point and one dual solution

(deftest duals-of-non-degenerate-problems
  (cond ((not (capable-p :duals))
         (skip "the backend does not declare :duals"))
        (t
         (expect-duals (production-problem) '((c1 . 2) (c3 . 1)))
         (expect-duals (diet-problem) '((a . 1) (b . 1)))
         (expect-duals (free-problem) '((e . 2) (u . -3)))
         (expect-duals (equalities-problem) '((sum . 1/2) (difference . 1/2)))
         (expect-duals (third-problem) '((p . 1/3) (q . 1/3))))))

(deftest duals-of-bounds
  (cond ((not (capable-p :duals))
         (skip "the backend does not declare :duals"))
        (t
         (expect-duals (boxed-problem) '(((:upper x) . 1) ((:lower y) . -1)))
         (expect-duals (make-problem :variables '((x :lower 2)) :objective '(:minimize x))
                       '(((:lower x) . 1))))))

;;; The oracle: generated problems

(defun expect-oracle-answer (problem)
  (let ((expected (oracle problem))
        (actual (answer problem)))
    (ok (eq (solution-status actual) (solution-status expected)))
    (ok (eql (solution-objective actual) (solution-objective expected)))
    (expect-sound problem actual)))

(deftest-parametrize generated-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 60 collect (list seed)))
  (expect-oracle-answer (random-problem seed)))

(deftest-parametrize generated-small-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 100 below 120 collect (list seed)))
  (expect-oracle-answer (random-problem seed :variables 2 :constraints 3)))

(deftest-parametrize generated-wider-problems-equal-the-oracle
    ((seed) :rows (loop for seed from 200 below 212 collect (list seed)))
  (expect-oracle-answer (random-problem seed :variables 4 :constraints 5)))

;;; Certificates: accepted as given, refused when tampered with

(deftest tampered-optimality-certificate-is-refused
  (cond ((not (capable-p :certificate))
         (skip "the backend does not declare :certificate"))
        (t
         (let* ((problem (production-problem))
                (certificate (solution-certificate (answer problem))))
           (ok (eq t (check-certificate problem certificate)))
           ;; another point: infeasible, or no longer worth the dual bound
           (ng (check-certificate problem (changed-certificate certificate :values #'1+)))
           (ng (check-certificate problem (changed-certificate certificate :values #'1-)))
           ;; other duals: they no longer add up to the objective
           (ng (check-certificate problem
                                  (changed-certificate certificate :duals (lambda (y) (* 2 y)))))
           (ng (check-certificate problem (changed-certificate certificate :duals #'-)))
           (ng (check-certificate problem (list :optimal
                                                :values (getf (rest certificate) :values)
                                                :duals '())))))))

(deftest tampered-infeasibility-certificate-is-refused
  (cond ((not (capable-p :certificate))
         (skip "the backend does not declare :certificate"))
        (t
         (let* ((problem (conflict-problem))
                (certificate (solution-certificate (answer problem))))
           (ok (eq t (check-certificate problem certificate)))
           (ok (subsequence-p (mapcar #'car (getf (rest certificate) :multipliers))
                              '(lo hi other)))
           (ng (check-certificate problem (changed-certificate certificate :multipliers #'-)))
           (ng (check-certificate problem '(:infeasible :multipliers ())))
           ;; the same multipliers prove nothing about a feasible problem
           (ng (check-certificate (make-problem :variables '(x y)
                                                :constraints '((:constraint lo (>= x 3))
                                                               (:constraint hi (<= x 5))
                                                               (:constraint other (<= y 10))))
                                  certificate))))))

(deftest tampered-unboundedness-certificate-is-refused
  (cond ((not (capable-p :certificate))
         (skip "the backend does not declare :certificate"))
        (t
         (let* ((problem (open-problem))
                (certificate (solution-certificate (answer problem))))
           (ok (eq t (check-certificate problem certificate)))
           (ng (check-certificate problem (changed-certificate certificate :ray #'-)))
           (ng (check-certificate problem (list :unbounded
                                                :values (getf (rest certificate) :values)
                                                :ray '())))
           ;; the ray does not improve the opposite objective
           (ng (check-certificate (make-problem :variables '((x :lower 0) (y :lower 0))
                                                :constraints '((:constraint r (<= (- x y) 1)))
                                                :objective '(:minimize (+ x y)))
                                  certificate))))))

;;; Cores

(defun expect-irreducible-core (problem ids)
  "IDS are rows of PROBLEM, in row order, that cannot hold together, and
without any one of them the rest can. The oracle is the judge."
  (ok (consp ids))
  (ok (subsequence-p ids (mapcar #'first (problem-rows problem))))
  (ok (eq (solution-status (oracle (restrict-problem problem ids))) :infeasible))
  (ok (every (lambda (id)
               (not (eq (solution-status
                         (oracle (restrict-problem problem (remove id ids :test #'equal))))
                        :infeasible)))
             ids)))

(deftest cores-of-fixed-problems
  (ok (equal (multiple-value-list (infeasible-core (conflict-problem) :backend *backend*))
             '((lo hi) t)))
  (ok (equal (multiple-value-list (infeasible-core (crossed-bounds-problem) :backend *backend*))
             '(((:lower x) (:upper x)) t)))
  (ok (equal (multiple-value-list (infeasible-core (never-problem) :backend *backend*))
             '((never) t))))

(deftest core-of-a-problem-with-several
  ;; x >= 5 against x <= 3 or against x <= 2: two irreducible cores
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint low (>= x 5))
                                              (:constraint high (<= x 3))
                                              (:constraint higher (<= x 2))))))
    (multiple-value-bind (ids infeasible-p) (infeasible-core problem :backend *backend*)
      (ok (eq infeasible-p t))
      (expect-irreducible-core problem ids)
      (ok (member ids '((low high) (low higher)) :test #'equal)))))

(deftest core-of-a-feasible-problem-is-empty
  (ok (equal (multiple-value-list (infeasible-core (production-problem) :backend *backend*))
             '(nil nil)))
  (ok (equal (multiple-value-list (infeasible-core (open-problem) :backend *backend*))
             '(nil nil))))

(deftest core-that-need-not-be-minimal
  (let ((problem (conflict-problem)))
    (multiple-value-bind (ids infeasible-p)
        (infeasible-core problem :backend *backend* :minimal nil)
      (ok (eq infeasible-p t))
      (ok (subsequence-p ids '(lo hi other)))
      (ok (eq (solution-status (oracle (restrict-problem problem ids))) :infeasible)))))

(deftest-parametrize cores-of-generated-problems
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (let ((problem (random-problem seed)))
    (multiple-value-bind (ids infeasible-p) (infeasible-core problem :backend *backend*)
      (cond ((eq (solution-status (oracle problem)) :infeasible)
             (ok (eq infeasible-p t))
             (expect-irreducible-core problem ids))
            (t
             (ok (null infeasible-p))
             (ok (null ids)))))))

;;; Exactness

(deftest exact-third
  (cond ((not (capable-p :exact))
         (skip "the backend does not declare :exact"))
        (t
         (let ((solution (expect-optimum (third-problem) 2/3 '((x . 1/3) (y . 1/3)))))
           (ok (eql (solution-value solution 'x) 1/3))
           (ok (solution-exact-p solution)))
         ;; maximise x on 3x <= 1
         (expect-optimum (make-problem :variables '(x)
                                       :constraints '((<= (* 3 x) 1))
                                       :objective '(:maximize x))
                         1/3 '((x . 1/3))))))

(deftest floats-are-read-as-rationals
  (cond ((not (capable-p :exact))
         (skip "the backend does not declare :exact"))
        (t
         ;; minimise x on 0.5 x >= 0.25: x = 1/2, exactly
         (expect-optimum (make-problem :variables '(x)
                                       :constraints '((>= (* 0.5d0 x) 0.25))
                                       :objective '(:minimize x))
                         1/2 '((x . 1/2))))))

;;; Budget

(defun budget-run (problem budget allowance)
  "PROBLEM solved under BUDGET. Each time the budget runs out ALLOWANCE more
steps are allowed with STORE-VALUE, or none when ALLOWANCE is NIL. Two
values: the solution, and the budgets the condition reported, first signal
first."
  (let ((reported '()))
    (values (handler-bind ((optimize-budget-exceeded
                             (lambda (condition)
                               (push (optimize-budget-exceeded-budget condition) reported)
                               (when allowance
                                 (store-value allowance condition)))))
              (answer problem :budget budget))
            (reverse reported))))

(deftest budget-zero-always-runs-out
  (dolist (problem (list (production-problem) (conflict-problem) (open-problem)
                         (make-problem :variables '(x))))
    (let ((solution (answer problem :budget 0)))
      (ok (eq (solution-status solution) :budget))
      (ok (eq (solution-problem solution) problem))
      (ok (null (solution-values solution)))
      (ok (null (solution-objective solution)))
      (ok (null (solution-duals solution)))
      (ok (null (solution-certificate solution))))))

(deftest budget-exceeded-is-signalled-not-an-error
  (multiple-value-bind (solution reported) (budget-run (production-problem) 0 nil)
    (ok (eq (solution-status solution) :budget))
    (ok (equal reported '(0)))))

(deftest store-value-goes-on-to-the-answer
  (multiple-value-bind (solution reported) (budget-run (production-problem) 0 1000000)
    (ok (eq (solution-status solution) :optimal))
    (ok (eql (solution-objective solution) 11))
    (ok (= (length reported) 1)))
  (multiple-value-bind (solution reported) (budget-run (conflict-problem) 0 1000000)
    (ok (eq (solution-status solution) :infeasible))
    (ok (= (length reported) 1)))
  (multiple-value-bind (solution reported) (budget-run (open-problem) 0 1000000)
    (ok (eq (solution-status solution) :unbounded))
    (ok (= (length reported) 1))))

(deftest budget-counts-steps
  ;; Allowing one step at a time counts the steps of a solve: it runs out
  ;; once per step. A budget of that many is enough, one less is not.
  (dolist (problem (list (production-problem) (conflict-problem) (open-problem)))
    (let ((status (solution-status (answer problem))))
      (multiple-value-bind (solution reported) (budget-run problem 0 1)
        (let ((steps (length reported)))
          (ok (eq (solution-status solution) status))
          (ok (>= steps 1))
          (multiple-value-bind (solution reported) (budget-run problem steps nil)
            (ok (eq (solution-status solution) status))
            (ok (null reported)))
          (multiple-value-bind (solution reported) (budget-run problem (1- steps) nil)
            (ok (eq (solution-status solution) :budget))
            (ok (= (length reported) 1)))
          (multiple-value-bind (solution reported) (budget-run problem 0 steps)
            (ok (eq (solution-status solution) status))
            (ok (= (length reported) 1))))))))

(deftest no-budget-is-no-limit
  (multiple-value-bind (solution reported) (budget-run (production-problem) nil nil)
    (ok (eq (solution-status solution) :optimal))
    (ok (null reported))))
