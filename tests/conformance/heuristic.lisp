(in-package #:optimize-protocol/conformance/heuristic)

;;; The heuristic suite (0.7.0): what a backend that declares :HEURISTIC
;;; must do. It does not ask for the optimum. It asks that an answer says
;;; what it is (a point of the problem, a status that claims no more than
;;; was shown, a bound on the right side), that the seed is the whole of
;;; the randomness, that a run keeps the laws of a run (going on equals one
;;; longer advance, incumbents only improve, the observers and the clock
;;; are obeyed, a feasible hint is not lost), and that on the fixed problems
;;; below the answer after *HEURISTIC-BUDGET* steps is within
;;; *HEURISTIC-RELATIVE-GAP* of the exact optimum, by *BOUNDED-CRITERIA*.
;;; The tests of a run are skipped for a backend that does not declare
;;; :ANYTIME, those of a black box and of moves for one that does not
;;; declare :BLACK-BOX and :MOVES.

(defun capable-p (capability)
  (and (member capability (backend-capabilities *backend*)) t))

(defun oracle (problem)
  "PROBLEM solved by the reference backend."
  (solve problem :backend (make-instance 'reference-backend)))

(defun answer (problem &rest keys &key (budget *heuristic-budget*) (seed 0)
               &allow-other-keys)
  "PROBLEM solved by the backend under test with BUDGET steps and SEED."
  (apply #'solve problem :backend *backend* :budget budget :seed seed keys))

(defun new-run (problem &rest keys)
  (apply #'make-run problem :backend *backend* keys))

(defun better-p (problem new old)
  "True when the objective NEW is strictly better than OLD for PROBLEM."
  (if (eq (problem-objective-terms problem) :maximize)
      (> new old)
      (< new old)))

(defun trail (problem &rest keys &key (budget *heuristic-budget*) (seed 0)
              &allow-other-keys)
  "What a run of PROBLEM shows from outside: the objectives ON-IMPROVE saw
in order, then the status, the values, the steps and the improvements."
  (let* ((seen '())
         (run (apply #'new-run problem
                     :seed seed
                     :on-improve (lambda (solution)
                                   (push (solution-objective solution) seen))
                     (loop for (key value) on keys by #'cddr
                           unless (member key '(:budget :seed))
                             append (list key value))))
         (solution (advance run :budget budget)))
    (list (reverse seen) (solution-status solution) (solution-values solution)
          (run-steps run) (run-improvements run))))

;;; Fixed problems. Each has its answer worked out by hand in its docstring.

(defun knapsack-problem ()
  "Maximise 5a + 4b + 3c + 2d over Booleans on cap: 2a + 3b + c + 2d <= 5.
By weight: a c d weigh 5 and are worth 10; a b weigh 5 and are worth 9;
b c weigh 4 and are worth 7; nothing of weight 5 or less is worth more
than 10. The optimum is 10 at (1 0 1 1). All zeros is a point, worth 0."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean)
                             (c :kind :boolean) (d :kind :boolean))
                :constraints '((:constraint cap (<= (+ (* 2 a) (* 3 b) c (* 2 d)) 5)))
                :objective '(:maximize (+ (* 5 a) (* 4 b) (* 3 c) (* 2 d)))))

(defun cover-problem ()
  "Minimise 3a + 2b + 4c over Booleans on ab: a + b >= 1, bc: b + c >= 1,
ac: a + c >= 1: two of the three at least. a b costs 5, b c 6, a c 7, all
three 9: the optimum is 5 at (1 1 0). All zeros is no point."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
                :constraints '((:constraint ab (>= (+ a b) 1))
                               (:constraint bc (>= (+ b c) 1))
                               (:constraint ac (>= (+ a c) 1)))
                :objective '(:minimize (+ (* 3 a) (* 2 b) (* 4 c)))))

(defun whole-problem ()
  "Maximise 3x + 2y over integers in [0, 5] on c: x + y <= 4, d: x <= 3:
x = 3 leaves y <= 1: 11 at (3 1); x = 2 gives at most 10."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 5)
                             (y :kind :integer :lower 0 :upper 5))
                :constraints '((:constraint c (<= (+ x y) 4)) (:constraint d (<= x 3)))
                :objective '(:maximize (+ (* 3 x) (* 2 y)))))

(defun box-problem ()
  "Maximise x - y over reals, 1 <= x <= 4, -2 <= y <= 2, no constraints: 6
at (4 -2)."
  (make-problem :variables '((x :lower 1 :upper 4) (y :lower -2 :upper 2))
                :objective '(:maximize (- x y))))

(defun conflict-problem ()
  "lo: x >= 5 against hi: x <= 3 over integers in [0, 9]: no point."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 9)
                             (y :kind :integer :lower 0 :upper 9))
                :constraints '((:constraint lo (>= x 5)) (:constraint hi (<= x 3)))
                :objective '(:maximize (+ x y))))

(defun bowl (x y)
  "(x - 3)^2 + (y - 1)^2 + 2: 2 at (3 1), and 3 or more at any other
integers."
  (+ (* (- x 3) (- x 3)) (* (- y 1) (- y 1)) 2))

(defun bowl-problem ()
  "Minimise BOWL, a black box, over integers in [0, 5] on cap: x + y <= 5:
2 at (3 1), which is on the right side of cap."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 5)
                             (y :kind :integer :lower 0 :upper 5))
                :constraints '((:constraint cap (<= (+ x y) 5)))
                :objective '(:minimize (:function bowl (x y)))))

(defun fixed-problems ()
  "((problem optimum) ...): the fixed problems that have a point, each with
its exact optimum."
  (append (list (list (knapsack-problem) 10)
                (list (cover-problem) 5)
                (list (whole-problem) 11)
                (list (box-problem) 6))
          (when (capable-p :black-box)
            (list (list (bowl-problem) 2)))))

(defun seeds ()
  '(0 1 2))

;;; An answer says what it is

(defun expect-honest (problem solution &optional (oracle (oracle problem)))
  "The assertions that hold for any answer of a heuristic backend to
PROBLEM, whose answer by the reference backend is ORACLE (NIL: unknown)."
  (let ((status (solution-status solution))
        (values (solution-values solution)))
    (ok (member status '(:optimal :feasible :infeasible :unbounded :budget)))
    (ok (eq (solution-problem solution) problem))
    (cond (values
           (ok (member status '(:optimal :feasible)))
           ;; a point of the problem: the rows, the bounds, integrality
           (when (solution-exact-p solution)
             (ok (eq (check-certificate problem (list :feasible :values values)) t)))
           ;; whose objective is the problem's at that point
           (ok (equal (solution-objective solution)
                      (problem-objective-value problem values))))
          (t
           (ok (member status '(:infeasible :unbounded :budget)))))
    (when (solution-gap solution)
      (ok (>= (solution-gap solution) 0)))
    (when oracle
      (let ((known (solution-status oracle)))
        ;; a status that says proven is the status there is, and the
        ;; optimum is the optimum
        (when (solution-proven-p solution)
          (ok (eq status known))
          (when (eq status :optimal)
            (ok (equal (solution-objective solution) (solution-objective oracle)))))
        (when (eq known :infeasible)
          (ok (null values)))
        (when (and (eq known :optimal) (solution-objective oracle))
          ;; no point is better than the optimum, and a bound is not on
          ;; the wrong side of it
          (when (and values (solution-exact-p solution))
            (ok (not (better-p problem (solution-objective solution)
                               (solution-objective oracle)))))
          (when (solution-bound solution)
            (ok (not (better-p problem (solution-objective oracle)
                               (solution-bound solution))))))))))

(deftest answers-to-the-fixed-problems-are-honest
  (dolist (seed (seeds))
    (loop for (problem) in (fixed-problems)
          do (expect-honest problem (answer problem :seed seed)
                            (and (null (problem-objective-function problem))
                                 (oracle problem))))
    (let ((problem (conflict-problem)))
      (expect-honest problem (answer problem :seed seed)))))

(deftest a-short-search-claims-no-more-than-a-long-one
  ;; one step, a few: whatever there is by then is honest too
  (dolist (budget '(0 1 2 5))
    (loop for (problem) in (fixed-problems)
          do (expect-honest problem (answer problem :budget budget)
                            (and (null (problem-objective-function problem))
                                 (oracle problem))))
    (let ((problem (conflict-problem)))
      (expect-honest problem (answer problem :budget budget)))))

(deftest a-problem-without-a-point-has-no-incumbent
  (dolist (seed (seeds))
    (let ((solution (answer (conflict-problem) :seed seed)))
      (ok (null (solution-values solution)))
      ;; :BUDGET, or :INFEASIBLE from a backend that can show it
      (ok (member (solution-status solution) '(:budget :infeasible))))))

(deftest-parametrize answers-to-generated-zero-one-problems-are-honest
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (let ((problem (random-zero-one-problem seed :integers nil)))
    (expect-honest problem (answer problem :budget (min *heuristic-budget* 300)))))

(deftest-parametrize answers-to-generated-integer-problems-are-honest
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (let ((problem (random-integer-problem seed :reals 0)))
    (expect-honest problem (answer problem :budget (min *heuristic-budget* 300)))))

;;; Good enough, against the exact optimum

(deftest answers-to-the-fixed-problems-are-good-enough
  (let ((purpose (list (list :at-most :relative-gap 0 *heuristic-relative-gap*))))
    (dolist (seed (seeds))
      (loop for (problem optimum) in (fixed-problems)
            ;; the exact optimum is the best bound there is
            for solution = (answer problem :seed seed :bound optimum)
            for judgement = (judge solution :criteria *bounded-criteria* :facts purpose)
            do (ok (judgement-accepted-p judgement)
                   (format nil "seed ~D, optimum ~A: ~A at ~S~%~A"
                           seed optimum (solution-objective solution)
                           (solution-values solution)
                           (judgement-explanation judgement)))))))

(deftest a-bound-given-is-the-bound-of-the-answer
  (loop for (problem optimum) in (fixed-problems)
        for solution = (answer problem :bound optimum)
        do (ok (eql (solution-bound solution) optimum))
           (ok (eql (solution-gap solution)
                    (abs (- optimum (solution-objective solution)))))))

;;; Seeds

(deftest a-seed-names-the-run
  (if (capable-p :anytime)
      (dolist (seed (seeds))
        (loop for (problem) in (fixed-problems)
              do (ok (equal (trail problem :seed seed) (trail problem :seed seed)))))
      (dolist (seed (seeds))
        (loop for (problem) in (fixed-problems)
              do (ok (equal (solution-values (answer problem :seed seed))
                            (solution-values (answer problem :seed seed))))))))

(deftest no-seed-is-the-seed-zero
  (loop for (problem) in (fixed-problems)
        do (ok (equal (solution-values (solve problem :backend *backend*
                                                      :budget *heuristic-budget*))
                      (solution-values (answer problem :seed 0))))))

;;; The laws of a run

(deftest going-on-equals-one-longer-advance
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        (loop for (problem) in (cons (list (conflict-problem)) (fixed-problems))
              for whole = (trail problem :seed seed :budget 60)
              do (dolist (budgets '((1 59) (30 30) (7 13 40) (59 1)))
                   (let* ((seen '())
                          (run (new-run problem
                                        :seed seed
                                        :on-improve (lambda (solution)
                                                      (push (solution-objective solution)
                                                            seen)))))
                     (dolist (budget budgets)
                       (advance run :budget budget))
                     (let ((solution (run-solution run)))
                       (ok (equal (list (reverse seen) (solution-status solution)
                                        (solution-values solution)
                                        (run-steps run) (run-improvements run))
                                  whole)))))))))

(deftest a-larger-budget-is-never-worse
  (dolist (seed (seeds))
    (loop for (problem) in (fixed-problems)
          for answers = (loop for budget in '(1 3 10 30 100 300)
                              collect (answer problem :seed seed :budget budget))
          do (loop for (less more) on answers
                   while more
                   do (when (solution-values less)
                        ;; what there was is not lost, nor made worse
                        (ok (solution-values more))
                        (ok (not (better-p problem (solution-objective less)
                                           (solution-objective more)))))))))

(deftest incumbents-only-improve
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        (loop for (problem) in (fixed-problems)
              do (let* ((seen '())
                        (run (new-run problem :seed seed
                                              :on-improve (lambda (solution)
                                                            (push solution seen))))
                        (solution (advance run :budget *heuristic-budget*)))
                   ;; every one a point of the problem, each better than the last
                   (dolist (incumbent seen)
                     (expect-honest problem incumbent nil)
                     (ok (eq (solution-status incumbent) :feasible)))
                   (ok (loop for (later earlier) on seen
                             while earlier
                             always (better-p problem (solution-objective later)
                                              (solution-objective earlier))))
                   (ok (= (length seen) (run-improvements run)))
                   ;; the last one is the answer
                   (ok (consp seen))
                   (ok (equal (solution-values solution)
                              (solution-values (first seen)))))))))

(deftest a-run-says-nothing-is-proven
  ;; a run of an :ANYTIME backend has no way to state a proof in 0.7.0
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (loop for (problem optimum) in (fixed-problems)
            for solution = (answer problem :bound optimum)
            do (ok (eq (solution-status solution) :feasible))
               (ok (not (solution-proven-p solution))))))

(deftest until-stops-a-run-and-it-goes-on
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (loop for (problem) in (fixed-problems)
            do (let* ((run (new-run problem :until (constantly t)))
                      (values (multiple-value-list (advance run :budget *heuristic-budget*))))
                 ;; at the first incumbent
                 (ok (eq (second values) :accepted))
                 (ok (eql (run-improvements run) 1))
                 (ok (solution-values (first values)))
                 (let ((steps (run-steps run)))
                   ;; the incumbent still passes: no step
                   (ok (eq (nth-value 1 (advance run :budget 5)) :accepted))
                   (ok (eql (run-steps run) steps))
                   ;; without the test, on it goes
                   (let ((reason (nth-value 1 (advance run :until nil :budget 5))))
                     (ok (member reason '(:budget :finished)))
                     (ok (or (eq reason :finished)
                             (eql (run-steps run) (+ steps 5))))))))))

(deftest stop-run-stops-a-run-and-it-goes-on
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (loop for (problem) in (fixed-problems)
            do (let* ((stops 1)
                      (run (new-run problem
                                    :on-improve (lambda (solution)
                                                  (declare (ignore solution))
                                                  (when (plusp stops)
                                                    (decf stops)
                                                    (stop-run)))))
                      (values (multiple-value-list (advance run :budget *heuristic-budget*))))
                 (ok (eq (second values) :stopped))
                 (ok (eql (run-improvements run) 1))
                 (ok (solution-values (first values)))
                 (let ((steps (run-steps run))
                       (reason (nth-value 1 (advance run :budget 5))))
                   (ok (member reason '(:budget :finished)))
                   (ok (or (eq reason :finished)
                           (eql (run-steps run) (+ steps 5)))))))))

(deftest the-budget-of-a-run-is-its-steps
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (loop for (problem) in (fixed-problems)
            do (let* ((run (new-run problem))
                      ;; a run is made without a step
                      (before (run-steps run))
                      (reason (nth-value 1 (advance run :budget 7))))
                 (ok (eql before 0))
                 (ok (member reason '(:budget :finished)))
                 (ok (or (eq reason :finished) (eql (run-steps run) 7)))
                 ;; the backend says when it runs out, and STORE-VALUE goes on
                 (let* ((asked '())
                        (reason (nth-value
                                 1 (handler-bind ((optimize-budget-exceeded
                                                    (lambda (condition)
                                                      (push (optimize-budget-exceeded-budget
                                                             condition)
                                                            asked)
                                                      (when (null (rest asked))
                                                        (store-value 5 condition)))))
                                     (advance run :budget 4)))))
                   (ok (or (eq reason :finished)
                           (and (equal asked '(4 4)) (eql (run-steps run) 16)))))))))

(deftest a-timeout-of-zero-takes-no-step
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (let* ((run (new-run (knapsack-problem)))
             (values (multiple-value-list (advance run :timeout 0))))
        (ok (eq (second values) :timeout))
        (ok (eq (solution-status (first values)) :budget))
        (ok (eql (run-steps run) 0)))))

(deftest a-run-asks-the-clock-before-each-step
  ;; a clock that reads 0, 1, 2, ...: with a timeout of 3 the deadline has
  ;; passed at the fourth reading, the third of the backend
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (loop for (problem) in (fixed-problems)
            do (let* ((now -1)
                      (run (new-run problem))
                      (reason (let ((*run-clock* (lambda () (incf now))))
                                (nth-value 1 (advance run :timeout 3)))))
                 (ok (member reason '(:timeout :finished)))
                 (ok (or (eq reason :finished) (eql (run-steps run) 2)))))))

(deftest a-feasible-hint-is-not-lost
  ;; the first step of a run looks at its hint: the answer is never worse
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        (loop for (problem optimum) in (fixed-problems)
              for hint = (if (problem-objective-function problem)
                             '((x . 3) (y . 1))
                             (solution-values (oracle problem)))
              do (dolist (budget '(1 10 100))
                   (let ((solution (answer problem :seed seed :budget budget :hint hint)))
                     (ok (eql (solution-objective solution) optimum))))
                 ;; a solution is a hint
                 (let ((solution (answer problem
                                         :seed seed :budget 1
                                         :hint (make-solution problem :feasible
                                                                      :values hint))))
                   (ok (eql (solution-objective solution) optimum)))))))

(deftest a-hint-that-is-no-point-is-a-start
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        ;; all four items weigh 8, over the cap of 5; half a hint
        (dolist (hint '(((a . 1) (b . 1) (c . 1) (d . 1)) ((b . 1) (d . 1))))
          (let ((problem (knapsack-problem)))
            (expect-honest problem (answer problem :seed seed :hint hint)))))))

;;; Black boxes and moves

(deftest a-black-box-is-evaluated-not-read
  (if (not (capable-p :black-box))
      (skip "the backend does not declare :BLACK-BOX")
      (let* ((calls 0)
             (function (lambda (x y) (incf calls) (bowl x y)))
             (problem (make-problem
                       :variables '((x :kind :integer :lower 0 :upper 5)
                                    (y :kind :integer :lower 0 :upper 5))
                       :constraints '((:constraint cap (<= (+ x y) 5)))
                       :objective (list :minimize (list :function function '(x y)))))
             (solution (answer problem)))
        (ok (plusp calls))
        (expect-honest problem solution nil)
        (ok (eql (solution-objective solution)
                 (bowl (cdr (assoc 'x (solution-values solution)))
                       (cdr (assoc 'y (solution-values solution)))))))))

(deftest sources-of-moves-are-asked
  (if (not (and (capable-p :moves) (capable-p :anytime)))
      (skip "the backend does not declare :MOVES and :ANYTIME")
      (let* ((problem (whole-problem))
             (asked '())
             (source (lambda (problem values random)
                       (push (list problem values) asked)
                       (list :step (if (zerop (random-integer random 2)) 'x 'y)
                             (- 1 (* 2 (random-integer random 2))))))
             (solution (answer problem :moves (list source))))
        (ok (consp asked))
        ;; with the problem and a point of all its variables
        (ok (loop for (given values) in asked
                  always (and (eq given problem)
                              (equal (mapcar #'car values) '(x y))
                              (every #'realp (mapcar #'cdr values)))))
        (expect-honest problem solution)
        ;; the built-in sources by name
        (expect-honest problem (answer problem :moves (list :step :swap))))))
