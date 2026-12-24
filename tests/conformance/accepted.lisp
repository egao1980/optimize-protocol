(in-package #:optimize-protocol/conformance/accepted)

;;; The accepted suite (0.4.0): what RUN-CONFORMANCE asks of a backend that
;;; does not declare :EXACT, and asks of an exact one as well.
;;;
;;; An inexact backend cannot be held to equal values. It is held to this:
;;; its status on every problem is the reference backend's, and its
;;; :OPTIMAL answers are accepted by acceptance criteria that state what the
;;; suite needs of an answer: the default criteria (there is an answer, no
;;; required row or bound is contradicted on the interval facts), an
;;; accuracy no coarser than 1/1000, and an objective interval that holds
;;; the reference backend's optimum. A refusal prints its explanation.
;;;
;;; Problems with strengths and :lex objectives, sessions, duals,
;;; certificates, cores and budgets are the exact suite's.

(defparameter *suite-facts* '((:accuracy-limit 1/1000))
  "The facts the suite adds to the default criteria for every answer.")

(defun capable-p (capability)
  (and (member capability (backend-capabilities *backend*)) t))

(defun answer (problem)
  "PROBLEM solved by the backend under test."
  (solve problem :backend *backend*))

(defun oracle (problem)
  "PROBLEM solved by the reference backend."
  (solve problem :backend (make-instance 'reference-backend)))

(defun objective-facts (objective)
  "The objective is OBJECTIVE: both limits. None without an objective."
  (and objective
       `((:at-least :objective 0 ,objective)
         (:at-most :objective 0 ,objective))))

(defun expect-accepted (solution objective)
  "SOLUTION is accepted by the suite's criteria, its objective interval
holding OBJECTIVE (NIL: the problem has none)."
  (let ((judgement (judge solution
                          :facts (append *suite-facts* (objective-facts objective)))))
    (ok (judgement-accepted-p judgement)
        (if (judgement-accepted-p judgement)
            "accepted"
            (judgement-explanation judgement)))
    judgement))

(defun expect-sound-shape (problem solution)
  "What holds for any answer: the problem it answers, values for every
variable in declaration order exactly when :OPTIMAL, exactness and
accuracy as declared."
  (ok (eq (solution-problem solution) problem))
  (if (eq (solution-status solution) :optimal)
      (ok (equal (mapcar #'car (solution-values solution))
                 (mapcar #'variable-name (problem-variables problem))))
      (ok (null (solution-values solution))))
  (cond ((capable-p :exact)
         (ok (solution-exact-p solution))
         (ok (eql 0 (solution-accuracy solution))))
        (t
         (let ((accuracy (solution-accuracy solution)))
           (ok (or (null accuracy)
                   (and (rationalp accuracy) (not (minusp accuracy)))))))))

(defun expect-oracle-acceptance (problem)
  "The backend's status on PROBLEM is the reference backend's, and an
:OPTIMAL answer is accepted with the reference backend's optimum."
  (let ((expected (oracle problem))
        (actual (answer problem)))
    (ok (eq (solution-status actual) (solution-status expected)))
    (expect-sound-shape problem actual)
    (when (and (eq (solution-status actual) :optimal)
               (eq (solution-status expected) :optimal))
      (expect-accepted actual (solution-objective expected)))))

;;; Fixed problems, each with its answer worked out by hand

(defun production-problem ()
  "Maximise 3x + 2y on x + y <= 4, x + 3y <= 9, x <= 3, x, y >= 0: 11 at
(3 1)."
  (make-problem :variables '((x :lower 0 :upper 3) (y :lower 0))
                :constraints '((:constraint first (<= (+ x y) 4))
                               (:constraint second (<= (+ x (* 3 y)) 9)))
                :objective '(:maximize (+ (* 3 x) (* 2 y)))))

(defun diet-problem ()
  "Minimise 2x + 3y on x + y >= 4, x + 2y >= 6, x, y >= 0: 10 at (2 2)."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint energy (>= (+ x y) 4))
                               (:constraint protein (>= (+ x (* 2 y)) 6)))
                :objective '(:minimize (+ (* 2 x) (* 3 y)))))

(defun third-problem ()
  "Maximise x + y on x + 2y <= 1, 2x + y <= 1, both free: 2/3 at
(1/3 1/3), which no double holds."
  (make-problem :variables '(x y)
                :constraints '((:constraint a (<= (+ x (* 2 y)) 1))
                               (:constraint b (<= (+ (* 2 x) y) 1)))
                :objective '(:maximize (+ x y))))

(defun equalities-problem ()
  "Minimise x on x + y = 10, x - y = 2: the one point (6 4)."
  (make-problem :variables '(x y)
                :constraints '((:constraint sum (= (+ x y) 10))
                               (:constraint difference (= (- x y) 2)))
                :objective '(:minimize x)))

(defun feasibility-problem ()
  "No objective: any point of x + y >= 2, x <= 5, y <= 5 is an answer."
  (make-problem :variables '((x :upper 5) (y :upper 5))
                :constraints '((:constraint enough (>= (+ x y) 2)))))

(defun conflict-problem ()
  "x >= 5 and x <= 3 cannot both hold."
  (make-problem :variables '(x)
                :constraints '((:constraint low (>= x 5))
                               (:constraint high (<= x 3)))
                :objective '(:minimize x)))

(defun open-problem ()
  "Maximise x + y on x - y <= 1, x, y >= 0: unbounded along (1 1)."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint band (<= (- x y) 1)))
                :objective '(:maximize (+ x y))))

(defun projection-problem ()
  "Minimise (x - 3)^2 + (y - 1)^2 on x + y = 2, both free: 2 at (2 0)."
  (make-problem :variables '(x y)
                :constraints '((:constraint line (= (+ x y) 2)))
                :objective '(:minimize (+ (square (- x 3)) (square (- y 1))))))

(deftest optima-of-fixed-problems-are-accepted
  (loop for (problem objective) in (list (list (production-problem) 11)
                                         (list (diet-problem) 10)
                                         (list (third-problem) 2/3)
                                         (list (equalities-problem) 6))
        do (let ((solution (answer problem)))
             (ok (eq (solution-status solution) :optimal))
             (expect-sound-shape problem solution)
             (when (eq (solution-status solution) :optimal)
               (expect-accepted solution objective)))))

(deftest an-answer-to-a-problem-without-an-objective-is-accepted
  (let* ((problem (feasibility-problem))
         (solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (expect-sound-shape problem solution)
    (when (eq (solution-status solution) :optimal)
      (expect-accepted solution nil))))

(deftest an-answer-without-values-is-not-accepted
  ;; statuses are values, and only an answer with values can be accepted
  (loop for (problem status) in (list (list (conflict-problem) :infeasible)
                                      (list (open-problem) :unbounded))
        do (let ((solution (answer problem)))
             (ok (eq (solution-status solution) status))
             (expect-sound-shape problem solution)
             (let ((judgement (judge solution :facts *suite-facts*)))
               (ok (null (judgement-accepted-p judgement)))
               (ok (eq (judgement-status judgement) (solution-status solution)))))))

(deftest a-worse-objective-than-the-optimum-is-not-accepted
  ;; the suite's criteria do refuse: the same answer, asked for more than
  ;; the optimum, is not accepted
  (let* ((problem (production-problem))
         (solution (answer problem)))
    (ok (eq (solution-status solution) :optimal))
    (when (eq (solution-status solution) :optimal)
      (ok (null (judgement-accepted-p
                 (judge solution :facts (append *suite-facts*
                                                '((:at-least :objective 0 12))))))))))

(deftest an-exact-backend-crosses-no-limit
  (cond ((not (capable-p :exact))
         (skip "the backend does not declare :exact"))
        (t
         (dolist (problem (list (production-problem) (diet-problem) (third-problem)))
           (let ((judgement (judge (answer problem) :facts '((:strict :row) (:strict :value)))))
             (ok (judgement-accepted-p judgement))
             (ok (null (judgement-query judgement '(:crossing ?k ?s)))))))))

(deftest a-quadratic-optimum-is-accepted
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (let* ((problem (projection-problem))
                (solution (answer problem)))
           (ok (eq (solution-status solution) :optimal))
           (expect-sound-shape problem solution)
           (when (eq (solution-status solution) :optimal)
             (expect-accepted solution 2))))))

;;; The oracle: generated problems

(deftest-parametrize generated-problems-are-accepted
    ((seed) :rows (loop for seed from 0 below 60 collect (list seed)))
  (expect-oracle-acceptance (random-problem seed)))

(deftest-parametrize generated-small-problems-are-accepted
    ((seed) :rows (loop for seed from 100 below 130 collect (list seed)))
  (expect-oracle-acceptance (random-problem seed :variables 2 :constraints 3)))

(deftest-parametrize generated-wider-problems-are-accepted
    ((seed) :rows (loop for seed from 200 below 212 collect (list seed)))
  (expect-oracle-acceptance (random-problem seed :variables 4 :constraints 5)))

(deftest-parametrize generated-quadratic-problems-are-accepted
    ((seed) :rows (loop for seed from 0 below 40 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-acceptance (random-quadratic-problem seed)))))

(deftest-parametrize generated-wider-quadratic-problems-are-accepted
    ((seed) :rows (loop for seed from 0 below 16 collect (list seed)))
  (cond ((not (capable-p :quadratic))
         (skip "the backend does not declare :quadratic"))
        (t
         (expect-oracle-acceptance
          (random-quadratic-problem seed :variables 3 :constraints 3)))))
