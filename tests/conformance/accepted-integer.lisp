(in-package #:optimize-protocol/conformance/accepted)

;;; The accepted suite, 0.5.0: integer and Boolean variables, for a backend
;;; that declares :INTEGER (skipped otherwise).
;;;
;;; The status is the reference backend's, with one allowance: where the
;;; reference proves an optimum, :FEASIBLE counts as answered (a backend
;;; that stops on a limit of its own says so). Each answer with values is
;;; accepted by the suite's criteria: the default ones, which since 0.5.0
;;; hold every integer variable to an integer on its interval, an accuracy
;;; no coarser than 1/1000, and, when the backend claims :OPTIMAL, an
;;; objective interval that holds the reference backend's optimum.

(defmacro with-integer-backend (&body body)
  `(cond ((not (capable-p :integer))
          (skip "the backend does not declare :integer"))
         (t ,@body)))

(defun expect-integer-shape (problem solution)
  "As EXPECT-SOUND-SHAPE, for an answer that may be :FEASIBLE: values for
every variable in declaration order exactly when it is :OPTIMAL or
:FEASIBLE."
  (ok (eq (solution-problem solution) problem))
  (if (member (solution-status solution) '(:optimal :feasible))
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

(defun expect-integer-acceptance (problem)
  "The backend's status on PROBLEM is the reference backend's, :FEASIBLE
allowed for :OPTIMAL, and an answer with values is accepted: with the
reference backend's optimum when it claims :OPTIMAL."
  (let* ((expected (oracle problem))
         (actual (answer problem))
         (status (solution-status actual)))
    (if (eq (solution-status expected) :optimal)
        (ok (member status '(:optimal :feasible)))
        (ok (eq status (solution-status expected))))
    (expect-integer-shape problem actual)
    (when (eq (solution-status expected) :optimal)
      (case status
        (:optimal (expect-accepted actual (solution-objective expected)))
        (:feasible (expect-accepted actual nil))))
    actual))

(defun integer-knapsack-problem ()
  "Maximise 5a + 4b + 3c over Booleans on weight: 2a + 3b + c <= 5: 9 at
(1 1 0). The relaxation is 32/3 at (1 2/3 1)."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
                :constraints '((:constraint weight (<= (+ (* 2 a) (* 3 b) c) 5)))
                :objective '(:maximize (+ (* 5 a) (* 4 b) (* 3 c)))))

(defun integer-third-problem ()
  "Maximise n + y on tie: 3y = n, s: 2n <= 3, n an integer in [0, 2], y
free: 4/3 at (1 1/3)."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 2) y)
                :constraints '((:constraint tie (= (* 3 y) n))
                               (:constraint s (<= (* 2 n) 3)))
                :objective '(:maximize (+ n y))))

(defun integer-odd-problem ()
  "odd: 2x = 1 with x an integer in [0, 3]: no integer point."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 3))
                :constraints '((:constraint odd (= (* 2 x) 1)))))

(defun integer-open-problem ()
  "Maximise n + y on r: y - n >= 1/2, n an integer in [0, 2], y >= 0:
unbounded."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 2) (y :lower 0))
                :constraints '((:constraint r (>= (- y n) 1/2)))
                :objective '(:maximize (+ n y))))

(deftest integer-optima-of-fixed-problems-are-accepted
  (with-integer-backend
    (expect-integer-acceptance (integer-knapsack-problem))
    (expect-integer-acceptance (integer-third-problem))))

(deftest integer-answers-without-values-are-not-accepted
  (with-integer-backend
    (loop for (problem status) in (list (list (integer-odd-problem) :infeasible)
                                        (list (integer-open-problem) :unbounded))
          do (let ((solution (expect-integer-acceptance problem)))
               (ok (eq (solution-status solution) status))
               (ok (null (judgement-accepted-p (judge solution :facts *suite-facts*))))))))

(deftest an-answer-far-from-an-integer-is-not-accepted
  ;; The suite's own teeth, whatever the backend: the relaxation's optimum
  ;; of the knapsack, claimed as the answer with the suite's accuracy, is
  ;; inside every row and outside the integers; the integer optimum with a
  ;; noise inside that accuracy is accepted.
  (let ((problem (integer-knapsack-problem)))
    (let ((judgement (judge (make-solution problem :optimal
                                           :values '((a . 1) (b . 2/3) (c . 1))
                                           :exact-p nil :accuracy 1/1000)
                            :facts *suite-facts*)))
      (ok (null (judgement-accepted-p judgement)))
      (ok (equal (judgement-query judgement '(:outside :integrality ?x))
                 '(((?x . b))))))
    (expect-accepted (make-solution problem :optimal
                                    :values '((a . 10001/10000) (b . 9999/10000)
                                              (c . 1/10000))
                                    :exact-p nil :accuracy 1/1000)
                     9)
    ;; an answer that is not proven is an answer: accepted on what it shows
    (expect-accepted (make-solution problem :feasible
                                    :values '((a . 1) (b . 0) (c . 1))
                                    :bound 32/3)
                     nil)))

(deftest-parametrize generated-integer-problems-are-accepted
    ((seed) :rows (loop for seed from 0 below 40 collect (list seed)))
  (with-integer-backend
    (expect-integer-acceptance (random-integer-problem seed))))

(deftest-parametrize generated-pure-integer-problems-are-accepted
    ((seed) :rows (loop for seed from 100 below 130 collect (list seed)))
  (with-integer-backend
    (expect-integer-acceptance (random-integer-problem seed :variables 4 :reals 0))))
