(in-package #:optimize-protocol/tests)

;;; 0.5.0, the solution: the status :FEASIBLE (values that hold, not proven
;;; best), the bound and the gap, and the certificates MAKE-SOLUTION builds
;;; for answers to problems with integer variables.

(defun item-problem (&key (objective '(:maximize (+ (* 5 a) (* 4 b) (* 3 c)))))
  "Maximise 5a + 4b + 3c over Booleans on weight: 2a + 3b + c <= 5: 9 at
(1 1 0). The relaxation is 32/3 at (1 2/3 1), its duals 4/3 on weight, 7/3
on (:upper a) and 5/3 on (:upper c)."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean))
                :constraints '((:constraint weight (<= (+ (* 2 a) (* 3 b) c) 5)))
                :objective objective))

(defun whole-problem (&key (objective '(:maximize (+ (* 3 x) (* 2 y)))) constraints)
  "Maximise 3x + 2y over integers in [0, 5] on c: x + y <= 4, d: x <= 3: 11
at (3 1), which is the relaxation's optimum too, with the duals 2 on c and
1 on d."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 5)
                             (y :kind :integer :lower 0 :upper 5))
                :constraints (append '((:constraint c (<= (+ x y) 4))
                                       (:constraint d (<= x 3)))
                                     constraints)
                :objective objective))

(deftest a-feasible-solution-has-values
  (let* ((problem (item-problem))
         (solution (make-solution problem :feasible
                                          :values '((c . 1) (a . 1) (b . 0))
                                          :bound 32/3)))
    (ok (eq (solution-status solution) :feasible))
    (ok (eq (solution-problem solution) problem))
    ;; as an :OPTIMAL answer: values in declaration order, the objective
    (ok (equal (solution-values solution) '((a . 1) (b . 0) (c . 1))))
    (ok (equal (values-of (lambda () (solution-value solution 'c))) '(1 t)))
    (ok (equal (values-of (lambda () (solution-value solution 'nope))) '(nil nil)))
    (ok (eql (solution-objective solution) 8))
    (ok (null (solution-violations solution)))
    (ok (solution-exact-p solution))
    (ok (eql (solution-accuracy solution) 0))
    ;; not proven: no duals, and the certificate says what can be checked
    (ok (null (solution-duals solution)))
    (ok (equal (solution-certificate solution)
               '(:feasible :values ((a . 1) (b . 0) (c . 1)))))
    (ok (eq t (check-certificate problem (solution-certificate solution))))
    ;; the bound, and how far the answer is from it
    (ok (eql (solution-bound solution) 32/3))
    (ok (eql (solution-gap solution) 8/3))))

(deftest a-feasible-solution-takes-no-duals
  (let ((solution (make-solution (item-problem) :feasible
                                                :values '((a . 1) (b . 0) (c . 1))
                                                :duals '((weight . 1))
                                                :multipliers '((weight . 1))
                                                :ray '((a . 1)))))
    (ok (null (solution-duals solution)))
    (ok (equal (solution-certificate solution)
               '(:feasible :values ((a . 1) (b . 0) (c . 1)))))
    (ok (null (solution-bound solution)))
    (ok (null (solution-gap solution)))))

(deftest a-feasible-solution-needs-every-value
  (ok (signals (setf *sink* (make-solution (item-problem) :feasible :values '((a . 1) (b . 0))))
               'optimize-error))
  (ok (signals (setf *sink* (make-solution (item-problem) :feasible))
               'optimize-error))
  (ok (signals (setf *sink* (make-solution (item-problem) :feasible
                                           :values '((a . 1) (b . 0) (c . 1) (d . 0))))
               'optimize-error)))

(deftest make-solution-does-not-check-a-feasible-answer
  ;; too heavy, and half an item: CHECK-CERTIFICATE says so, not MAKE-SOLUTION
  (let* ((problem (item-problem))
         (heavy (make-solution problem :feasible :values '((a . 1) (b . 1) (c . 1))))
         (half (make-solution problem :feasible :values '((a . 1/2) (b . 1) (c . 0)))))
    (ok (eql (solution-objective heavy) 12))
    (ok (equal (values-of (lambda () (check-certificate problem (solution-certificate heavy))))
               '(nil :infeasible-point)))
    (ok (eql (solution-objective half) 13/2))
    (ok (equal (values-of (lambda () (check-certificate problem (solution-certificate half))))
               '(nil :not-integral)))))

(deftest a-feasible-solution-of-any-problem
  ;; real variables, strengths, a :lex objective, an inexact backend
  (let* ((problem (make-problem :variables '(x (y :lower 0))
                                :constraints '((:constraint cap (<= (+ x y) 4))
                                               (:constraint want (= x 3) :strength :weak))
                                :objective '(:lex (:maximize y) (:minimize x))))
         (solution (make-solution problem :feasible :values '((x . 1.5d0) (y . 2))
                                                    :exact-p nil :accuracy 1/100 :bound 7)))
    (ok (eq (solution-status solution) :feasible))
    (ok (equal (solution-values solution) '((x . 1.5d0) (y . 2))))
    (ok (equal (solution-objective solution) '(2 1.5d0)))
    (ok (equal (solution-violations solution) '((want . 1.5d0))))
    (ok (not (solution-exact-p solution)))
    (ok (eql (solution-accuracy solution) 1/100))
    (ok (equal (solution-certificate solution) '(:feasible :values ((x . 1.5d0) (y . 2)))))
    (ok (eq t (check-certificate problem (solution-certificate solution))))
    ;; no single objective: no bound, whatever was given
    (ok (null (solution-bound solution)))
    (ok (null (solution-gap solution)))))

(deftest-parametrize the-bound-and-the-gap
    ((status keys bound gap)
     :rows '(;; proven: the bound of an :OPTIMAL answer is its objective
             (:optimal (:values ((a . 1) (b . 1) (c . 0))) 9 0)
             (:optimal (:values ((a . 1) (b . 1) (c . 0)) :duals ()) 9 0)
             ;; unless the backend states one
             (:optimal (:values ((a . 1) (b . 1) (c . 0)) :bound 10) 10 1)
             ;; not proven: only what the backend states
             (:feasible (:values ((a . 1) (b . 0) (c . 1))) nil nil)
             (:feasible (:values ((a . 1) (b . 0) (c . 1)) :bound 32/3) 32/3 8/3)
             (:feasible (:values ((a . 1) (b . 1) (c . 0)) :bound 9) 9 0)
             ;; a float is read as its exact value
             (:feasible (:values ((a . 1) (b . 0) (c . 1)) :bound 10.5d0) 21/2 5/2)
             ;; any status may carry a bound; without an objective value, no gap
             (:budget () nil nil)
             (:budget (:bound 32/3) 32/3 nil)
             (:infeasible (:bound 3) 3 nil)
             (:infeasible () nil nil)
             (:unbounded (:values ((a . 0) (b . 0) (c . 0)) :ray ((a . 1)) :bound 0) 0 nil)))
  (let ((solution (apply #'make-solution (item-problem) status keys)))
    (ok (eq (solution-status solution) status))
    (ok (eql (solution-bound solution) bound))
    (ok (eql (solution-gap solution) gap))))

(deftest the-gap-is-a-distance
  ;; under :minimize the bound is below the objective
  (let ((solution (make-solution (item-problem :objective '(:minimize (- (+ a b c) 1/2)))
                                 :feasible :values '((a . 1) (b . 0) (c . 1)) :bound -1/2)))
    (ok (eql (solution-objective solution) 3/2))
    (ok (eql (solution-bound solution) -1/2))
    (ok (eql (solution-gap solution) 2)))
  ;; a bound on the wrong side is the backend's word, not checked
  (let ((solution (make-solution (item-problem) :feasible
                                                :values '((a . 1) (b . 1) (c . 0)) :bound 7)))
    (ok (eql (solution-gap solution) 2))))

(deftest-parametrize problems-without-one-objective-have-no-bound
    ((keys)
     :rows '(;; no objective
             ((:variables ((n :kind :integer :lower 0 :upper 3))))
             ;; a :lex objective
             ((:variables ((n :kind :integer :lower 0 :upper 3))
               :objective (:lex (:maximize n) (:minimize n))))
             ;; soft rows
             ((:variables ((n :kind :integer :lower 0 :upper 3))
               :constraints ((:constraint want (= n 2) :strength :weak))
               :objective (:maximize n)))))
  (let ((problem (apply #'make-problem keys)))
    (dolist (status '(:optimal :feasible))
      (ok (null (solution-bound (make-solution problem status :values '((n . 2))))))
      (ok (null (solution-bound (make-solution problem status :values '((n . 2)) :bound 3))))
      (ok (null (solution-gap (make-solution problem status :values '((n . 2)) :bound 3)))))
    (ok (null (solution-bound (make-solution problem :budget :bound 3))))))

(deftest the-bound-of-a-problem-of-real-variables
  ;; 0.4.0 answers gain the reader: proven, so the bound is the objective
  (let ((solution (make-solution (production-problem) :optimal
                                                      :values '((x . 3) (y . 1))
                                                      :duals '((c1 . 2) (c3 . 1)))))
    (ok (eql (solution-bound solution) 11))
    (ok (eql (solution-gap solution) 0)))
  (ok (null (solution-bound (make-solution (production-problem) :infeasible))))
  (ok (null (solution-gap (make-solution (production-problem) :budget)))))

(deftest-parametrize the-bound-is-a-real-number
    ((bound)
     :rows (list '("3") '(:none) '(#c(1 1)) '((3))))
  (ok (signals (setf *sink* (make-solution (item-problem) :feasible
                                           :values '((a . 1) (b . 0) (c . 1)) :bound bound))
               'type-error)))

(deftest-parametrize a-status-is-one-of-five
    ((status)
     :rows '((:proven) (:local-optimum) (nil) (feasible)))
  (ok (signals (setf *sink* (make-solution (item-problem) status
                                           :values '((a . 1) (b . 0) (c . 1))))
               'type-error)))

;;; The certificate of an answer to a problem with integer variables

(deftest an-integer-optimum-with-duals-has-the-optimal-certificate
  ;; found at the root: the relaxation's optimum is integral
  (let* ((problem (whole-problem))
         (solution (make-solution problem :optimal :values '((x . 3) (y . 1))
                                                   :duals '((d . 1) (c . 2)))))
    (ok (equal (solution-duals solution) '((c . 2) (d . 1))))
    (ok (equal (solution-certificate solution)
               '(:optimal :values ((x . 3) (y . 1)) :duals ((c . 2) (d . 1)))))
    (ok (eq t (check-certificate problem (solution-certificate solution)))))
  ;; :duals supplied, NIL included
  (let ((solution (make-solution (make-problem :variables '((n :kind :integer :lower 0 :upper 3)))
                                 :optimal :values '((n . 2)) :duals '())))
    (ok (equal (solution-certificate solution) '(:optimal :values ((n . 2)) :duals ())))))

(deftest an-integer-optimum-without-duals-has-the-feasible-certificate
  ;; proven by search: what can be checked is the point
  (let* ((problem (item-problem))
         (solution (make-solution problem :optimal :values '((a . 1) (b . 1) (c . 0)))))
    (ok (eq (solution-status solution) :optimal))
    (ok (null (solution-duals solution)))
    (ok (equal (solution-certificate solution)
               '(:feasible :values ((a . 1) (b . 1) (c . 0)))))
    (ok (eq t (check-certificate problem (solution-certificate solution)))))
  ;; a problem of real variables is as in 0.4.0: no duals, no certificate
  (ok (null (solution-certificate
             (make-solution (production-problem) :optimal :values '((x . 3) (y . 1))))))
  ;; with strengths or a :lex objective: no certificate for :OPTIMAL, as before
  (ok (null (solution-certificate
             (make-solution (whole-problem :objective '(:lex (:maximize x) (:maximize y)))
                            :optimal :values '((x . 3) (y . 1))))))
  (ok (null (solution-certificate
             (make-solution (whole-problem
                             :constraints '((:constraint want (= y 0) :strength :weak)))
                            :optimal :values '((x . 3) (y . 1)) :duals '())))))

(deftest the-other-statuses-of-an-integer-problem
  (let ((problem (whole-problem)))
    ;; Farkas, on the relaxation
    (ok (equal (solution-certificate
                (make-solution problem :infeasible :multipliers '((c . 1))))
               '(:infeasible :multipliers ((c . 1)))))
    ;; infeasible by search: nothing to show
    (ok (null (solution-certificate (make-solution problem :infeasible))))
    (ok (equal (solution-certificate
                (make-solution problem :unbounded :values '((x . 0) (y . 0)) :ray '((y . 1))))
               '(:unbounded :values ((x . 0) (y . 0)) :ray ((y . 1)))))
    (let ((solution (make-solution problem :budget :bound 11)))
      (ok (null (solution-values solution)))
      (ok (null (solution-certificate solution)))
      (ok (eql (solution-bound solution) 11)))))
