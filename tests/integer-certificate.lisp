(in-package #:optimize-protocol/tests)

;;; 0.5.0, CHECK-CERTIFICATE: the claim (:feasible :values ...), accepted
;;; for any problem, and the reason :NOT-INTEGRAL; the claims of 0.1.0 on a
;;; problem with integer variables, checked on the relaxation and on the
;;; integers. Certificates written by hand: for each reason one that fails
;;; for that reason alone.

;;; :feasible. ITEM-PROBLEM: Booleans a b c, weight: 2a + 3b + c <= 5.

(deftest feasibility-certificate-accepted
  (let ((problem (item-problem)))
    (ok (accepted-p problem '(:feasible :values ((a . 1) (b . 1) (c . 0)))))
    ;; not the optimum, and no claim that it is
    (ok (accepted-p problem '(:feasible :values ((a . 0) (b . 0) (c . 0)))))
    ;; in any order
    (ok (accepted-p problem '(:feasible :values ((c . 1) (a . 1) (b . 0)))))
    ;; floats are read as their exact values
    (ok (accepted-p problem '(:feasible :values ((a . 1.0) (b . 1.0d0) (c . 0)))))))

(deftest-parametrize feasibility-certificate-refused
    ((values reason)
     :rows '(;; every item: too heavy
             (((a . 1) (b . 1) (c . 1)) :infeasible-point)
             ;; outside a bound, integral
             (((a . 2) (b . 0) (c . 0)) :infeasible-point)
             (((a . 0) (b . -1) (c . 0)) :infeasible-point)
             ;; inside every row, and not an integer point
             (((a . 1/2) (b . 1) (c . 0)) :not-integral)
             (((a . 1) (b . 2/3) (c . 1)) :not-integral)
             (((a . 1) (b . 0) (c . 0.5d0)) :not-integral)
             ;; the rows come first
             (((a . 3/2) (b . 1) (c . 1)) :infeasible-point)))
  (ok (equal (verdict (item-problem) (list :feasible :values values))
             (list nil reason))))

(deftest-parametrize malformed-feasibility-certificate
    ((certificate)
     :rows (list
            '((:feasible))
            '((:feasible :values))
            '((:feasible :points ((a . 1) (b . 1) (c . 0))))
            ;; :values names every variable once
            '((:feasible :values ((a . 1) (b . 1))))
            '((:feasible :values ((a . 1) (b . 1) (c . 0) (d . 0))))
            '((:feasible :values ((a . 1) (a . 1) (b . 1) (c . 0))))
            '((:feasible :values ()))
            ;; numbers, in an alist
            '((:feasible :values ((a . one) (b . 1) (c . 0))))
            '((:feasible :values (a b c)))
            '((:feasible :values 1))))
  (ok (equal (verdict (item-problem) certificate) '(nil :malformed))))

(deftest a-feasibility-certificate-of-any-problem
  ;; only the required rows, the bounds and integrality are read: it proves
  ;; that the point is one of the problem, and nothing about the objective
  (let ((real (production-problem)))
    (ok (accepted-p real '(:feasible :values ((x . 3) (y . 1)))))
    (ok (accepted-p real '(:feasible :values ((x . 0) (y . 0)))))
    (ok (eq (refused-for real '(:feasible :values ((x . 4) (y . 1)))) :infeasible-point)))
  ;; strengths and a :lex objective
  (let ((soft (make-problem :variables '((n :kind :integer :lower 0 :upper 5) x)
                            :constraints '((:constraint cap (<= (+ n x) 4))
                                           (:constraint want (= n 9) :strength :strong))
                            :objective '(:lex (:maximize n) (:minimize x)))))
    (ok (accepted-p soft '(:feasible :values ((n . 2) (x . 1/2)))))
    (ok (eq (refused-for soft '(:feasible :values ((n . 2) (x . 5/2)))) :infeasible-point))
    (ok (eq (refused-for soft '(:feasible :values ((n . 5/2) (x . 0)))) :not-integral))
    ;; the other claims are still not checked for such a problem
    (ok (eq (refused-for soft '(:optimal :values ((n . 4) (x . 0)) :duals ())) :unsupported)))
  ;; a quadratic objective, convex or not
  (let ((curved (make-problem :variables '((n :kind :integer :lower 0 :upper 5) (y :lower 0))
                              :constraints '((:constraint cap (<= (+ n y) 4)))
                              :objective '(:minimize (* n y)))))
    (ok (accepted-p curved '(:feasible :values ((n . 3) (y . 1/3)))))
    (ok (eq (refused-for curved '(:feasible :values ((n . 1/3) (y . 3)))) :not-integral))))

;;; :optimal on a problem with integer variables: the checks of the
;;; relaxation, and an integral point. WHOLE-PROBLEM: 11 at (3 1), duals c 2,
;;; d 1.

(deftest optimal-certificate-of-an-integer-problem
  (let ((problem (whole-problem)))
    (ok (accepted-p problem '(:optimal :values ((x . 3) (y . 1)) :duals ((c . 2) (d . 1)))))
    ;; each reason of the relaxation, as before
    (ok (eq (refused-for problem '(:optimal :values ((x . 4) (y . 1)) :duals ((c . 2) (d . 1))))
            :infeasible-point))
    (ok (eq (refused-for problem '(:optimal :values ((x . 3) (y . 1)) :duals ((c . -2) (d . 5))))
            :dual-sign))
    (ok (eq (refused-for problem '(:optimal :values ((x . 3) (y . 1)) :duals ((c . 2) (d . 2))))
            :stationarity))
    (ok (eq (refused-for problem '(:optimal :values ((x . 2) (y . 2)) :duals ((c . 2) (d . 1))))
            :duality-gap))
    ;; a point of the relaxation that is not an integer point: right after
    ;; the rows, before the duals are looked at
    (ok (eq (refused-for problem '(:optimal :values ((x . 5/2) (y . 3/2)) :duals ((c . 2) (d . 1))))
            :not-integral))
    (ok (eq (refused-for problem '(:optimal :values ((x . 5/2) (y . 3/2)) :duals ((c . -2))))
            :not-integral))
    (ok (eq (refused-for problem '(:optimal :values ((x . 7/2) (y . 3/2)) :duals ((c . 2) (d . 1))))
            :infeasible-point))))

(deftest the-optimum-of-the-relaxation-is-not-an-integer-optimum
  ;; ITEM-PROBLEM: (1 2/3 1) with these duals is the optimum of the
  ;; relaxation, 32/3. Every check of 0.1.0 passes; the point is not integral.
  (let ((problem (item-problem))
        (duals '((weight . 4/3) ((:upper a) . 7/3) ((:upper c) . 5/3))))
    (ok (eq (refused-for problem `(:optimal :values ((a . 1) (b . 2/3) (c . 1)) :duals ,duals))
            :not-integral))
    ;; and the integer optimum is not the relaxation's: its duals leave a gap
    (ok (eq (refused-for problem `(:optimal :values ((a . 1) (b . 1) (c . 0)) :duals ,duals))
            :duality-gap))
    ;; what holds for it is the :FEASIBLE claim
    (ok (accepted-p problem '(:feasible :values ((a . 1) (b . 1) (c . 0)))))))

;;; :infeasible and :unbounded on a problem with integer variables

(deftest infeasibility-certificate-of-an-integer-problem
  ;; Farkas on the relaxation proves it for the integers too
  (let ((problem (make-problem :variables '((x :kind :integer))
                               :constraints '((:constraint lo (>= x 5))
                                              (:constraint hi (<= x 3))))))
    (ok (accepted-p problem '(:infeasible :multipliers ((lo . -1) (hi . 1)))))
    (ok (eq (refused-for problem '(:infeasible :multipliers ((lo . 1) (hi . 1)))) :dual-sign))
    (ok (eq (refused-for problem '(:infeasible :multipliers ((hi . 1))))
            :not-a-contradiction)))
  ;; no integer point, and a feasible relaxation: no multipliers say so
  (let ((problem (make-problem :variables '((x :kind :integer :lower 0 :upper 3))
                               :constraints '((:constraint odd (= (* 2 x) 1))))))
    (ok (eq (refused-for problem '(:infeasible :multipliers ((odd . 1)))) :not-a-contradiction))
    (ok (eq (refused-for problem '(:infeasible :multipliers ())) :not-a-contradiction))))

(deftest unboundedness-certificate-of-an-integer-problem
  ;; maximise n + y on r: y - n >= 1/2, n an integer >= 0, y >= 0
  (let ((problem (make-problem :variables '((n :kind :integer :lower 0) (y :lower 0))
                               :constraints '((:constraint r (>= (- y n) 1/2)))
                               :objective '(:maximize (+ n y)))))
    (ok (accepted-p problem '(:unbounded :values ((n . 0) (y . 1/2)) :ray ((y . 1)))))
    (ok (accepted-p problem '(:unbounded :values ((n . 2) (y . 3)) :ray ((n . 1) (y . 1)))))
    ;; a ray need not be integral: a rational one scales to one that is
    (ok (accepted-p problem '(:unbounded :values ((n . 0) (y . 1/2)) :ray ((n . 1/3) (y . 1/2)))))
    ;; the point must be an integer point: right after the rows
    (ok (eq (refused-for problem '(:unbounded :values ((n . 1/2) (y . 1)) :ray ((y . 1))))
            :not-integral))
    (ok (eq (refused-for problem '(:unbounded :values ((n . 1/2) (y . 1)) :ray ((y . -1))))
            :not-integral))
    (ok (eq (refused-for problem '(:unbounded :values ((n . 1) (y . 1)) :ray ((y . 1))))
            :infeasible-point))
    (ok (eq (refused-for problem '(:unbounded :values ((n . 0) (y . 1/2)) :ray ((n . 1))))
            :not-a-ray))
    (ok (eq (refused-for problem '(:unbounded :values ((n . 0) (y . 1/2)) :ray ()))
            :not-improving))))
