(in-package #:optimize-protocol/tests)

;;; check-certificate on certificates written by hand: for every reason in
;;; the contract's table, one certificate that is accepted and one that is
;;; refused for that reason.

(defun verdict (problem certificate)
  "What CHECK-CERTIFICATE returns, as a list: (T) or (NIL reason)."
  (values-of (lambda () (check-certificate problem certificate))))

(defun accepted-p (problem certificate)
  (eq (first (verdict problem certificate)) t))

(defun refused-for (problem certificate)
  "The reason CHECK-CERTIFICATE refuses CERTIFICATE, or :ACCEPTED."
  (destructuring-bind (accepted &optional reason) (verdict problem certificate)
    (if accepted :accepted reason)))

;;; :optimal. PRODUCTION-PROBLEM: optimum 11 at (3 1), duals c1 2, c3 1.

(deftest optimal-certificate-accepted
  (let ((problem (production-problem)))
    (ok (equal (verdict problem '(:optimal :values ((x . 3) (y . 1))
                                  :duals ((c1 . 2) (c3 . 1))))
               '(t)))
    ;; zero entries may be written out, and the order of entries is free
    (ok (accepted-p problem (list :optimal
                                  :values '((y . 1) (x . 3))
                                  :duals (list (cons 'c3 1) (cons 'c2 0) (cons 'c1 2)
                                               (cons (list :lower 'x) 0)))))
    ;; the objective's constant is on both sides
    (ok (accepted-p (production-problem :objective '(:maximize (+ (* 3 x) (* 2 y) 5)))
                    '(:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1)))))))

(deftest optimal-certificate-of-a-minimisation
  ;; minimise 2x + 3y on a: x + y >= 4, b: x + 2y >= 6, x, y >= 0: 10 at
  ;; (2 2), duals 1 and 1: (1 1) + (1 2) = (2 3), 4 + 6 = 10
  (let ((problem (make-problem :variables '((x :lower 0) (y :lower 0))
                               :constraints '((:constraint a (>= (+ x y) 4))
                                              (:constraint b (>= (+ x (* 2 y)) 6)))
                               :objective '(:minimize (+ (* 2 x) (* 3 y))))))
    (ok (accepted-p problem '(:optimal :values ((x . 2) (y . 2)) :duals ((a . 1) (b . 1)))))
    ;; under :minimize a dual on a >= row is not negative
    (ok (eq (refused-for problem '(:optimal :values ((x . 2) (y . 2))
                                   :duals ((a . 5) (b . -1))))
            :dual-sign))))

(deftest optimal-certificate-with-equalities-and-bounds
  ;; minimise 2y - x on e: x + y = 2, u: x <= 5: -11 at (5 -3), duals e 2,
  ;; u -3. An equality's dual may have either sign.
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((:constraint e (= (+ x y) 2))
                                              (:constraint u (<= x 5)))
                               :objective '(:minimize (- (* 2 y) x)))))
    (ok (accepted-p problem '(:optimal :values ((x . 5) (y . -3)) :duals ((e . 2) (u . -3))))))
  ;; maximise x - y on 1 <= x <= 4, -2 <= y <= 2: 6 at (4 -2); the duals sit
  ;; on bounds, whose ids are lists
  (let ((problem (make-problem :variables '((x :lower 1 :upper 4) (y :lower -2 :upper 2))
                               :objective '(:maximize (- x y)))))
    (ok (accepted-p problem (list :optimal :values '((x . 4) (y . -2))
                                           :duals (list (cons (list :upper 'x) 1)
                                                        (cons (list :lower 'y) -1)))))))

(deftest optimal-certificate-without-an-objective
  ;; no objective counts as minimising 0: any feasible point, zero duals
  (let ((problem (production-problem :objective nil)))
    (ok (accepted-p problem '(:optimal :values ((x . 1) (y . 2)) :duals ())))
    (ok (eq (refused-for problem '(:optimal :values ((x . 9) (y . 9)) :duals ()))
            :infeasible-point))
    (ok (eq (refused-for problem '(:optimal :values ((x . 1) (y . 2)) :duals ((c1 . -1))))
            :stationarity))))

(deftest-parametrize optimal-certificate-refused
    ((certificate reason)
     :rows '(;; (4 1) breaks c1 and c3
             ((:optimal :values ((x . 4) (y . 1)) :duals ((c1 . 2) (c3 . 1)))
              :infeasible-point)
             ;; (3 -1) breaks the bound (:lower y)
             ((:optimal :values ((x . 3) (y . -1)) :duals ((c1 . 2) (c3 . 1)))
              :infeasible-point)
             ;; under :maximize a dual on a <= row is not negative
             ((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c2 . -1) (c3 . 1)))
              :dual-sign)
             ;; and on a >= row, here a lower bound, not positive
             ((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1) ((:lower y) . 1)))
              :dual-sign)
             ;; 2 (1 1) is not (3 2)
             ((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2)))
              :stationarity)
             ((:optimal :values ((x . 3) (y . 1)) :duals ())
              :stationarity)
             ;; (3 0) is feasible and the duals are right, but 9 is not 11
             ((:optimal :values ((x . 3) (y . 0)) :duals ((c1 . 2) (c3 . 1)))
              :duality-gap)
             ;; the reasons come in the table's order: a point that is
             ;; infeasible, with duals of the wrong sign
             ((:optimal :values ((x . 4) (y . 1)) :duals ((c2 . -1)))
              :infeasible-point)
             ;; wrong sign before wrong sum
             ((:optimal :values ((x . 3) (y . 1)) :duals ((c2 . -1)))
              :dual-sign)
             ;; wrong sum before the gap
             ((:optimal :values ((x . 3) (y . 0)) :duals ((c1 . 2)))
              :stationarity)))
  (ok (equal (verdict (production-problem) certificate) (list nil reason))))

;;; :infeasible. CONFLICT-PROBLEM: lo: x >= 5, hi: x <= 3, other: y <= 10.

(deftest infeasibility-certificate-accepted
  ;; -1 (x >= 5) + 1 (x <= 3) reads 0 <= -2
  (ok (equal (verdict (conflict-problem) '(:infeasible :multipliers ((lo . -1) (hi . 1))))
             '(t)))
  (ok (accepted-p (conflict-problem)
                  '(:infeasible :multipliers ((hi . 1/2) (other . 0) (lo . -1/2)))))
  ;; equalities take either sign: (x = 1) - (x = 2) reads 0 = -1
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint one (= x 1))
                                              (:constraint two (= x 2))))))
    (ok (accepted-p problem '(:infeasible :multipliers ((one . 1) (two . -1)))))
    (ok (eq (refused-for problem '(:infeasible :multipliers ((one . -1) (two . 1))))
            :not-a-contradiction)))
  ;; bounds: x >= 4 and x <= 1; -4 + 1 < 0
  (ok (accepted-p (make-problem :variables '((x :lower 4 :upper 1)))
                  (list :infeasible
                        :multipliers (list (cons (list :lower 'x) -1)
                                           (cons (list :upper 'x) 1)))))
  ;; a constant row that is false proves itself: 0 <= -1
  (ok (accepted-p (make-problem :variables '(x)
                                :constraints '((:constraint never (<= 1 0))))
                  '(:infeasible :multipliers ((never . 1)))))
  ;; the objective has no part in it
  (ok (accepted-p (make-problem :variables '(x)
                                :constraints '((:constraint lo (>= x 5))
                                               (:constraint hi (<= x 3)))
                                :objective '(:maximize x))
                  '(:infeasible :multipliers ((lo . -1) (hi . 1))))))

(deftest-parametrize infeasibility-certificate-refused
    ((certificate reason)
     :rows '(;; y >= 0 on <= rows, y <= 0 on >= rows
             ((:infeasible :multipliers ((lo . 1) (hi . -1))) :dual-sign)
             ((:infeasible :multipliers ((lo . -1) (hi . 1) (other . -1))) :dual-sign)
             ;; the combination keeps x
             ((:infeasible :multipliers ((hi . 1))) :not-a-contradiction)
             ((:infeasible :multipliers ((lo . -1) (hi . 2))) :not-a-contradiction)
             ;; or keeps y
             ((:infeasible :multipliers ((lo . -1) (hi . 1) (other . 1))) :not-a-contradiction)
             ;; or says nothing: 0 <= 0
             ((:infeasible :multipliers ()) :not-a-contradiction)))
  (ok (equal (verdict (conflict-problem) certificate) (list nil reason))))

(deftest infeasibility-certificate-of-a-feasible-problem
  ;; lo: x >= 3, hi: x <= 5 can hold: the combination reads 0 <= 2
  (ok (eq (refused-for (make-problem :variables '(x)
                                     :constraints '((:constraint lo (>= x 3))
                                                    (:constraint hi (<= x 5))))
                       '(:infeasible :multipliers ((lo . -1) (hi . 1))))
          :not-a-contradiction)))

;;; :unbounded. OPEN-PROBLEM: maximise x + y on r: x - y <= 1, x, y >= 0.

(deftest unboundedness-certificate-accepted
  (ok (equal (verdict (open-problem) '(:unbounded :values ((x . 0) (y . 0))
                                       :ray ((x . 1) (y . 1))))
             '(t)))
  ;; any feasible point, any improving ray; zero entries of the ray left out
  (ok (accepted-p (open-problem) '(:unbounded :values ((y . 7) (x . 3/2)) :ray ((y . 2)))))
  ;; minimise x on x <= 3, x free
  (ok (accepted-p (make-problem :variables '(x)
                                :constraints '((<= x 3))
                                :objective '(:minimize x))
                  '(:unbounded :values ((x . 0)) :ray ((x . -1)))))
  ;; an equality must be kept exactly: x = y, maximise x
  (let ((problem (make-problem :variables '(x y)
                               :constraints '((= x y))
                               :objective '(:maximize x))))
    (ok (accepted-p problem '(:unbounded :values ((x . 2) (y . 2)) :ray ((x . 1) (y . 1)))))
    (ok (eq (refused-for problem '(:unbounded :values ((x . 2) (y . 2)) :ray ((x . 1))))
            :not-a-ray))))

(deftest-parametrize unboundedness-certificate-refused
    ((certificate reason)
     :rows '(;; (5 0) breaks r
             ((:unbounded :values ((x . 5) (y . 0)) :ray ((x . 1) (y . 1))) :infeasible-point)
             ;; along (1 0) r grows: x - y <= 1 fails in the end
             ((:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1))) :not-a-ray)
             ;; along (-1 -1) the bounds fail
             ((:unbounded :values ((x . 0) (y . 0)) :ray ((x . -1) (y . -1))) :not-a-ray)
             ;; no direction at all improves nothing
             ((:unbounded :values ((x . 0) (y . 0)) :ray ()) :not-improving)
             ;; the table's order: the point before the ray
             ((:unbounded :values ((x . 5) (y . 0)) :ray ((x . 1))) :infeasible-point)))
  (ok (equal (verdict (open-problem) certificate) (list nil reason))))

(deftest unboundedness-needs-an-improving-ray
  (let ((certificate '(:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (y . 1)))))
    ;; (1 1) makes x + y larger: no good for a minimisation
    (ok (eq (refused-for (open-problem :objective '(:minimize (+ x y))) certificate)
            :not-improving))
    ;; x - y does not change along (1 1)
    (ok (eq (refused-for (open-problem :objective '(:maximize (- x y))) certificate)
            :not-improving))
    ;; never without an objective
    (ok (eq (refused-for (open-problem :objective nil) certificate)
            :not-improving))))

;;; any claim

(deftest-parametrize malformed-certificate
    ((certificate)
     :rows (list
            ;; not a certificate at all
            '(nil)
            '(42)
            '(:optimal)
            '("optimal")
            '((:budget))
            ;; :values names every variable once
            '((:optimal :values ((x . 3)) :duals ((c1 . 2) (c3 . 1))))
            '((:optimal :values ((x . 3) (y . 1) (x . 3)) :duals ((c1 . 2) (c3 . 1))))
            '((:optimal :values ((x . 3) (y . 1) (z . 0)) :duals ((c1 . 2) (c3 . 1))))
            '((:optimal :values () :duals ((c1 . 2) (c3 . 1))))
            '((:unbounded :values ((x . 0)) :ray ((x . 1) (y . 1))))
            ;; only known row ids, each once
            '((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c9 . 1))))
            '((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 1) (c1 . 1) (c3 . 1))))
            '((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1) ((:upper x) . 0))))
            '((:infeasible :multipliers ((nope . 1))))
            '((:infeasible :multipliers ((c1 . 1) (c1 . -1))))
            ;; only known variables in the ray, each once
            '((:unbounded :values ((x . 0) (y . 0)) :ray ((x . 1) (w . 1))))
            '((:unbounded :values ((x . 0) (y . 0)) :ray ((y . 1) (y . 1))))
            ;; numbers
            '((:optimal :values ((x . three) (y . 1)) :duals ((c1 . 2) (c3 . 1))))
            '((:optimal :values ((x . 3) (y . 1)) :duals ((c1 . two) (c3 . 1))))
            '((:infeasible :multipliers ((c1 . nil))))
            ;; alists
            '((:optimal :values (x y) :duals ()))
            '((:optimal :values ((x . 3) (y . 1)) :duals c1))
            '((:infeasible :multipliers 1))))
  (ok (equal (verdict (production-problem) certificate) '(nil :malformed))))

(deftest an-integer-problem-is-checked
  ;; Until 0.5.0 the checker knew problems over the reals only and answered
  ;; :UNSUPPORTED for these three. Now the claims are checked: on the
  ;; relaxation, and the point on the integers.
  (let ((problem (make-problem :variables '((x :kind :integer :lower 0))
                               :constraints '((:constraint c (<= x 3)))
                               :objective '(:maximize x))))
    ;; right for the relaxation at an integer point: a proof
    (ok (equal (verdict problem '(:optimal :values ((x . 3)) :duals ((c . 1))))
               '(t)))
    (ok (equal (verdict problem '(:optimal :values ((x . 9)) :duals ((c . 1))))
               '(nil :infeasible-point)))
    (ok (equal (verdict problem '(:infeasible :multipliers ()))
               '(nil :not-a-contradiction)))))

(deftest malformed-comes-before-the-claim
  ;; an unknown row id in a certificate whose point is infeasible too
  (ok (equal (verdict (production-problem)
                      '(:optimal :values ((x . 4) (y . 1)) :duals ((c9 . 1))))
             '(nil :malformed))))
