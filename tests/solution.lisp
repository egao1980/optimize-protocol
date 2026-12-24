(in-package #:optimize-protocol/tests)

;;; make-solution: normalisation, the objective, the certificate; and the
;;; solution readers.

(defun production-problem (&key (objective '(:maximize (+ (* 3 x) (* 2 y)))))
  "Maximise 3x + 2y on c1: x + y <= 4, c2: x + 3y <= 9, c3: x <= 3 and
x, y >= 0. The optimum is 11 at (3 1), with duals 2 on c1 and 1 on c3:
2 (1 1) + 1 (1 0) = (3 2) and 2 * 4 + 1 * 3 = 11."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint c1 (<= (+ x y) 4))
                               (:constraint c2 (<= (+ x (* 3 y)) 9))
                               (:constraint c3 (<= x 3)))
                :objective objective))

(defun conflict-problem ()
  "lo: x >= 5 and hi: x <= 3 cannot both hold; other: y <= 10."
  (make-problem :variables '(x y)
                :constraints '((:constraint lo (>= x 5))
                               (:constraint hi (<= x 3))
                               (:constraint other (<= y 10)))))

(defun open-problem (&key (objective '(:maximize (+ x y))))
  "Maximise x + y on r: x - y <= 1, x, y >= 0: unbounded along (1 1)."
  (make-problem :variables '((x :lower 0) (y :lower 0))
                :constraints '((:constraint r (<= (- x y) 1)))
                :objective objective))

(deftest optimal-solution-is-normalised
  (let* ((problem (production-problem))
         ;; values out of declaration order; duals out of row order, with a zero
         (solution (make-solution problem :optimal
                                  :values '((y . 1) (x . 3))
                                  :duals '((c3 . 1) (c2 . 0) (c1 . 2)))))
    (ok (eq (solution-problem solution) problem))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 3) (y . 1))))
    (ok (equal (solution-duals solution) '((c1 . 2) (c3 . 1))))
    ;; computed by make-solution: 3 * 3 + 2 * 1
    (ok (eql (solution-objective solution) 11))
    (ok (equal (solution-certificate solution)
               '(:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 2) (c3 . 1)))))
    (ok (solution-exact-p solution))))

(deftest solution-value-reader
  (let ((solution (make-solution (production-problem) :optimal
                                 :values '((x . 3) (y . 1)))))
    (ok (equal (values-of (lambda () (solution-value solution 'x))) '(3 t)))
    (ok (equal (values-of (lambda () (solution-value solution 'y))) '(1 t)))
    (ok (equal (values-of (lambda () (solution-value solution 'z))) '(nil nil))))
  ;; a value of zero is a value
  (let ((solution (make-solution (production-problem) :optimal
                                 :values '((x . 0) (y . 0)))))
    (ok (equal (solution-values solution) '((x . 0) (y . 0))))
    (ok (equal (values-of (lambda () (solution-value solution 'x))) '(0 t)))
    (ok (eql (solution-objective solution) 0))))

(deftest objective-includes-the-constant
  ;; 3 * 3 + 2 * 1 + 5
  (ok (eql (solution-objective
            (make-solution (production-problem
                            :objective '(:maximize (+ (* 3 x) (* 2 y) 5)))
                           :optimal :values '((x . 3) (y . 1))))
           16))
  ;; rationals stay exact: 3/2 + 2/3
  (ok (eql (solution-objective
            (make-solution (production-problem :objective '(:minimize (+ x y)))
                           :optimal :values '((x . 3/2) (y . 2/3))))
           13/6))
  ;; no objective, no objective value
  (ok (null (solution-objective
             (make-solution (production-problem :objective nil)
                            :optimal :values '((x . 3) (y . 1)))))))

(deftest optimal-certificate-needs-duals
  (let ((problem (production-problem)))
    ;; :duals not supplied: no certificate, no duals
    (let ((solution (make-solution problem :optimal :values '((x . 3) (y . 1)))))
      (ok (null (solution-certificate solution)))
      (ok (null (solution-duals solution)))
      (ok (equal (solution-values solution) '((x . 3) (y . 1)))))
    ;; :duals supplied as NIL: every dual is zero, and that is a certificate
    (let ((solution (make-solution problem :optimal :values '((x . 3) (y . 1)) :duals '())))
      (ok (equal (solution-certificate solution)
                 '(:optimal :values ((x . 3) (y . 1)) :duals ())))
      (ok (null (solution-duals solution))))))

(deftest duals-of-bounds-come-after-the-constraints
  (let ((solution (make-solution (production-problem) :optimal
                                 :values '((x . 0) (y . 0))
                                 :duals (list (cons (list :lower 'y) 2)
                                              (cons 'c2 -1)
                                              (cons (list :lower 'x) 3)
                                              (cons 'c1 0)))))
    (ok (equal (solution-duals solution)
               '((c2 . -1) ((:lower x) . 3) ((:lower y) . 2))))))

(deftest optimal-needs-every-value
  (ok (signals (make-solution (production-problem) :optimal :values '((x . 3)))
               'optimize-error))
  (ok (signals (make-solution (production-problem) :optimal) 'optimize-error))
  (ok (signals (make-solution (production-problem) :optimal :duals '((c1 . 2)))
               'optimize-error)))

(deftest make-solution-does-not-check-the-answer
  ;; an infeasible point with meaningless duals is still a solution object;
  ;; CHECK-CERTIFICATE is what refuses it
  (let* ((problem (production-problem))
         (solution (make-solution problem :optimal
                                  :values '((x . 100) (y . 100))
                                  :duals '((c2 . -7)))))
    (ok (eql (solution-objective solution) 500))
    (ok (equal (solution-certificate solution)
               '(:optimal :values ((x . 100) (y . 100)) :duals ((c2 . -7)))))
    (ng (check-certificate problem (solution-certificate solution)))))

(deftest infeasible-solution
  (let* ((problem (conflict-problem))
         (solution (make-solution problem :infeasible
                                  :multipliers '((hi . 1) (other . 0) (lo . -1)))))
    (ok (eq (solution-status solution) :infeasible))
    (ok (equal (solution-certificate solution)
               '(:infeasible :multipliers ((lo . -1) (hi . 1)))))
    (ok (null (solution-values solution)))
    (ok (null (solution-objective solution)))
    (ok (null (solution-duals solution)))
    (ok (equal (values-of (lambda () (solution-value solution 'x))) '(nil nil))))
  ;; no multipliers supplied: no certificate
  (ok (null (solution-certificate (make-solution (conflict-problem) :infeasible)))))

(deftest unbounded-solution
  (let* ((problem (open-problem))
         (solution (make-solution problem :unbounded
                                  :values '((y . 0) (x . 1/2))
                                  :ray '((y . 1) (x . 1)))))
    (ok (eq (solution-status solution) :unbounded))
    (ok (equal (solution-certificate solution)
               '(:unbounded :values ((x . 1/2) (y . 0)) :ray ((x . 1) (y . 1)))))
    ;; the point is in the certificate only: values are for :OPTIMAL
    (ok (null (solution-values solution)))
    (ok (equal (values-of (lambda () (solution-value solution 'x))) '(nil nil)))
    (ok (null (solution-objective solution)))
    (ok (null (solution-duals solution))))
  ;; zeros are dropped from the ray, never from the values
  (ok (equal (solution-certificate
              (make-solution (open-problem) :unbounded
                             :values '((x . 0) (y . 0))
                             :ray '((x . 0) (y . 1))))
             '(:unbounded :values ((x . 0) (y . 0)) :ray ((y . 1)))))
  ;; it takes both a point and a ray
  (ok (null (solution-certificate
             (make-solution (open-problem) :unbounded :values '((x . 0) (y . 0))))))
  (ok (null (solution-certificate
             (make-solution (open-problem) :unbounded :ray '((x . 1) (y . 1))))))
  (ok (null (solution-certificate (make-solution (open-problem) :unbounded)))))

(deftest budget-solution
  (let* ((problem (production-problem))
         (solution (make-solution problem :budget)))
    (ok (eq (solution-status solution) :budget))
    (ok (eq (solution-problem solution) problem))
    (ok (null (solution-values solution)))
    (ok (null (solution-objective solution)))
    (ok (null (solution-duals solution)))
    (ok (null (solution-certificate solution)))))

(deftest exactness-is-the-backend-s-word
  (ok (solution-exact-p (make-solution (production-problem) :budget)))
  (ok (null (solution-exact-p
             (make-solution (production-problem) :optimal
                            :values '((x . 3) (y . 1)) :exact-p nil))))
  (ok (solution-exact-p
       (make-solution (production-problem) :optimal
                      :values '((x . 3) (y . 1)) :exact-p t))))

(deftest make-solution-certificates-are-accepted
  ;; what make-solution builds from a right answer, CHECK-CERTIFICATE accepts
  (let ((problem (production-problem)))
    (ok (eq t (check-certificate
               problem
               (solution-certificate
                (make-solution problem :optimal
                               :values '((x . 3) (y . 1))
                               :duals '((c1 . 2) (c3 . 1))))))))
  (let ((problem (conflict-problem)))
    (ok (eq t (check-certificate
               problem
               (solution-certificate
                (make-solution problem :infeasible
                               :multipliers '((lo . -1) (hi . 1))))))))
  (let ((problem (open-problem)))
    (ok (eq t (check-certificate
               problem
               (solution-certificate
                (make-solution problem :unbounded
                               :values '((x . 0) (y . 0))
                               :ray '((x . 1) (y . 1)))))))))
