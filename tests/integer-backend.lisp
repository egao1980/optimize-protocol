(in-package #:optimize-protocol/tests)

;;; 0.5.0: the reference backend with integer variables, and stand-ins for
;;; a float backend that declares :INTEGER, for the integer part of the
;;; accepted suite. One returns integers with a noise inside its accuracy
;;; and must pass; one is 2/5 off on an integer variable and must fail.

(defclass noisy-integer-backend (noisy-backend)
  ()
  (:documentation "A NOISY-BACKEND that declares :INTEGER: the reference
backend's answer, every value moved by the noise, integers too."))

(defmethod backend-capabilities ((backend noisy-integer-backend))
  '(:linear :quadratic :integer))

(defclass off-integer-backend (noisy-integer-backend)
  ()
  (:documentation "As its parent, and the first integer variable of an
:OPTIMAL answer is 2/5 further off: 2.4 for 2."))

(defmethod backend-solve ((backend off-integer-backend) problem &key budget)
  (declare (ignore budget))
  (let* ((solution (call-next-method))
         (name (first (problem-integer-variables problem))))
    (if (and name (eq (solution-status solution) :optimal))
        (make-solution problem :optimal
                               :values (loop for (variable . value) in (solution-values solution)
                                             collect (cons variable
                                                           (if (eq variable name)
                                                               (+ value 2/5)
                                                               value)))
                               :exact-p nil
                               :accuracy (solution-accuracy solution))
        solution)))

(defun honest-integer-backend ()
  "Noise 1/10000000 under a stated accuracy of 1/1000000."
  (make-instance 'noisy-integer-backend :noise 1/10000000 :accuracy 1/1000000))

(defun off-integer-backend ()
  "The honest one, with one integer variable 2/5 off."
  (make-instance 'off-integer-backend :noise 1/10000000 :accuracy 1/1000000))

(deftest the-reference-backend-takes-integer-variables
  (let ((backend (make-instance 'reference-backend)))
    (ok (equal (backend-capabilities backend)
               '(:linear :quadratic :integer :exact :duals :certificate)))
    ;; found by enumeration: no duals, the :FEASIBLE certificate
    (let ((solution (solve (item-problem) :backend backend)))
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) '((a . 1) (b . 1) (c . 0))))
      (ok (null (solution-duals solution)))
      (ok (equal (solution-certificate solution)
                 '(:feasible :values ((a . 1) (b . 1) (c . 0)))))
      (ok (eql (solution-bound solution) 9)))
    ;; found at the root: the relaxation's optimum is integral
    (let ((solution (solve (whole-problem) :backend backend)))
      (ok (equal (solution-values solution) '((x . 3) (y . 1))))
      (ok (equal (solution-duals solution) '((c . 2) (d . 1))))
      (ok (equal (solution-certificate solution)
                 '(:optimal :values ((x . 3) (y . 1)) :duals ((c . 2) (d . 1))))))
    ;; it enumerates: every integer variable needs both bounds
    (ok (signals (setf *sink* (solve (make-problem :variables '((n :kind :integer :lower 0))
                                                   :objective '(:minimize n))
                                     :backend backend))
                 'optimize-error))))

(deftest the-reference-backend-under-a-budget
  ;; one budget over the root and the enumeration; an incumbent is :FEASIBLE
  ;; with the root's bound, none is :BUDGET
  (let* ((backend (make-instance 'reference-backend))
         (problem (item-problem))
         (statuses (loop for budget from 0 to 1000
                                            collect (let ((solution (solve problem :backend backend
                                                                                   :budget budget)))
                                                      (case (solution-status solution)
                                                        (:feasible
                                                         (ok (eq t (check-certificate
                                                                    problem (solution-certificate solution))))
                                                         (ok (<= (solution-objective solution) 9))
                                                         (ok (eql (solution-bound solution) 32/3)))
                                                        (:budget
                                                         (ok (null (solution-values solution)))
                                                         (ok (member (solution-bound solution) '(nil 32/3))))
                                                        (:optimal
                                                         (ok (eql (solution-objective solution) 9))))
                                                      (solution-status solution)))))
    (ok (eq (first statuses) :budget))
    (ok (member :feasible statuses))
    (ok (eq (first (last statuses)) :optimal))
    (ok (equal statuses
               (sort (copy-list statuses) #'<
                     :key (lambda (status) (position status '(:budget :feasible :optimal))))))))

(deftest the-integer-stand-ins-answer-inexactly
  (let* ((problem (whole-problem))
         (honest (solve problem :backend (honest-integer-backend)))
         (off (solve problem :backend (off-integer-backend))))
    (ok (member :integer (backend-capabilities (honest-integer-backend))))
    (ok (not (member :exact (backend-capabilities (honest-integer-backend)))))
    ;; x = 3 moved up by 3/10000000, y = 1 moved down by 1/10000000
    (ok (equal (solution-values honest) '((x . 30000003/10000000) (y . 9999999/10000000))))
    (ok (not (solution-exact-p honest)))
    (ok (eql (solution-accuracy honest) 1/1000000))
    (ok (eq t (judgement-accepted-p (judge honest))))
    ;; and 2/5 more on x
    (ok (equal (solution-values off) '((x . 34000003/10000000) (y . 9999999/10000000))))
    (let ((judgement (judge off)))
      (ok (null (judgement-accepted-p judgement)))
      (ok (member '(:integrality x) (outside-of judgement) :test #'equal)))))
