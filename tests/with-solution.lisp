(in-package #:optimize-protocol/tests)

;;; with-solution (0.9.0): state a problem, solve it and bind the results.
;;; Everything runs on the reference backend, which is exact.

(defmacro with-reference-backend (&body body)
  `(let ((*optimize-backend* (make-instance 'reference-backend)))
     ,@body))

(deftest with-solution-binds-the-variables-and-the-objective
  (with-reference-backend
    (with-solution (((x :lower 0) (y :lower 0) (z :lower 0)) w)
        (:constraints '((<= (+ (* 2 x) y) 8)
                        (<= (+ y z) 7))
         :objective '(:maximize (+ x (* 4 y) (* 3 z))))
      (ok (eql w 57/2))
      (ok (equal (list x y z) '(1/2 7 0))))))

(deftest with-solution-returns-the-values-of-the-body
  (with-reference-backend
    (ok (equal (multiple-value-list
                (with-solution (((x :lower 3))) (:objective '(:minimize x))
                  (values x :second)))
               '(3 :second)))))

(deftest a-bare-variable-is-free
  ;; as in MAKE-PROBLEM: no bound is assumed
  (with-reference-backend
    (with-solution ((x)) (:constraints '((>= x -5)) :objective '(:minimize x))
      (ok (eql x -5)))))

(deftest with-solution-takes-kinds
  (with-reference-backend
    (with-solution (((a :kind :boolean) (n :kind :integer :lower 0 :upper 9)) best)
        (:constraints '((<= (+ (* 3 a) (* 2 n)) 10))
         :objective '(:maximize (+ (* 5 a) (* 2 n))))
      (ok (equal (list a n best) '(1 3 11))))))

(deftest with-solution-takes-run-time-values
  ;; bounds are evaluated, and the constraints and the objective are
  ;; ordinary arguments; none of them sees the variables bound
  (with-reference-backend
    (let ((x 2) (room 7) (price 5) (backend (make-instance 'reference-backend)))
      (with-solution (((x :lower 0 :upper (* x 2)) (y :lower 0)) total)
          (:constraints `((<= (+ x y) ,room))
           :objective `(:maximize (+ (* ,price x) y))
           :backend backend)
        (ok (equal (list x y total) '(4 3 23)))))))

(deftest with-solution-uses-the-backend-it-is-given
  (let ((*optimize-backend* nil))
    (with-solution (((x :lower 1)))
        (:objective '(:minimize x) :backend (make-instance 'reference-backend))
      (ok (eql x 1)))
    (ok (signals (with-solution (((x :lower 1))) (:objective '(:minimize x)) x)
            'optimize-no-backend))))

(deftest with-solution-binds-the-solution
  (with-reference-backend
    (with-solution (((x :lower 0) (y :lower 0)) nil s)
        (:constraints '((:constraint cap (<= (+ x y) 4)))
         :objective '(:maximize (+ (* 2 x) y)))
      (ok (equal (solution-values s) (list (cons 'x x) (cons 'y y))))
      (ok (equal (solution-duals s) '((cap . 2) ((:lower y) . -1))))
      (ok (check-certificate (solution-problem s) (solution-certificate s))))))

(deftest declarations-at-the-head-of-the-body-apply
  (with-reference-backend
    (multiple-value-bind (function warnings-p failure-p)
        (compile nil '(lambda ()
                       (with-solution (((x :lower 0 :upper 2) (y :lower 0 :upper 1)) w s)
                           (:objective '(:maximize (+ x y)))
                         (declare (type rational x w) (ignore y) (type (not null) s))
                         (list x w (solution-status s)))))
      (declare (ignore warnings-p))
      (ok (not failure-p))
      (ok (equal (funcall function) '(2 3 :optimal))))))

(deftest unused-variables-are-no-warning
  (ok (not (nth-value 1 (compile nil '(lambda ()
                                       (with-solution (((x :lower 0) (y :lower 0)) w)
                                           (:objective '(:minimize (+ x y)))
                                         w)))))))

;;; No values to bind

(defun no-values-from (thunk)
  "The status of the solution in the OPTIMIZE-NO-VALUES that calling THUNK
signals, or NIL when it returns."
  (handler-case (progn (funcall thunk) nil)
    (optimize-no-values (condition)
      (solution-status (optimize-no-values-solution condition)))))

(deftest an-infeasible-problem-signals
  (with-reference-backend
    (let ((ran nil))
      (ok (eq (no-values-from
               (lambda ()
                 (with-solution (((x :lower 0))) (:constraints '((<= x -1)))
                   (setf ran x))))
              :infeasible))
      (ok (not ran)))))

(deftest an-unbounded-problem-signals
  (with-reference-backend
    (ok (eq (no-values-from
             (lambda ()
               (with-solution (((x :lower 0))) (:objective '(:maximize x))
                 x)))
            :unbounded))))

(deftest no-values-is-an-optimize-error-that-names-the-status
  (with-reference-backend
    (let ((condition (handler-case
                         (with-solution (((x :lower 0))) (:constraints '((<= x -1))) x)
                       (optimize-error (condition) condition))))
      (ok (typep condition 'optimize-no-values))
      (ok (search "infeasible" (princ-to-string condition))))))

(deftest use-value-solves-another-problem
  ;; the handler drops the constraint and the form goes on with the answer
  (with-reference-backend
    (flet ((relax (condition)
             (let ((problem (solution-problem (optimize-no-values-solution condition))))
               (use-value (restrict-problem problem '((:lower x))) condition))))
      (ok (eql (handler-bind ((optimize-no-values #'relax))
                 (with-solution (((x :lower 3)))
                     (:constraints '((:constraint low (<= x 1)))
                      :objective '(:minimize x))
                   x))
               3)))))

(deftest a-malformed-problem-is-a-syntax-error
  (with-reference-backend
    (ok (typep (syntax-error-from
                (lambda ()
                  (with-solution (((x :lower 0))) (:constraints '((<= q 1))) x)))
               'optimize-syntax-error))))
