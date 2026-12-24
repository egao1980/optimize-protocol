(in-package #:optimize-protocol/tests)

;;; 0.4.0: a solution states its accuracy. MAKE-SOLUTION takes :ACCURACY,
;;; SOLUTION-ACCURACY reads it: how far a number of the answer may be from
;;; the number it stands for, relative to max(1, |number|). An exact answer
;;; has the accuracy 0; an inexact one what its backend stated, or NIL.

(defvar *accuracy-sink* nil
  "Where calls that must signal put their value, so that no compiler drops
them.")

(defun accuracy-problem ()
  (make-problem :variables '((x :lower 0) y)
                :constraints '((:constraint cap (<= (+ x y) 4)))
                :objective '(:maximize (+ x y))))

(deftest an-exact-solution-has-accuracy-zero
  (let ((problem (accuracy-problem)))
    (ok (eql 0 (solution-accuracy
                (make-solution problem :optimal :values '((x . 4) (y . 0))))))
    (ok (eql 0 (solution-accuracy (make-solution problem :infeasible))))
    (ok (eql 0 (solution-accuracy (make-solution problem :budget))))
    ;; EXACT-P decides: an accuracy given with it is not kept
    (ok (eql 0 (solution-accuracy
                (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                :accuracy 1/100))))
    (ok (eql 0 (solution-accuracy
                (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                :exact-p t :accuracy 1/100))))))

(deftest an-inexact-solution-has-the-accuracy-its-backend-stated
  (let ((problem (accuracy-problem)))
    (ok (eql 1/1000 (solution-accuracy
                     (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                     :exact-p nil :accuracy 1/1000))))
    (ok (eql 0 (solution-accuracy
                (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                :exact-p nil :accuracy 0))))
    ;; every status carries it
    (ok (eql 1/1000 (solution-accuracy
                     (make-solution problem :infeasible :exact-p nil :accuracy 1/1000))))
    (ok (eql 1/1000 (solution-accuracy
                     (make-solution problem :budget :exact-p nil :accuracy 1/1000))))
    ;; an integer is a rational
    (ok (eql 2 (solution-accuracy
                (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                :exact-p nil :accuracy 2))))))

(deftest an-inexact-solution-without-a-stated-accuracy-has-none
  (let ((problem (accuracy-problem)))
    (ok (null (solution-accuracy
               (make-solution problem :optimal :values '((x . 4) (y . 0))
                                               :exact-p nil))))
    (ok (null (solution-accuracy
               (make-solution problem :optimal :values '((x . 4) (y . 0))
                                               :exact-p nil :accuracy nil))))
    (ok (null (solution-accuracy (make-solution problem :unbounded :exact-p nil))))))

(deftest a-float-accuracy-is-read-as-a-rational
  (let* ((problem (accuracy-problem))
         (solution (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                   :exact-p nil :accuracy 1d-9)))
    (ok (rationalp (solution-accuracy solution)))
    (ok (eql (rational 1d-9) (solution-accuracy solution)))
    (ok (eql 1/2 (solution-accuracy
                  (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                  :exact-p nil :accuracy 0.5))))))

(deftest an-accuracy-that-is-not-a-non-negative-real-is-a-type-error
  (let ((problem (accuracy-problem)))
    (ok (signals (setf *accuracy-sink*
                       (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                       :exact-p nil :accuracy -1/100))
                 'type-error))
    (ok (signals (setf *accuracy-sink*
                       (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                       :exact-p nil :accuracy :fine))
                 'type-error))
    (ok (signals (setf *accuracy-sink*
                       (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                       :exact-p nil :accuracy "1/100"))
                 'type-error))))

(deftest the-accuracy-changes-nothing-else-of-a-solution
  (let* ((problem (accuracy-problem))
         (plain (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                :duals '((cap . 1)) :exact-p nil))
         (stated (make-solution problem :optimal :values '((x . 4) (y . 0))
                                                 :duals '((cap . 1)) :exact-p nil
                                                 :accuracy 1/1000)))
    (ok (equal (solution-values plain) (solution-values stated)))
    (ok (eql (solution-objective plain) (solution-objective stated)))
    (ok (equal (solution-duals plain) (solution-duals stated)))
    (ok (equal (solution-certificate plain) (solution-certificate stated)))
    (ok (not (solution-exact-p stated)))
    ;; the exact check is what it was: it does not read the accuracy
    (ok (eq t (check-certificate problem (solution-certificate stated))))))
