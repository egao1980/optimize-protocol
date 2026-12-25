(in-package #:optimize-protocol/tests)

;;; CHECK-ENTAILMENT (0.6.0): sums over the rows in exact rational
;;; arithmetic, no backend, no search. All evidence here is written by hand:
;;; nothing in this file asks ENTAILS-P.
;;;
;;; The rows of the kite: c1: x + y <= 4, c2: x - y <= 2, (:lower x): x >= 0,
;;; (:lower y): y >= 0. Multipliers under :AT-MOST prove "terms <= rhs": not
;;; negative on <= rows, not positive on >= rows. Under :AT-LEAST they prove
;;; "terms >= rhs" and the signs are the other way round. = rows are free.

(defun checker-problem (name)
  (ecase name
    (kite (kite-problem))
    (soft-kite (kite-problem :soft t))
    (thirds (thirds-problem))
    (crossed (crossed-problem))
    (wedge (wedge-problem))
    (halves (halves-problem))))

(deftest-parametrize evidence-that-is-accepted
    ((problem constraint evidence)
     :rows '(;; half of c1 and half of c2: x <= 3
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))
             ;; in any order, with zeros or without, with floats
             (kite (<= x 3) (:entailed :at-most ((c2 . 1/2) (c1 . 1/2))))
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2) ((:lower x) . 0) (c2 . 1/2))))
             (kite (<= x 3) (:entailed :at-most ((c1 . 0.5d0) (c2 . 0.5d0))))
             ;; the combination may prove more than is asked
             (kite (<= x 4) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))
             ;; any valid combination will do, not only an optimal one:
             ;; c1 minus (:lower y) reads x <= 4
             (kite (<= x 4) (:entailed :at-most ((c1 . 1) ((:lower y) . -1))))
             (kite (:constraint named (<= x 3)) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))
             (kite (<= (* 2 x) 6) (:entailed :at-most ((c1 . 1) (c2 . 1))))
             (kite (>= (+ x y) 0) (:entailed :at-least (((:lower x) . 1) ((:lower y) . 1))))
             (kite (>= (+ x y) -1) (:entailed :at-least (((:lower x) . 1) ((:lower y) . 1))))
             ;; x - y >= -4: minus c1 and twice (:lower x) read x - y >= -4
             (kite (>= (- x y) -4) (:entailed :at-least ((c1 . -1) ((:lower x) . 2))))
             ;; an equality: one set per direction, the keys in either order
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-most ((tie . 1)) :at-least ((tie . 1))))
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-least ((tie . 1)) :at-most ((tie . 1))))
             (thirds (= (* 2 y) x) (:entailed :at-most ((tie . -1)) :at-least ((tie . -1))))
             ;; constant constraints: the empty combination
             (kite (<= 0 1) (:entailed :at-most ()))
             (kite (>= 0 0) (:entailed :at-least ()))
             (kite (= 2 2) (:entailed :at-most () :at-least ()))
             ;; counterexamples: in the region, the constraint false there
             (kite (<= x 5/2) (:not-entailed :values ((x . 3) (y . 1))))
             (kite (<= x 5/2) (:not-entailed :values ((y . 1) (x . 3))))
             (kite (<= x 5/2) (:not-entailed :values ((x . 2.75d0) (y . 1.0d0))))
             (kite (= x 1) (:not-entailed :values ((x . 0) (y . 0))))
             (kite (>= (+ x y) 1) (:not-entailed :values ((x . 1/3) (y . 1/3))))
             (kite (<= 1 0) (:not-entailed :values ((x . 1) (y . 1))))
             (wedge (<= x 10) (:not-entailed :values ((x . 11) (y . 10))))
             ;; an empty region: Farkas multipliers, for any constraint
             (crossed (<= x 0) (:infeasible :multipliers ((lo . -1) (hi . 1))))
             (crossed (>= y 100) (:infeasible :multipliers ((lo . -3) (hi . 3))))
             (crossed (<= 1 0) (:infeasible :multipliers ((hi . 1/2) (lo . -1/2))))
             ;; integer variables: multipliers prove the constraint for the
             ;; integer problem too; a counterexample is a point of the
             ;; relaxation and need not be integral
             (halves (<= n 3/2) (:entailed :at-most ((r . 1/2))))
             (halves (<= n 1) (:not-entailed :values ((n . 3/2) (b . 1/3))))
             (halves (>= b 1) (:not-entailed :values ((n . 0) (b . 1/2))))
             ;; soft rows and the objective play no part
             (soft-kite (<= x 3) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))
             (soft-kite (= x 100) (:not-entailed :values ((x . 0) (y . 0))))))
  (ok (equal (multiple-value-list
              (check-entailment (checker-problem problem) constraint evidence))
             '(t))))

(deftest-parametrize evidence-that-is-refused
    ((problem constraint evidence reason)
     :rows '(;; :malformed, checked first
             (kite (<= x 3) nil :malformed)
             (kite (<= x 3) :entailed :malformed)
             (kite (<= x 3) (:entailed) :malformed)
             (kite (<= x 3) (:proved :at-most ((c1 . 1/2) (c2 . 1/2))) :malformed)
             (kite (<= x 3) (:entailed :at-most . 5) :malformed)
             (kite (<= x 3) (:entailed :at-most 5) :malformed)
             (kite (<= x 3) (:entailed :at-most (c1 c2)) :malformed)
             (kite (<= x 3) (:entailed :at-most ((c1 . half) (c2 . 1/2))) :malformed)
             (kite (<= x 3) (:entailed :at-most ((c1 . #c(1 1)) (c2 . 1/2))) :malformed)
             ;; a row the problem does not have; a row twice
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2) (c9 . 1/2))) :malformed)
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/4) (c1 . 1/4) (c2 . 1/2))) :malformed)
             ;; a soft row is not a row of the region
             (soft-kite (<= x 100) (:entailed :at-most ((wish . 1))) :malformed)
             ;; the keys are those of the relation: :at-most for <=,
             ;; :at-least for >=, both for =, each once and nothing else
             (kite (<= x 3) (:entailed :at-least ((c1 . 1/2) (c2 . 1/2))) :malformed)
             (kite (>= (+ x y) 0) (:entailed :at-most (((:lower x) . 1) ((:lower y) . 1)))
              :malformed)
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2)) :at-least ()) :malformed)
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2)) :at-most ((c2 . 1/2))) :malformed)
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2)) :because c1) :malformed)
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-most ((tie . 1))) :malformed)
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-least ((tie . 1))) :malformed)
             ;; a counterexample names every variable once, with numbers
             (kite (<= x 5/2) (:not-entailed) :malformed)
             (kite (<= x 5/2) (:not-entailed :values ((x . 3))) :malformed)
             (kite (<= x 5/2) (:not-entailed :values ((x . 3) (x . 3) (y . 1))) :malformed)
             (kite (<= x 5/2) (:not-entailed :values ((x . 3) (y . 1) (z . 0))) :malformed)
             (kite (<= x 5/2) (:not-entailed :values ((x . 3) (y . one))) :malformed)
             (kite (<= x 5/2) (:not-entailed :point ((x . 3) (y . 1))) :malformed)
             (kite (<= x 5/2) (:not-entailed :values ((x . 3) (y . 1)) :ray ((x . 1))) :malformed)
             (crossed (<= x 0) (:infeasible) :malformed)
             (crossed (<= x 0) (:infeasible :multipliers ((nope . 1))) :malformed)
             (crossed (<= x 0) (:infeasible :multipliers ((lo . -1) (hi . 1)) :values ()) :malformed)
             ;; a certificate of SOLVE that is not evidence of entailment
             (kite (<= x 3) (:optimal :values ((x . 3) (y . 1)) :duals ((c1 . 1/2) (c2 . 1/2)))
              :malformed)

             ;; :dual-sign, before the sums are looked at
             ;; positive on a >= row under :at-most
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2) ((:lower y) . 1)))
              :dual-sign)
             ;; negative on a <= row under :at-most; the sum is x all the same
             (kite (<= x 3) (:entailed :at-most ((c1 . -1/2) (c2 . 3/2))) :dual-sign)
             ;; positive on a <= row under :at-least
             (kite (>= (+ x y) 0) (:entailed :at-least (((:lower x) . 1) ((:lower y) . 1) (c1 . 1)))
              :dual-sign)
             ;; negative on a >= row under :at-least
             (kite (>= (+ x y) 0) (:entailed :at-least (((:lower x) . -1) ((:lower y) . 1)))
              :dual-sign)
             (crossed (<= x 0) (:infeasible :multipliers ((lo . 1) (hi . -1))) :dual-sign)
             (crossed (<= x 0) (:infeasible :multipliers ((lo . 1) (hi . 1))) :dual-sign)

             ;; :not-a-combination: the rows do not add up to the constraint
             (kite (<= x 3) (:entailed :at-most ((c1 . 1/2))) :not-a-combination)
             (kite (<= x 3) (:entailed :at-most ((c1 . 1) (c2 . 1))) :not-a-combination)
             (kite (<= x 3) (:entailed :at-most ()) :not-a-combination)
             (kite (<= (+ x y) 4) (:entailed :at-most ((c2 . 1))) :not-a-combination)
             (kite (>= (+ x y) 0) (:entailed :at-least (((:lower x) . 1))) :not-a-combination)
             ;; the combination of a weaker constraint's left side
             (kite (<= (+ x (* 1/1000 y)) 3) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2)))
              :not-a-combination)

             ;; :too-weak: the combination is the constraint's left side with
             ;; a right side that does not reach
             (kite (<= x 5/2) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) :too-weak)
             (kite (<= x 299/100) (:entailed :at-most ((c1 . 1/2) (c2 . 1/2))) :too-weak)
             (kite (>= (+ x y) 1) (:entailed :at-least (((:lower x) . 1) ((:lower y) . 1))) :too-weak)
             (kite (<= 1 0) (:entailed :at-most ()) :too-weak)
             (kite (= 1 0) (:entailed :at-most () :at-least ()) :too-weak)

             ;; an equality: :at-most is checked through, then :at-least
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-most ((tie . 1)) :at-least ((tie . 2)))
              :not-a-combination)
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-most ((tie . 2)) :at-least ((s . 1)))
              :not-a-combination)
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-least ((s . 1)) :at-most ((tie . 2)))
              :not-a-combination)
             (thirds (= (- x (* 2 y)) 0) (:entailed :at-most ((tie . 1)) :at-least ((tie . 1) (s . 1)))
              :dual-sign)
             (thirds (= (- x (* 2 y)) 1) (:entailed :at-most ((tie . 1)) :at-least ((tie . 1)))
              :too-weak)

             ;; :not-a-contradiction
             (crossed (<= x 0) (:infeasible :multipliers ((lo . -1))) :not-a-contradiction)
             (crossed (<= x 0) (:infeasible :multipliers ((lo . -1) (hi . 2))) :not-a-contradiction)
             (crossed (<= x 0) (:infeasible :multipliers ()) :not-a-contradiction)
             ;; a region that has points has no such multipliers
             (kite (<= x 0) (:infeasible :multipliers ()) :not-a-contradiction)
             (kite (<= x 0) (:infeasible :multipliers ((c1 . 1) ((:lower x) . 1) ((:lower y) . 1)))
              :dual-sign)

             ;; :infeasible-point, before the constraint is looked at
             (kite (<= x 5/2) (:not-entailed :values ((x . 4) (y . 0))) :infeasible-point)
             (kite (<= x 5/2) (:not-entailed :values ((x . -1) (y . 0))) :infeasible-point)
             (kite (<= x 5/2) (:not-entailed :values ((x . 3) (y . 101/100))) :infeasible-point)
             (crossed (<= x 0) (:not-entailed :values ((x . 4) (y . 0))) :infeasible-point)
             ;; a bound of an integer variable is a row; integrality is not
             (halves (<= n 1) (:not-entailed :values ((n . -1) (b . 1))) :infeasible-point)

             ;; :not-violated: a point of the region where the constraint holds
             (kite (<= x 5/2) (:not-entailed :values ((x . 2) (y . 0))) :not-violated)
             (kite (<= x 3) (:not-entailed :values ((x . 3) (y . 1))) :not-violated)
             (kite (= x 1) (:not-entailed :values ((x . 1) (y . 0))) :not-violated)
             (kite (>= (+ x y) 1) (:not-entailed :values ((x . 1/2) (y . 1/2))) :not-violated)
             (kite (<= 0 1) (:not-entailed :values ((x . 1) (y . 1))) :not-violated)))
  (ok (equal (multiple-value-list
              (check-entailment (checker-problem problem) constraint evidence))
             (list nil reason))))

(deftest check-entailment-reads-the-constraint-as-entails-p-does
  (ok (signals (setf *region-sink*
                     (check-entailment (kite-problem) '(<= q 3)
                                       '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2)))))
          'optimize-syntax-error))
  (ok (signals (setf *region-sink*
                     (check-entailment (kite-problem) '(:constraint c (<= x 3) :strength :weak)
                                       '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2)))))
          'optimize-syntax-error))
  (ok (signals (setf *region-sink* (check-entailment (kite-problem) '(<= (* x x) 3) nil))
          'optimize-syntax-error)))

(deftest check-entailment-needs-no-backend
  (let ((*optimize-backend* nil))
    (ok (eq (check-entailment (kite-problem) '(<= x 3)
                              '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))
            t))
    (ok (equal (multiple-value-list
                (check-entailment (kite-problem) '(<= x 5/2)
                                  '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2)))))
               '(nil :too-weak)))))

(deftest evidence-is-about-the-rows-and-the-constraint-it-was-given-for
  ;; the same multipliers against another problem or another constraint
  (let ((evidence '(:entailed :at-most ((c1 . 1/2) (c2 . 1/2))))
        (tighter (make-problem :variables '((x :lower 0) (y :lower 0))
                               :constraints '((:constraint c1 (<= (+ x y) 2))
                                              (:constraint c2 (<= (- x y) 2)))))
        (other (make-problem :variables '((x :lower 0) (y :lower 0))
                             :constraints '((:constraint c1 (<= (+ x y) 4))
                                            (:constraint c2 (<= (- x (* 2 y)) 2))))))
    (ok (eq (check-entailment tighter '(<= x 2) evidence) t))
    (ok (equal (multiple-value-list (check-entailment (kite-problem) '(<= x 2) evidence))
               '(nil :too-weak)))
    (ok (equal (multiple-value-list (check-entailment other '(<= x 3) evidence))
               '(nil :not-a-combination)))
    (ok (equal (multiple-value-list (check-entailment (kite-problem) '(<= y 3) evidence))
               '(nil :not-a-combination)))))
