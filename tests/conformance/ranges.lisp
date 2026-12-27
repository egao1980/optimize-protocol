(in-package #:optimize-protocol/conformance)

;;; Conformance, 0.13.0: SOLVE-RANGE. Every backend answers as SOLVE does; one
;;; that gives a range is held to it: the problem is solved again with the
;;; right-hand side moved, inside the range and near its ends, and must answer
;;; what the range said.

(defun constraint-with-shift (form position id shift)
  "The constraint FORM at POSITION, with SHIFT added to its right side when its
id is ID."
  (flet ((shifted (relation)
           (destructuring-bind (operator left right) relation
             `(,operator ,left (+ ,right ,shift)))))
    (cond ((and (eq :constraint (first form)) (equal id (second form)))
           (list* :constraint id (shifted (third form)) (nthcdr 3 form)))
          ((and (not (eq :constraint (first form))) (eql id position))
           (shifted form))
          (t form))))

(defun problem-with-shift (problem id shift)
  "PROBLEM with SHIFT added to the right-hand side of its constraint ID."
  (destructuring-bind (&key variables constraints objective levels violation)
      (rest (problem-form problem))
    (make-problem :variables variables
                  :constraints (loop for form in constraints
                                     for position from 0
                                     collect (constraint-with-shift form position id shift))
                  :objective objective :levels levels :violation violation)))

(defun shifts-inside (low high)
  "Some numbers between LOW and HIGH, both excluded, NIL for no end."
  (let ((low (or low -1000))
        (high (or high 1000)))
    (append (loop for part in '(1/1000 1/3 7/8 999/1000)
                  collect (* part low)
                  collect (* part high))
            (list (/ (+ low high) 2)))))

(defun expect-range (problem id)
  "SOLVE-RANGE of PROBLEM and ID answers as SOLVE does, and the range it gives,
if any, is true. -> the range"
  (multiple-value-bind (solution range) (solve-range problem id :backend *backend*)
    (let ((plain (answer problem)))
      (ok (eq (solution-status solution) (solution-status plain)))
      (ok (equal (solution-values solution) (solution-values plain))))
    (when range
      (destructuring-bind (&key low high slopes) range
        (ok (eq :optimal (solution-status solution)))
        (ok (or (null low) (minusp low)))
        (ok (or (null high) (plusp high)))
        (ok (equal (mapcar #'car slopes) (mapcar #'car (solution-values solution))))
        (ok (loop for shift in (shifts-inside low high)
                  for moved = (answer (problem-with-shift problem id shift))
                  always (and (eq :optimal (solution-status moved))
                              (equal (solution-values moved)
                                     (loop for (name . value) in (solution-values solution)
                                           for (nil . slope) in slopes
                                           collect (cons name (+ value (* shift slope))))))))))
    range))

(defun expect-ranges (problem)
  "EXPECT-RANGE for every constraint of PROBLEM."
  (dolist (row (append (problem-rows problem) (problem-soft-rows problem)))
    (unless (consp (first row))
      (expect-range problem (first row)))))

(deftest a-range-of-a-fixed-problem
  ;; the right end follows the total until the total is less than both want
  (let* ((problem (make-problem
                   :variables '((left :lower 0) (width :lower 0))
                   :constraints '((:constraint wanted (= width 30))
                                  (:constraint fits (= (+ left width) 100)))))
         (range (expect-range problem 'fits)))
    (when (capable-p :ranges)
      (ok (equal range '(:low -70 :high nil :slopes ((left . 1) (width . 0))))))))

(deftest a-range-of-no-row
  (ok (signals (solve-range (production-problem) 'nowhere :backend *backend*)
               'optimize-syntax-error)))

(deftest no-range-without-an-optimum
  (dolist (problem (list (conflict-problem) (open-problem)))
    (dolist (row (problem-rows problem))
      (ok (null (nth-value 1 (solve-range problem (first row) :backend *backend*)))))))

(deftest-parametrize ranges-of-generated-problems-hold
    ((seed) :rows (loop for seed from 1 to 40 collect (list seed)))
  (expect-ranges (random-problem seed)))

(deftest-parametrize ranges-of-generated-problems-with-strengths-hold
    ((seed) :rows (loop for seed from 1 to 40 collect (list seed)))
  (expect-ranges (random-soft-problem seed)))
