(in-package #:optimize-protocol/acceptance)

;;; Exact intervals: a cons (LO . HI) of rationals, LO <= HI. No float
;;; arithmetic: every number is read with RATIONAL before it gets here.
;;; This file measures. It decides nothing about an answer.

(defun interval-of (value accuracy)
  "The interval of VALUE read with ACCURACY, which is relative to
max(1, |VALUE|): [v - a max(1,|v|), v + a max(1,|v|)]."
  (let ((width (* accuracy (max 1 (abs value)))))
    (cons (- value width) (+ value width))))

(defun interval-point (value)
  "The interval that holds VALUE alone."
  (cons value value))

(defun interval-add (left right)
  "The interval of a sum, end by end."
  (cons (+ (car left) (car right)) (+ (cdr left) (cdr right))))

(defun interval-scale (coefficient interval)
  "The interval of COEFFICIENT times a number of INTERVAL: a negative
coefficient turns the interval."
  (let ((low (* coefficient (car interval)))
        (high (* coefficient (cdr interval))))
    (if (minusp coefficient)
        (cons high low)
        (cons low high))))

(defun interval-square (interval)
  "The interval of the square of a number of INTERVAL: from 0 when INTERVAL
holds 0."
  (let ((low (expt (car interval) 2))
        (high (expt (cdr interval) 2)))
    (cons (if (<= (car interval) 0 (cdr interval)) 0 (min low high))
          (max low high))))

(defun interval-product (left right)
  "The interval of the product of a number of LEFT and one of RIGHT: the
least and the greatest of the four products of the ends."
  (let ((products (list (* (car left) (car right)) (* (car left) (cdr right))
                        (* (cdr left) (car right)) (* (cdr left) (cdr right)))))
    (cons (reduce #'min products) (reduce #'max products))))

(defun interval-sum (terms intervals &optional (constant 0))
  "The interval of CONSTANT plus the sum of TERMS, ((name . coefficient)
...), over INTERVALS, a table from a variable's name to its interval.
Without terms: the point CONSTANT."
  (let ((sum (interval-point (rational constant))))
    (loop for (name . coefficient) in terms
          do (setf sum (interval-add sum (interval-scale (rational coefficient)
                                                         (gethash name intervals)))))
    sum))

(defun interval-integer-distance (interval)
  "The interval of the distance of a number of INTERVAL from the nearest
integer: from 0 when INTERVAL holds an integer, to 1/2 when it holds a
half-integer, else between the distances of its two ends."
  (destructuring-bind (low . high) interval
    (flet ((distance (number)
             (abs (- number (round number))))
           (holds-p (offset)
             ;; an integer plus OFFSET lies in the interval
             (<= (+ (ceiling (- low offset)) offset) high)))
      (cons (if (holds-p 0) 0 (min (distance low) (distance high)))
            (if (holds-p 1/2) 1/2 (max (distance low) (distance high)))))))

(defun interval-magnitude (interval)
  "The largest absolute value of a number of INTERVAL."
  (max (abs (car interval)) (abs (cdr interval))))

(defun interval-distance (left right)
  "The interval of the distance between a number of LEFT and one of RIGHT."
  (cons (max 0
             (- (car left) (cdr right))
             (- (car right) (cdr left)))
        (max (abs (- (cdr left) (car right)))
             (abs (- (cdr right) (car left))))))

(defun interval-relative (distance interval)
  "The interval of DISTANCE, an interval of numbers not negative, over
max(1, |x|) for a number x of INTERVAL: its low end over the greatest such
divisor, its high end over the least."
  (let ((low (abs (car interval)))
        (high (abs (cdr interval))))
    (cons (/ (car distance) (max 1 low high))
          (/ (cdr distance)
             (max 1 (if (<= (car interval) 0 (cdr interval)) 0 (min low high)))))))
