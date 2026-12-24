(in-package #:optimize-protocol/acceptance)

;;; The facts of an answer: ground atoms of logic-protocol, headed by a
;;; keyword relation, over constants. The vocabulary (optimize.md,
;;; "Acceptance contract: optimize-protocol 0.4.0"): the kinds :VALUE, :ROW
;;; and :OBJECTIVE, the relations :MEASURED, :AT-LEAST, :AT-MOST, :SOFT,
;;; :STATUS, :ACCURACY and :EXACT. Read through the exported readers of
;;; optimize-protocol alone.

(defconstant +default-accuracy+ 1/1000000
  "The accuracy the facts of an inexact answer are read with when neither
the caller nor the solution states one.")

(defun accuracy-used (solution accuracy)
  "The accuracy the facts of SOLUTION are read with, a rational: ACCURACY
when given, else what the solution states, else +DEFAULT-ACCURACY+."
  (check-type accuracy (or null (real 0)))
  (rational (or accuracy (solution-accuracy solution) +default-accuracy+)))

(defun value-intervals (solution accuracy)
  "A table from the name of each variable of SOLUTION to the interval of
its value at ACCURACY."
  (let ((intervals (make-hash-table :test 'eql)))
    (loop for (name . value) in (solution-values solution)
          do (setf (gethash name intervals) (interval-of (rational value) accuracy)))
    intervals))

(defun measured-fact (kind subject interval)
  (list :measured kind subject (car interval) (cdr interval)))

(defun limit-facts (kind subject relation limit)
  "The limits the row \"SUBJECT RELATION LIMIT\" states: >= the lower one,
<= the upper one, = both."
  (let ((limit (rational limit)))
    (ecase relation
      (>= (list (list :at-least kind subject limit)))
      (<= (list (list :at-most kind subject limit)))
      (= (list (list :at-least kind subject limit)
               (list :at-most kind subject limit))))))

(defun row-facts (problem intervals)
  "The facts of the required rows of PROBLEM. A bound row, whose id is
(:LOWER x) or (:UPPER x), is a limit on the value of x and is not measured:
a list is not a constant. Every other row is measured and has its limits;
a row whose id is another list, as (:EDIT x), gives facts logic-protocol
refuses, so judging it is an error and never a wrong answer."
  (loop for (id relation terms limit) in (problem-rows problem)
        if (and (consp id) (member (first id) '(:lower :upper)))
          append (limit-facts :value (second id) relation limit)
        else
          collect (measured-fact :row id (interval-sum terms intervals))
          and append (limit-facts :row id relation limit)))

(defun soft-row-facts (problem intervals)
  "The facts of the soft rows of PROBLEM: measured, and without a limit."
  (loop for (id nil terms) in (problem-soft-rows problem)
        collect (measured-fact :row id (interval-sum terms intervals))
        collect (list :soft :row id)))

(defun quadratic-interval (quadratic intervals)
  "The interval of the quadratic terms QUADRATIC, (((x . y) . coefficient)
...): x x is the square of the interval of x, x y the product of two
intervals."
  (let ((sum (interval-point 0)))
    (loop for ((left . right) . coefficient) in quadratic
          for product = (if (eql left right)
                            (interval-square (gethash left intervals))
                            (interval-product (gethash left intervals)
                                              (gethash right intervals)))
          do (setf sum (interval-add sum (interval-scale (rational coefficient) product))))
    sum))

(defun objective-facts (problem intervals)
  "One fact per objective of PROBLEM, numbered from 0, over the normal
form PROBLEM-OBJECTIVE-STAGES gives: the constant, the linear terms and the
quadratic terms."
  (loop for (nil terms constant quadratic) in (problem-objective-stages problem)
        for index from 0
        collect (measured-fact :objective index
                               (interval-add (interval-sum terms intervals constant)
                                             (quadratic-interval quadratic intervals)))))

(defun answer-facts (solution &key accuracy)
  "The facts of SOLUTION, in no specified order: its status, the accuracy
used, (:EXACT) for an exact answer and, for an :OPTIMAL one, the interval
of each value, row and objective with the limits the problem puts on them.
ACCURACY, a non-negative real, is the accuracy the numbers are read with;
else the solution's own, else +DEFAULT-ACCURACY+."
  (let* ((status (solution-status solution))
         (accuracy (accuracy-used solution accuracy))
         (problem (solution-problem solution))
         (intervals (value-intervals solution accuracy)))
    (append (list (list :status status) (list :accuracy accuracy))
            (when (solution-exact-p solution)
              (list (list :exact)))
            ;; An answer that is not :OPTIMAL has no values: nothing is measured.
            (when (eq status :optimal)
              (append (loop for (name) in (solution-values solution)
                            collect (measured-fact :value name (gethash name intervals)))
                      (row-facts problem intervals)
                      (soft-row-facts problem intervals)
                      (objective-facts problem intervals))))))
