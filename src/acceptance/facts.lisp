(in-package #:optimize-protocol/acceptance)

;;; The facts of an answer: ground atoms of logic-protocol, headed by a
;;; keyword relation, over constants. The vocabulary (optimize.md,
;;; "Acceptance contract: optimize-protocol 0.4.0" and "Accuracy of staged
;;; answers and coarseness relative to an estimate"): the kinds :VALUE, :ROW
;;; and :OBJECTIVE, the relations :MEASURED, :AT-LEAST, :AT-MOST, :SOFT,
;;; :STATUS, :ACCURACY and :EXACT, and for the expected size of a quantity
;;; :EXPECTED, :COARSENESS and :NO-ESTIMATE. Read through the exported
;;; readers of optimize-protocol alone.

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

(defun coarseness-fact (kind subject interval estimate)
  "The half-width of INTERVAL over ESTIMATE, a positive real."
  (list :coarseness kind subject
        (/ (- (cdr interval) (car interval)) (* 2 (rational estimate)))))

(defun estimate-facts (kind subject interval estimate)
  "What is expected of the size of a quantity measured as INTERVAL, and its
coarseness. ESTIMATE is a rational that is not negative, or NIL; 0 is no
estimate."
  (if (and estimate (plusp estimate))
      (list (list :expected kind subject estimate)
            (coarseness-fact kind subject interval estimate))
      (list (list :no-estimate kind subject))))

(defun bound-box (problem)
  "A table from the name of each variable PROBLEM bounds on both sides to
the interval of its two bounds, from the bound rows of PROBLEM-ROWS. The
bounds of an empty range are put in order: only their size is read."
  (let ((lower (make-hash-table :test 'eql))
        (box (make-hash-table :test 'eql)))
    (loop for (id nil nil limit) in (problem-rows problem)
          when (and (consp id) (eq (first id) :lower))
            do (setf (gethash (second id) lower) (rational limit)))
    (loop for (id nil nil limit) in (problem-rows problem)
          when (and (consp id) (eq (first id) :upper))
            do (let ((low (gethash (second id) lower))
                     (high (rational limit)))
                 (when low
                   (setf (gethash (second id) box)
                         (cons (min low high) (max low high))))))
    box))

(defun value-facts (solution intervals box)
  "The facts of the values of SOLUTION: measured, and expected to be of the
size of the larger bound in BOX."
  (loop for (name) in (solution-values solution)
        for interval = (gethash name intervals)
        for range = (gethash name box)
        collect (measured-fact :value name interval)
        append (estimate-facts :value name interval
                               (and range (interval-magnitude range)))))

(defun measured-row-facts (id terms rhs intervals)
  "The facts of the row ID, the sum of TERMS against RHS: measured, and
expected to be of the size of RHS."
  (let ((interval (interval-sum terms intervals)))
    (cons (measured-fact :row id interval)
          (estimate-facts :row id interval (abs (rational rhs))))))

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
          append (measured-row-facts id terms limit intervals)
          and append (limit-facts :row id relation limit)))

(defun soft-row-facts (problem intervals)
  "The facts of the soft rows of PROBLEM: measured, and without a limit."
  (loop for (id nil terms rhs) in (problem-soft-rows problem)
        append (measured-row-facts id terms rhs intervals)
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

(defun objective-interval (stage intervals)
  "The interval of the objective STAGE, in the normal form
PROBLEM-OBJECTIVE-STAGES gives: the constant, the linear terms and the
quadratic terms."
  (destructuring-bind (sense terms constant &optional quadratic) stage
    (declare (ignore sense))
    (interval-add (interval-sum terms intervals constant)
                  (quadratic-interval quadratic intervals))))

(defun objective-estimate (stage box)
  "The larger absolute end of the range of the objective STAGE over BOX, or
NIL when a variable it mentions is not in BOX."
  (destructuring-bind (sense terms constant &optional quadratic) stage
    (declare (ignore sense constant))
    (flet ((boxed-p (name) (nth-value 1 (gethash name box))))
      (when (and (loop for (name) in terms always (boxed-p name))
                 (loop for ((left . right)) in quadratic
                       always (and (boxed-p left) (boxed-p right))))
        (interval-magnitude (objective-interval stage box))))))

(defun objective-facts (problem intervals box)
  "The facts of the objectives of PROBLEM, numbered from 0: measured, and
expected to be of the size of the range over BOX."
  (loop for stage in (problem-objective-stages problem)
        for index from 0
        for interval = (objective-interval stage intervals)
        collect (measured-fact :objective index interval)
        append (estimate-facts :objective index interval
                               (objective-estimate stage box))))

(defun black-box-p (problem)
  "True when the objective of PROBLEM is a function: its stage has no terms
to read an interval or an estimate from."
  (and (problem-objective-function problem) t))

(defun black-box-interval (solution accuracy)
  "The interval of the objective of SOLUTION, an answer with values to a
problem whose objective is a black box: the number the function gave, which
the solution keeps, read at ACCURACY as a value is."
  (interval-of (rational (solution-objective solution)) accuracy))

(defun black-box-facts (solution accuracy)
  "The facts of the black-box objective of SOLUTION: measured, and without
an estimate, since the problem says nothing of the size of a function. A
caller that knows it states (:expected :objective 0 e)."
  (list (measured-fact :objective 0 (black-box-interval solution accuracy))
        (list :no-estimate :objective 0)))

(defun integrality-facts (problem intervals)
  "Per integer variable of PROBLEM the distance of its value from the
nearest integer, and its limit, 0."
  (loop for name in (problem-integer-variables problem)
        collect (measured-fact :integrality name
                               (interval-integer-distance (gethash name intervals)))
        append (limit-facts :integrality name '<= 0)))

(defun bound-facts (solution accuracy intervals)
  "The facts of the bound of SOLUTION, none when it has no bound: the bound,
whatever the status, and with values the gap and the relative gap between
the objective and it. The gap of an :OPTIMAL answer is 0, which is what the
status says; of a :FEASIBLE one it is measured. None has a limit here: how
large a gap is good enough is the caller's purpose."
  (let ((bound (solution-bound solution))
        (status (solution-status solution))
        (problem (solution-problem solution)))
    (when bound
      (let ((bound (interval-of bound accuracy)))
        (cons (measured-fact :bound 0 bound)
              (when (member status '(:optimal :feasible))
                ;; a problem with a bound has one objective
                (let* ((objective (if (black-box-p problem)
                                      (black-box-interval solution accuracy)
                                      (objective-interval
                                       (first (problem-objective-stages problem))
                                       intervals)))
                       (gap (if (eq status :optimal)
                                (interval-point 0)
                                (interval-distance objective bound))))
                  (list (measured-fact :gap 0 gap)
                        (measured-fact :relative-gap 0
                                       (interval-relative gap objective))))))))))

(defun answer-facts (solution &key accuracy)
  "The facts of SOLUTION, in no specified order: its status, the accuracy
used, (:EXACT) for an exact answer; for an :OPTIMAL or a :FEASIBLE one the
interval of each value, row and objective with the limits the problem puts
on them, the size the problem lets expect of each with the coarseness of its
interval, or that there is no such estimate, and how far each integer
variable is from an integer; and, when SOLUTION has a bound, the bound and
the gap to it. Of a black-box objective: the interval of the number the
function gave, read as a value is, and that it has no estimate. ACCURACY, a
non-negative real, is the accuracy the numbers are read with; else the
solution's own, else +DEFAULT-ACCURACY+."
  (let* ((status (solution-status solution))
         (accuracy (accuracy-used solution accuracy))
         (problem (solution-problem solution))
         (intervals (value-intervals solution accuracy)))
    (append (list (list :status status) (list :accuracy accuracy))
            (when (solution-exact-p solution)
              (list (list :exact)))
            ;; Any other answer has no values: nothing but its bound is
            ;; measured.
            (when (member status '(:optimal :feasible))
              (let ((box (bound-box problem)))
                ;; JUDGE names the quantities without an estimate in the
                ;; order of their facts here: the values, the required rows,
                ;; the soft rows, the objectives.
                (append (value-facts solution intervals box)
                        (integrality-facts problem intervals)
                        (row-facts problem intervals)
                        (soft-row-facts problem intervals)
                        (if (black-box-p problem)
                            (black-box-facts solution accuracy)
                            (objective-facts problem intervals box)))))
            (bound-facts solution accuracy intervals))))
