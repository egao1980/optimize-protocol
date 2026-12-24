(in-package #:optimize-protocol/conformance)

;;; Generated problems. Deterministic and portable: a linear congruential
;;; generator of our own, not CL:RANDOM, so a seed names the same problem on
;;; every implementation.

(defun make-generator (seed)
  "A function of one argument N that returns the next pseudo-random integer
in [0, N). The sequence depends on SEED only."
  (let ((state (mod (* (+ seed 1) 2654435761) 2147483648)))
    (flet ((next ()
             (setf state (mod (+ (* state 1103515245) 12345) 2147483648))
             (ash state -16)))
      ;; The first outputs of nearby seeds are close: discard some.
      (dotimes (i 4) (next))
      (lambda (n) (mod (next) n)))))

(defun numbered-symbol (prefix index)
  (intern (format nil "~A~D" prefix index) '#:optimize-protocol/conformance))

(defun sum-form (coefficients names)
  "An expression for the sum of COEFFICIENTS times NAMES, written the ways
the grammar allows: x, (- x), (* a x), and 0 for no term at all."
  (let ((terms (loop for coefficient in coefficients
                     for name in names
                     unless (zerop coefficient)
                       collect (case coefficient
                                 (1 name)
                                 (-1 (list '- name))
                                 (t (list '* coefficient name))))))
    (cond ((null terms) 0)
          ((null (rest terms)) (first terms))
          (t (cons '+ terms)))))

(defun random-problem (seed &key (variables 3) (constraints 4))
  "The problem that SEED names: VARIABLES variables X0, X1, ... (free, with
a lower bound of 0, boxed, or with an upper bound only), CONSTRAINTS rows
with small integer coefficients (<=, >= and =; bare, or with an id C0, C1,
...) and an objective to minimise or maximise, or none. Over seeds the
family gives :OPTIMAL, :INFEASIBLE and :UNBOUNDED problems."
  (let* ((next (make-generator seed))
         (names (loop for i below variables collect (numbered-symbol "X" i))))
    (flet ((pick (n) (funcall next n)))
      (make-problem
       :variables
       (loop for name in names
             collect (let ((shape (pick 10)))
                       (cond ((< shape 3) name)
                             ((< shape 7) (list name :lower 0))
                             ((< shape 9) (let ((lower (- (pick 4) 3)))
                                            (list name :lower lower
                                                       :upper (+ lower 1 (pick 6)))))
                             (t (list name :upper (pick 6))))))
       :constraints
       (loop for i below constraints
             collect (let* ((coefficients (loop repeat variables collect (- (pick 7) 3)))
                            (shape (pick 10))
                            (relation (list (cond ((< shape 5) '<=)
                                                  ((< shape 8) '>=)
                                                  (t '=))
                                            (sum-form coefficients names)
                                            (- (pick 13) 3))))
                       (if (zerop (pick 3))
                           (list :constraint (numbered-symbol "C" i) relation)
                           relation)))
       :objective
       (let ((shape (pick 10))
             (coefficients (loop repeat variables collect (- (pick 7) 3)))
             (constant (if (zerop (pick 4)) (pick 5) 0)))
         (unless (zerop shape)
           (list (if (< shape 6) :minimize :maximize)
                 (if (zerop constant)
                     (sum-form coefficients names)
                     (list '+ (sum-form coefficients names) constant)))))))))
