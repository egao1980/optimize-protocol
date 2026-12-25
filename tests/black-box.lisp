(in-package #:optimize-protocol/tests)

;;; 0.7.0, black-box objectives: (:minimize (:function f (name...))). The
;;; grammar, what the problem says of itself, the refusal by the backends of
;;; 0.6.0, the one evaluator PROBLEM-OBJECTIVE-VALUE, its errors, solutions
;;; and certificates. The facts of such an answer are in
;;; tests/anytime-acceptance.lisp.

(defun bowl (x y)
  "(x - 3)^2 + (y - 1)^2 + 2: 2 at (3 1), 12 at (0 0), 7 at (5 0), 3 at (2 1)."
  (+ (* (- x 3) (- x 3)) (* (- y 1) (- y 1)) 2))

(defun difference (first second)
  (- first second))

(defun half-bowl (x y)
  "Half of BOWL, as a double: 1.0d0 at (3 1), 6.0d0 at (0 0)."
  (* 0.5d0 (bowl x y)))

(defun one-tenth (x)
  "A double that is not the fraction it looks like."
  (declare (ignore x))
  0.1d0)

(defun black-bowl-problem (&key (function 'bowl) (sense :minimize) (names '(x y)) constraints)
  "Integers x and y in [0, 5] on cap: x + y <= 5, with the black-box
objective (SENSE (:function FUNCTION NAMES))."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 5)
                             (y :kind :integer :lower 0 :upper 5))
                :constraints (append '((:constraint cap (<= (+ x y) 5))) constraints)
                :objective (list sense (list :function function names))))

(defun at (x y)
  (list (cons 'x x) (cons 'y y)))

;;; The grammar

(deftest a-black-box-objective-is-data
  (let ((problem (black-bowl-problem)))
    (ok (equal (problem-objective problem) '(:minimize (:function bowl (x y)))))
    (ok (equal (problem-form problem)
               '(:problem :variables ((x :kind :integer :lower 0 :upper 5)
                                      (y :kind :integer :lower 0 :upper 5))
                 :constraints ((:constraint cap (<= (+ x y) 5)))
                 :objective (:minimize (:function bowl (x y))))))
    ;; the round trip is EQUAL, through the forms and through text
    (ok (equal (problem-form (read-problem (problem-form problem)))
               (problem-form problem)))
    (ok (equal (let ((*package* (find-package '#:optimize-protocol/tests)))
                 (problem-form
                  (read-problem
                   (read-from-string (prin1-to-string (problem-form problem))))))
               (problem-form problem)))))

(deftest-parametrize black-box-objectives-of-the-grammar
    ((sense function names)
     :rows '((:minimize bowl (x y))
             (:maximize bowl (x y))
             ;; the names in any order, some of the variables, or none
             (:minimize difference (y x))
             (:minimize one-tenth (y))
             (:minimize list ())
             ;; a symbol is not resolved when the problem is made
             (:minimize no-such-function-anywhere (x y))))
  (let ((problem (black-bowl-problem :sense sense :function function :names names)))
    (ok (equal (problem-objective problem) (list sense (list :function function names))))
    (ok (equal (multiple-value-list (problem-objective-function problem))
               (list function names)))))

(deftest a-function-object-is-kept-as-given
  (let* ((function (lambda (x y) (+ x y)))
         (problem (black-bowl-problem :function function)))
    (ok (eq (second (second (problem-objective problem))) function))
    (ok (eq (problem-objective-function problem) function))
    (ok (eq (second (second (getf (rest (problem-form problem)) :objective))) function))
    (ok (eql (problem-objective-value problem (at 2 1)) 3))))

(deftest what-is-not-a-black-box-objective
  ;; the form that is one, beside those that are not
  (ok (equal (problem-objective
              (make-problem :variables '(x y)
                            :objective '(:minimize (:function bowl (x y)))))
             '(:minimize (:function bowl (x y)))))
  (dolist (objective '((:minimize (:function))
                       (:minimize (:function bowl))
                       (:minimize (:function bowl (x y) more))
                       (:minimize (:function nil (x y)))
                       (:minimize (:function :bowl (x y)))
                       (:minimize (:function "bowl" (x y)))
                       (:minimize (:function 7 (x y)))
                       (:minimize (:function bowl x))
                       (:minimize (:function bowl (x . y)))
                       ;; each variable at most once, and declared
                       (:minimize (:function bowl (x x)))
                       (:minimize (:function bowl (x q)))
                       (:minimize (:function bowl (x 1)))
                       ;; the whole objective is the function: it does not nest
                       (:minimize (+ 1 (:function bowl (x y))))
                       (:minimize (* 2 (:function bowl (x y))))
                       (:minimize (- (:function bowl (x y))))
                       (:minimize (:function bowl (x y)) x)
                       (:function bowl (x y))
                       ;; nor is it part of a :lex
                       (:lex (:minimize (:function bowl (x y))) (:minimize x))
                       (:lex (:minimize x) (:maximize (:function bowl (x y))))
                       (:lex (:minimize (:function bowl (x y))))))
    (ok (signals (setf *heuristic-sink*
                       (make-problem :variables '(x y) :objective objective))
                 'optimize-syntax-error))
    (ok (signals (setf *heuristic-sink*
                       (read-problem (list :problem :variables '(x y) :objective objective)))
                 'optimize-syntax-error))))

(deftest an-undeclared-name-is-the-form-of-the-error
  (let ((seen :none))
    (handler-case (setf *heuristic-sink*
                        (make-problem :variables '(x y)
                                      :objective '(:minimize (:function bowl (x q)))))
      (optimize-syntax-error (condition)
        (setf seen (optimize-syntax-error-form condition))))
    (ok (eq seen 'q))))

(deftest a-black-box-objective-takes-no-soft-row
  ;; a required row is fine
  (ok (black-bowl-problem :constraints '((:constraint more (>= x 1) :strength :required))))
  ;; the stages are not used for a black box
  (ok (signals (setf *heuristic-sink*
                     (black-bowl-problem
                      :constraints '((:constraint wish (= x 3) :strength :weak))))
               'optimize-syntax-error))
  ;; and a constraint is never a black box
  (ok (signals (setf *heuristic-sink*
                     (make-problem :variables '(x y)
                                   :constraints '((<= (:function bowl (x y)) 3))))
               'optimize-syntax-error)))

;;; What the problem says of itself

(deftest-parametrize a-black-box-problem-requires-the-capability
    ((variables requirements)
     :rows '(((x y) (:linear :black-box))
             (((x :kind :integer) y) (:linear :integer :black-box))
             (((x :kind :boolean) (y :kind :boolean)) (:linear :integer :black-box))))
  (ok (equal (problem-requirements
              (make-problem :variables variables
                            :objective '(:minimize (:function bowl (x y)))))
             requirements)))

(deftest the-normal-forms-of-a-black-box-objective
  (let ((problem (black-bowl-problem)))
    ;; the sense, and in place of the terms the function form: a list headed
    ;; by a keyword is no ((name . coefficient) ...)
    (ok (equal (multiple-value-list (problem-objective-terms problem))
               '(:minimize (:function bowl (x y)) 0)))
    (ok (equal (problem-objective-stages problem)
               '((:minimize (:function bowl (x y))))))
    (ok (equal (multiple-value-list (problem-objective-function problem))
               '(bowl (x y))))
    ;; fresh lists
    (ok (not (eq (nth-value 1 (problem-objective-function problem))
                 (nth-value 1 (problem-objective-function problem)))))
    ;; the rows are rows as ever
    (ok (equal (problem-rows problem)
               '((cap <= ((x . 1) (y . 1)) 5)
                 ((:lower x) >= ((x . 1)) 0) ((:upper x) <= ((x . 1)) 5)
                 ((:lower y) >= ((y . 1)) 0) ((:upper y) <= ((y . 1)) 5))))))

(deftest-parametrize problems-without-a-black-box-have-no-objective-function
    ((objective)
     :rows '((nil)
             ((:minimize (+ x y)))
             ((:minimize (+ (* x x) y)))
             ((:lex (:minimize x) (:maximize y)))))
  (ok (equal (multiple-value-list
              (problem-objective-function
               (make-problem :variables '(x y) :objective objective)))
             '(nil nil))))

(deftest a-restriction-keeps-the-objective-and-a-region-has-none
  (let ((problem (black-bowl-problem)))
    (ok (equal (problem-objective (restrict-problem problem '(cap)))
               '(:minimize (:function bowl (x y)))))
    (ok (equal (problem-requirements (restrict-problem problem '()))
               '(:linear :integer :black-box)))
    (ok (null (problem-objective (problem-region problem))))
    (ok (equal (problem-requirements (problem-region problem)) '(:linear)))))

;;; The backends of 0.6.0 refuse it

(deftest the-reference-backend-refuses-a-black-box
  (let ((seen nil))
    (block refused
      (handler-bind ((optimize-unsupported
                       (lambda (condition)
                         (setf seen (list (optimize-unsupported-missing condition)
                                          (and (find-restart 'use-backend condition) t)))
                         (return-from refused))))
        (setf *heuristic-sink* (solve (black-bowl-problem) :backend (reference)))))
    (ok (equal seen '((:black-box) t)))))

(deftest a-backend-without-black-box-is-refused-before-it-runs
  (let* ((without (make-instance 'recording-backend :capabilities (list :linear :integer)))
         (with (make-instance 'recording-backend
                              :capabilities (list :linear :integer :black-box)))
         (problem (black-bowl-problem))
         (seen nil)
         (solution (handler-bind ((optimize-unsupported
                                    (lambda (condition)
                                      (setf seen
                                            (list (optimize-unsupported-backend condition)
                                                  (optimize-unsupported-missing condition)))
                                      (use-backend with condition))))
                     (solve problem :backend without :budget 3))))
    (ok (equal seen (list without '(:black-box))))
    (ok (null (recording-backend-calls without)))
    ;; the backend that declares it gets the problem as it is
    (ok (= (length (recording-backend-calls with)) 1))
    (ok (eq (first (first (recording-backend-calls with))) problem))
    (ok (eq (solution-status solution) :budget))
    (ok (signals (setf *heuristic-sink* (make-session problem :backend without))
            'optimize-unsupported))))

;;; Evaluation

(deftest-parametrize the-objective-at-a-point
    ((function names x y value)
     :rows '((bowl (x y) 3 1 2)
             (bowl (x y) 0 0 12)
             (bowl (x y) 5 0 7)
             (bowl (x y) 2 1 3)
             ;; the values of the names, in their order
             (bowl (y x) 1 3 2)
             (difference (x y) 5 2 3)
             (difference (y x) 5 2 -3)
             ;; a float is read as its exact value
             (half-bowl (x y) 3 1 1)
             (half-bowl (x y) 0 0 6)
             (one-tenth (x) 4 4 3602879701896397/36028797018963968)
             (+ () 4 4 0)
             (max (y) 1 4 4)))
  (let ((problem (black-bowl-problem :function function :names names)))
    (ok (eql (problem-objective-value problem (at x y)) value))
    ;; in any order of the point
    (ok (eql (problem-objective-value problem (reverse (at x y))) value))))

(deftest the-function-is-called-once-per-evaluation
  (let* ((calls '())
         (problem (black-bowl-problem :function (lambda (&rest arguments)
                                            (push arguments calls)
                                            (apply #'bowl arguments)))))
    (ok (eql (problem-objective-value problem (at 2 1)) 3))
    (ok (equal calls '((2 1))))
    (ok (eql (problem-objective-value problem (at 0 5)) 27))
    (ok (equal calls '((0 5) (2 1))))))

(deftest a-symbol-is-resolved-when-the-objective-is-evaluated
  (let ((problem (black-bowl-problem :function 'late-bound)))
    (ok (signals (setf *heuristic-sink* (problem-objective-value problem (at 1 1)))
            'undefined-function))
    (unwind-protect
         (progn
           (setf (symbol-function 'late-bound) (lambda (x y) (+ (* 10 x) y)))
           (ok (eql (problem-objective-value problem (at 4 1)) 41))
           (setf (symbol-function 'late-bound) (lambda (x y) (- x y)))
           (ok (eql (problem-objective-value problem (at 4 1)) 3)))
      (fmakunbound 'late-bound))))

(deftest-parametrize the-one-evaluator-of-every-objective
    ((objective value)
     ;; at x = 2, y = 1
     :rows '((nil nil)
             ((:maximize (+ (* 3 x) (* 2 y))) 8)
             ((:minimize (+ (* 3 x) (* 2 y) 5)) 13)
             ((:minimize (+ (* x x) (* x y) y)) 7)
             ((:lex (:maximize x) (:minimize (+ y 1/2))) (2 3/2))
             ((:minimize (:function bowl (x y))) 3)))
  (let ((problem (make-problem :variables '(x y) :objective objective)))
    (ok (equal (problem-objective-value problem (at 2 1)) value))
    ;; it is what a solution reports
    (ok (equal (solution-objective (make-solution problem :feasible :values (at 2 1)))
               value))))

(deftest the-evaluator-needs-the-whole-point
  (ok (signals (setf *heuristic-sink*
                     (problem-objective-value (black-bowl-problem) '((x . 2))))
          'optimize-error))
  (ok (signals (setf *heuristic-sink* (problem-objective-value :problem (at 2 1)))
          'type-error)))

;;; Errors

(define-condition bowl-broke (error) ())

(defun broken-bowl (x y)
  (declare (ignore x y))
  (error 'bowl-broke))

(deftest-parametrize a-value-that-is-not-a-real-number
    ((value) :rows '((:nope) (nil) (#c(1 2)) ("12") ((1 2))))
  (let* ((problem (black-bowl-problem :function (constantly value)))
         (form (second (problem-objective problem)))
         (seen nil))
    (handler-case (setf *heuristic-sink* (problem-objective-value problem (at 2 1)))
      (optimize-black-box-error (condition)
        (setf seen (list (optimize-black-box-error-form condition)
                         (optimize-black-box-error-value condition)
                         (typep condition 'optimize-error)))))
    (ok (equal seen (list form value t)))
    ;; the same from MAKE-SOLUTION, which evaluates
    (ok (signals (setf *heuristic-sink*
                       (make-solution problem :feasible :values (at 2 1)))
            'optimize-black-box-error))))

(deftest the-form-of-a-black-box-error-is-the-function-form
  (let ((seen nil))
    (handler-case (setf *heuristic-sink*
                        (problem-objective-value (black-bowl-problem :function 'list) (at 2 1)))
      (optimize-black-box-error (condition)
        (setf seen (list (optimize-black-box-error-form condition)
                         (optimize-black-box-error-value condition)))))
    (ok (equal seen '((:function list (x y)) (2 1))))))

(deftest a-condition-of-the-function-passes-through
  (ok (signals (setf *heuristic-sink*
                     (problem-objective-value (black-bowl-problem :function 'broken-bowl) (at 2 1)))
          'bowl-broke))
  (ok (signals (setf *heuristic-sink*
                     (problem-objective-value
                      (black-bowl-problem :function 'no-such-function-anywhere) (at 2 1)))
          'undefined-function)))

;;; Solutions and certificates

(deftest a-feasible-answer-to-a-black-box
  (let* ((problem (black-bowl-problem))
         (solution (make-solution problem :feasible :values (at 2 1) :bound 2)))
    (ok (eql (solution-objective solution) 3))
    (ok (eql (solution-bound solution) 2))
    (ok (eql (solution-gap solution) 1))
    (ok (equal (solution-certificate solution) '(:feasible :values ((x . 2) (y . 1)))))
    (ok (eq (check-certificate problem (solution-certificate solution)) t))
    (ok (not (solution-proven-p solution)))
    ;; a float value of the function is the solution's objective, exactly
    (ok (eql (solution-objective
              (make-solution (black-bowl-problem :function 'half-bowl) :feasible
                                                                 :values (at 0 0)))
             6))))

(deftest an-optimal-answer-to-a-black-box-has-no-duals
  ;; a backend that proves it by search may say so; what can be checked of
  ;; it is the point
  (let* ((problem (black-bowl-problem))
         (plain (make-solution problem :optimal :values (at 3 1)))
         (with-duals (make-solution problem :optimal :values (at 3 1)
                                                     :duals '((cap . 1)))))
    (dolist (solution (list plain with-duals))
      (ok (eql (solution-objective solution) 2))
      (ok (eql (solution-bound solution) 2))
      (ok (null (solution-duals solution)))
      (ok (equal (solution-certificate solution)
                 '(:feasible :values ((x . 3) (y . 1))))))
    ;; without integer variables too
    (let ((real (make-solution (make-problem :variables '(x y)
                                             :objective '(:minimize (:function bowl (x y))))
                               :optimal :values (at 3 1) :duals '())))
      (ok (null (solution-duals real)))
      (ok (equal (solution-certificate real) '(:feasible :values ((x . 3) (y . 1))))))))

(deftest-parametrize certificates-of-a-black-box-problem
    ((certificate verdict reason)
     :rows '(;; a point is a point: rows, bounds, integrality
             ((:feasible :values ((x . 3) (y . 1))) t nil)
             ((:feasible :values ((x . 0) (y . 5))) t nil)
             ((:feasible :values ((x . 5) (y . 5))) nil :infeasible-point)
             ((:feasible :values ((x . 6) (y . -1))) nil :infeasible-point)
             ((:feasible :values ((x . 5/2) (y . 1))) nil :not-integral)
             ((:feasible :values ((x . 3))) nil :malformed)
             ;; optimality of a black box has no certificate
             ((:optimal :values ((x . 3) (y . 1)) :duals ()) nil :unsupported)
             ((:optimal :values ((x . 5) (y . 5)) :duals ()) nil :unsupported)
             ((:unbounded :values ((x . 3) (y . 1)) :ray ((x . 1))) nil :unsupported)
             ((:optimal :values ((x . 3))) nil :malformed)))
  (ok (equal (multiple-value-list (check-certificate (black-bowl-problem) certificate))
             (if verdict (list t) (list nil reason)))))

(deftest infeasibility-of-a-black-box-problem-is-a-fact-about-its-rows
  ;; low: x >= 9 against (:upper x): x <= 5: once the second less once the
  ;; first reads 0 <= -4
  (let ((problem (black-bowl-problem :constraints '((:constraint low (>= x 9))))))
    (ok (eq (check-certificate problem '(:infeasible :multipliers (((:upper x) . 1) (low . -1))))
            t))
    (ok (equal (multiple-value-list
                (check-certificate problem '(:infeasible :multipliers ((cap . 1)))))
               '(nil :not-a-contradiction)))))
