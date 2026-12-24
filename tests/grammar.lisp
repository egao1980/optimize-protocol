(in-package #:optimize-protocol/tests)

;;; The 0.1.0 grammar: expressions, variables, constraints, objectives.

;;; linear-form

(deftest-parametrize linear-form-accepts
    ((expression terms constant)
     :rows (list
            ;; numbers and names
            '(3 () 3)
            '(-7/2 () -7/2)
            '(x ((x . 1)) 0)
            ;; +
            '((+) () 0)
            '((+ x) ((x . 1)) 0)
            '((+ x 1 y 2) ((x . 1) (y . 1)) 3)
            ;; terms in order of first occurrence, coefficients summed
            '((+ y x y) ((y . 2) (x . 1)) 0)
            ;; -
            '((- x) ((x . -1)) 0)
            '((- 5) () -5)
            '((- 10 x 1) ((x . -1)) 9)
            ;; no zero coefficients
            '((- x x) () 0)
            '((+ x y (- x)) ((y . 1)) 0)
            '((* 0 x) () 0)
            ;; *: at most one factor with a variable, constants fold
            '((*) () 1)
            '((* 2 3) () 6)
            '((* 2 x) ((x . 2)) 0)
            '((* x 3) ((x . 3)) 0)
            '((* 2 (+ 1 1) x) ((x . 4)) 0)
            '((* 2 (+ x 3)) ((x . 2)) 6)
            '((* -1 (- x y)) ((x . -1) (y . 1)) 0)
            ;; /: constant divisors
            '((/ x 2) ((x . 1/2)) 0)
            '((/ (+ x 4) 2 2) ((x . 1/4)) 1)
            '((/ 1 3) () 1/3)
            '((/ x (+ 1 1)) ((x . 1/2)) 0)
            ;; nested: 2 (x - y/2) + 3 (y + 1) = 2x + 2y + 3
            '((+ (* 2 (- x (/ y 2))) (* 3 (+ y 1))) ((x . 2) (y . 2)) 3)
            ;; floats are read as rationals
            '(0.5d0 () 1/2)
            '((* 0.25 x) ((x . 1/4)) 0)
            '((+ (* 1.5d0 x) 2.5) ((x . 3/2)) 5/2)
            ;; exactly the float's value, not the decimal it was written as
            (list 0.1 '() (rational 0.1))
            (list '(* 0.1d0 x) (list (cons 'x (rational 0.1d0))) 0)))
  (ok (equal (values-of (lambda () (linear-form expression)))
             (list terms constant))))

(deftest a-float-is-its-exact-value
  ;; what the table above relies on: 0.1 is not 1/10
  (ok (/= (rational 0.1) 1/10))
  (ok (/= (rational 0.1d0) 1/10))
  (ok (/= (rational 0.1) (rational 0.1d0))))

(deftest-parametrize linear-form-refuses
    ((expression)
     :rows (list
            ;; not linear
            '((* x y))
            '((* x x))
            '((* 2 x (+ y 1)))
            '((/ 1 x))
            '((/ x y))
            '((+ 1 (* x (- y 2))))
            ;; division by zero, written or folded
            '((/ x 0))
            '((/ x (- 1 1)))
            '((/ 3 0))
            ;; unknown operators; quadratic terms arrive with OP2
            '((square x))
            '((expt x 2))
            '((foo))
            '((1 2))
            '((+ x (square y)))
            ;; - and / need an argument
            '((-))
            '((/))
            ;; not a name, not a real number
            '(nil)
            '(:x)
            '("x")
            '(#c(1 2))
            '((+ x :y))
            '((+ x "1"))
            '((* 2 #c(0 1)))))
  (ok (signals (linear-form expression) 'optimize-syntax-error)))

#+sbcl
(deftest linear-form-refuses-float-infinity
  (ok (signals (linear-form sb-ext:double-float-positive-infinity)
               'optimize-syntax-error))
  (ok (signals (linear-form sb-ext:single-float-negative-infinity)
               'optimize-syntax-error))
  (ok (signals (linear-form (list '+ 'x sb-ext:double-float-negative-infinity))
               'optimize-syntax-error))
  (ok (signals (make-problem :variables (list (list 'x :upper sb-ext:double-float-positive-infinity)))
               'optimize-syntax-error)))

(deftest syntax-error-readers
  (let ((condition (syntax-error-from (lambda () (linear-form '(square x))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (typep condition 'optimize-error))
    (ok (typep condition 'error))
    (ok (equal (optimize-syntax-error-form condition) '(square x)))
    (ok (stringp (optimize-syntax-error-reason condition)))
    ;; it prints
    (ok (stringp (princ-to-string condition))))
  (let ((condition (syntax-error-from (lambda () (linear-form #c(1 2))))))
    (ok (eql (optimize-syntax-error-form condition) #c(1 2)))
    (ok (stringp (optimize-syntax-error-reason condition))))
  (let ((condition (syntax-error-from (lambda () (linear-form "x")))))
    (ok (equal (optimize-syntax-error-form condition) "x"))))

;;; variables

(deftest-parametrize variable-readers
    ((variable name lower upper kind)
     :rows '((x x nil nil :real)
             ((x) x nil nil :real)
             ((width :lower 0) width 0 nil :real)
             ((x :upper 5) x nil 5 :real)
             ((x :upper 2 :lower -1) x -1 2 :real)
             ((x :lower nil :upper nil) x nil nil :real)
             ((x :lower 0.5d0 :upper 0.75) x 1/2 3/4 :real)
             ((x :lower 4 :upper 1) x 4 1 :real)
             ((n :kind :integer) n nil nil :integer)
             ((n :lower 0 :kind :integer :upper 9) n 0 9 :integer)
             ((x :kind :real) x nil nil :real)))
  (ok (eq (variable-name variable) name))
  (ok (eql (variable-lower variable) lower))
  (ok (eql (variable-upper variable) upper))
  (ok (eq (variable-kind variable) kind)))

;;; make-problem

(deftest-parametrize make-problem-refuses-variables
    ((variables)
     :rows (list
            ;; names: symbols, not NIL, not keywords
            '((nil))
            '((:k))
            '(("x"))
            '((3))
            '(((nil :lower 0)))
            '(((:k :lower 0)))
            ;; duplicates
            '((x x))
            '((x (x :lower 0)))
            '(((x :lower 0) y (x :upper 1)))
            ;; keys and kinds; :boolean arrives with OP3
            '(((x :foo 1)))
            '(((x :strength :strong)))
            '(((x :kind :boolean)))
            '(((x :kind :complex)))
            '(((x :lower)))
            ;; bounds are real numbers or NIL
            '(((x :lower "a")))
            '(((x :upper y)))
            '(((x :lower #c(1 1))))))
  (ok (signals (make-problem :variables variables) 'optimize-syntax-error)))

(deftest-parametrize make-problem-refuses-constraints
    ((constraints)
     :rows (list
            ;; a relation has exactly two expressions
            '(((<= x)))
            '(((<= x 1 2)))
            '(((=)))
            ;; and is one of <= >= =
            '(((< x 1)))
            '(((> x 1)))
            '(((/= x 1)))
            '((x))
            '((5))
            '((nil))
            ;; expressions are checked
            '(((<= (* x y) 1)))
            '(((<= (square x) 1)))
            '(((>= 1 (/ 1 x))))
            ;; a name that is not declared
            '(((<= z 1)))
            '(((= (+ x y) (* 2 w))))
            ;; ids: a non-NIL symbol or a non-negative integer
            '(((:constraint nil (<= x 1))))
            '(((:constraint -1 (<= x 1))))
            '(((:constraint 1.5 (<= x 1))))
            '(((:constraint "a" (<= x 1))))
            '(((:constraint (a) (<= x 1))))
            ;; ids are distinct, explicit and positional together
            '(((:constraint a (<= x 1)) (:constraint a (>= x 0))))
            '(((:constraint 1 (<= x 1)) (<= y 2)))
            '(((<= x 1) (:constraint 0 (<= y 2))))
            '(((:constraint 7 (<= x 1)) (:constraint 7 (<= y 2))))
            ;; the shape (:constraint id relation); strengths arrive with OP1
            '(((:constraint a)))
            '(((:constraint a (<= x 1) :strength :strong)))
            '(((:constraint a (<= x 1) :strength :required)))
            '(((:constraint a (<= x 1) (<= y 1))))
            '(((:constraint a x)))))
  (ok (signals (make-problem :variables '(x y) :constraints constraints)
               'optimize-syntax-error)))

(deftest-parametrize make-problem-refuses-objectives
    ((objective)
     :rows (list
            '((:lex (:minimize x) (:minimize y)))
            '((:minimize (square x)))
            '((:minimize (+ (* 1/2 (square x)) y)))
            '((:minimize (* x y)))
            '((:minimize x y))
            '((:minimize))
            '((:minimise x))
            '((minimize x))
            '(x)
            '(:minimize)
            '((:minimize z))
            '((:maximize (+ x w)))))
  (ok (signals (make-problem :variables '(x y) :objective objective)
               'optimize-syntax-error)))

(deftest make-problem-keeps-the-forms
  (let* ((variables '(left (width :lower 0) gap))
         (constraints '((:constraint min-width (>= width 200))
                        (<= (+ left width) 800)
                        (:constraint 7 (= gap 8))
                        (:constraint :cap (<= gap 100))))
         (objective '(:minimize (+ left gap)))
         (problem (make-problem :variables variables
                                :constraints constraints
                                :objective objective)))
    (ok (equal (problem-variables problem) variables))
    (ok (equal (problem-constraints problem) constraints))
    (ok (equal (problem-objective problem) objective))
    (ok (equal (problem-form problem)
               (list :problem :variables variables
                              :constraints constraints
                              :objective objective)))
    ;; ids: explicit, else the 0-based position
    (ok (equal (mapcar #'first (problem-rows problem))
               '(min-width 1 7 :cap (:lower width))))))

(deftest make-problem-defaults
  (let ((problem (make-problem)))
    (ok (null (problem-variables problem)))
    (ok (null (problem-constraints problem)))
    (ok (null (problem-objective problem)))
    (ok (null (problem-rows problem)))
    (ok (equal (problem-form problem)
               '(:problem :variables nil :constraints nil :objective nil)))))

(deftest make-problem-accepts-what-is-not-syntax
  ;; lower > upper is an infeasible problem, not a syntax error
  (ok (make-problem :variables '((x :lower 4 :upper 1))))
  ;; a constant row, true or false
  (ok (make-problem :variables '(x) :constraints '((<= 1 0) (= 2 2))))
  ;; an integer variable is data in 0.1.0
  (ok (make-problem :variables '((n :kind :integer))))
  ;; explicit integer ids that do not meet a position
  (ok (make-problem :variables '(x)
                    :constraints '((:constraint 1 (<= x 1)) (:constraint 0 (>= x 0)))))
  ;; a variable no row mentions
  (ok (make-problem :variables '(x y) :constraints '((<= x 1)) :objective '(:maximize x))))
