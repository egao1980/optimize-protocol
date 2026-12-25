(in-package #:optimize-protocol/tests)

;;; 0.7.0, moves: the neighbours of a point as data. APPLY-MOVE, the four
;;; built-in sources with every draw pinned, sources that are functions and
;;; objects, DEFAULT-MOVES.
;;;
;;; The draws below are worked from the words of the seeds (tests/random.lisp):
;;; (random-integer source n) is floor(w * n / 2^64).
;;;   seed 0: below 3: 2; below 2, 2: 1 0; below 5, 4: 4 1; below 2, 12, 2: 1 5 0
;;;   seed 1: below 3: 1; below 2, 2: 1 1; below 5, 4: 2 2; below 2, 12, 2: 1 8 1
;;;   seed 3: below 3: 0; below 2, 2: 0 1; below 5, 4: 0 2; below 2, 12, 2: 0 8 1

(defun moves-problem ()
  "Booleans a b c (in that order), integers n m, reals x (from 1 to 4: a
span of 3) and y (no bounds: a span of 1). Declared a b n m x y c, so the
integer and Boolean variables in order are a b n m c."
  (make-problem :variables '((a :kind :boolean) (b :kind :boolean)
                             (n :kind :integer :lower 0 :upper 5) (m :kind :integer)
                             (x :lower 1 :upper 4) y (c :kind :boolean))
                :constraints '((:constraint cap (<= (+ a b c) 2)))
                :objective '(:maximize (+ a n x))))

(defun moves-point ()
  (list (cons 'a 0) (cons 'b 1) (cons 'n 2) (cons 'm -3)
        (cons 'x 1) (cons 'y 1/2) (cons 'c 1)))

(defun moved (changes)
  "MOVES-POINT with the values of CHANGES, ((name . value) ...)."
  (loop for (name . value) in (moves-point)
        for change = (assoc name changes)
        collect (cons name (if change (cdr change) value))))

;;; APPLY-MOVE

(deftest-parametrize a-move-applied
    ((move changes)
     :rows '(((:set a 1) ((a . 1)))
             ((:set y 7) ((y . 7)))
             ;; numbers are read as rationals
             ((:set y 0.25d0) ((y . 1/4)))
             ((:step n 1) ((n . 3)))
             ((:step n -2) ((n . 0)))
             ((:step y 0.5d0) ((y . 1)))
             ;; the move is checked, not the point: bounds, rows and kinds
             ;; are not looked at
             ((:step x -1/2) ((x . 1/2)))
             ((:step m 5/2) ((m . -1/2)))
             ((:set a 7) ((a . 7)))
             ((:set c 1) ((c . 1)))
             ((:swap a b) ((a . 1) (b . 0)))
             ((:swap n y) ((n . 1/2) (y . 2)))
             ((:swap a a) ())
             ;; a composition goes from left to right
             ((:moves) ())
             ((:moves (:set a 1)) ((a . 1)))
             ((:moves (:set a 1) (:step a 1) (:swap a c)) ((a . 1) (c . 2)))
             ((:moves (:moves (:step n 1)) (:step n 1)) ((n . 4)))
             ((:moves (:swap a b) (:swap a b)) ())))
  (ok (equal (apply-move (moves-problem) (moves-point) move)
             (moved changes))))

(deftest a-move-gives-a-fresh-point-in-declaration-order
  (let* ((point (moves-point))
         (after (apply-move (moves-problem) point '(:set a 1))))
    (ok (equal point (moves-point)))
    (ok (not (eq after point)))
    (ok (loop for entry in after never (member entry point :test #'eq))))
  ;; whatever order the point came in
  (ok (equal (apply-move (moves-problem) (reverse (moves-point)) '(:step n 1))
             (moved '((n . 3))))))

(deftest a-value-no-move-touches-is-kept
  (let* ((point (moved '((y . 0.5d0) (x . 2.0d0))))
         (after (apply-move (moves-problem) point '(:set a 1))))
    (ok (eql (cdr (assoc 'y after)) 0.5d0))
    (ok (eql (cdr (assoc 'x after)) 2.0d0)))
  ;; a step reads the value it adds to as a rational
  (let ((after (apply-move (moves-problem) (moved '((y . 0.5d0))) '(:step y 1))))
    (ok (eql (cdr (assoc 'y after)) 3/2))))

(deftest-parametrize what-is-not-a-move
    ((move form)
     :rows '(((:set q 1) (:set q 1))
             ((:step q 1) (:step q 1))
             ((:swap a q) (:swap a q))
             ((:swap q a) (:swap q a))
             ((:set a :one) (:set a :one))
             ((:step a nil) (:step a nil))
             ((:set a #c(1 1)) (:set a #c(1 1)))
             ((:set a) (:set a))
             ((:set a 1 2) (:set a 1 2))
             ((:step a) (:step a))
             ((:swap a) (:swap a))
             ((:swap a b c) (:swap a b c))
             ((:jump a 1) (:jump a 1))
             (:set :set)
             (nil nil)
             (42 42)
             ;; the inner move of a composition
             ((:moves (:set a 1) (:set q 1)) (:set q 1))
             ((:moves (:moves (:hop a))) (:hop a))
             ((:moves a) a)))
  (let ((seen :none))
    (handler-case (setf *heuristic-sink* (apply-move (moves-problem) (moves-point) move))
      (optimize-syntax-error (condition)
        (setf seen (optimize-syntax-error-form condition))))
    (ok (equal seen form))))

(deftest a-move-needs-the-whole-point
  (ok (signals (setf *heuristic-sink*
                     (apply-move (moves-problem) (rest (moves-point)) '(:set c 0)))
          'optimize-error))
  (ok (signals (setf *heuristic-sink*
                     (apply-move :problem (moves-point) '(:set c 0)))
          'type-error)))

;;; The built-in sources

(deftest-parametrize a-built-in-source-proposes
    ((source seed move next)
     ;; NEXT is the word of the seed after the draws the source made
     :rows '(;; one draw over the Booleans a b c; c and b are 1, a is 0
             (:flip 0 (:set c 0) 7960286522194355700)
             (:flip 1 (:set b 0) 13757245211066428519)
             (:flip 3 (:set a 1) 12918135221727111561)
             ;; one draw over the integers n m, one for the sign: 0 up, 1 down
             (:step 0 (:step m 1) 487617019471545679)
             (:step 1 (:step m -1) 17911839290282890590)
             (:step 3 (:step n -1) 11307387092600937729)
             ;; i below 5 over a b n m c, j below 4 over the others
             (:swap 0 (:swap c b) 487617019471545679)
             (:swap 1 (:swap n m) 17911839290282890590)
             (:swap 3 (:swap a m) 11307387092600937729)
             ;; one draw over the reals x y, a scale below 12, a sign:
             ;; span / 2^k, the span of x being 3 and of y 1
             (:nudge 0 (:step y 1/32) 17909611376780542444)
             (:nudge 1 (:step y -1/256) 8196980753821780235)
             (:nudge 3 (:step x -3/256) 1344154044715485647)))
  (let ((random (make-random-source seed))
        (point (moves-point)))
    (ok (equal (propose-move source (moves-problem) point random) move))
    (ok (eql (random-integer random *two-64*) next))
    ;; a proposal changes nothing
    (ok (equal point (moves-point)))))

(deftest-parametrize more-swaps
    ((seed move)
     ;; below 5, then below 4: seed 4 gives 2 3, seed 5 gives 1 3, seed 6
     ;; gives 3 1; j counts over the variables other than the i-th
     :rows '((4 (:swap n c)) (5 (:swap b c)) (6 (:swap m b))))
  (ok (equal (propose-move :swap (moves-problem) (moves-point) (make-random-source seed))
             move)))

(deftest a-proposal-is-a-move-of-the-problem
  ;; whatever the seed, what a built-in source proposes can be applied
  (let ((problem (moves-problem)))
    (dolist (source '(:flip :step :swap :nudge))
      (ok (loop for seed from 10 below 40
                always (let ((move (propose-move source problem (moves-point)
                                                 (make-random-source seed))))
                         (and (consp move)
                              (= (length (apply-move problem (moves-point) move)) 7))))))))

(deftest a-flip-reads-the-value
  (let ((problem (make-problem :variables '((b :kind :boolean)))))
    (flet ((flip (value)
             (propose-move :flip problem (list (cons 'b value)) (make-random-source 0))))
      (ok (equal (flip 1) '(:set b 0)))
      (ok (equal (flip 0) '(:set b 1)))
      (ok (equal (flip 1.0d0) '(:set b 0)))
      ;; anything that is not 1 becomes 1
      (ok (equal (flip 1/2) '(:set b 1)))
      (ok (equal (flip 3) '(:set b 1))))))

(deftest-parametrize the-span-of-a-nudge
    ((variable move)
     ;; seed 3 on one real variable: the scale is 8, the sign is down
     :rows '(((x :lower 1 :upper 4) (:step x -3/256))
             ((x :lower -2 :upper 2) (:step x -1/64))
             (x (:step x -1/256))
             ((x :lower 1) (:step x -1/256))
             ((x :upper 4) (:step x -1/256))
             ;; bounds that meet leave no span: 1
             ((x :lower 2 :upper 2) (:step x -1/256))))
  (ok (equal (propose-move :nudge (make-problem :variables (list variable))
                           '((x . 2)) (make-random-source 3))
             move)))

(deftest-parametrize a-source-without-a-move-draws-nothing
    ((source variables)
     :rows '((:flip (x (n :kind :integer)))
             (:step (x (b :kind :boolean)))
             (:nudge ((n :kind :integer) (b :kind :boolean)))
             ;; a swap needs two
             (:swap (x (n :kind :integer)))
             (:swap (x (b :kind :boolean)))
             (:swap (x))
             (:flip ())
             (:step ())
             (:swap ())
             (:nudge ())))
  (let* ((problem (make-problem :variables variables))
         (point (loop for variable in variables
                      collect (cons (variable-name variable) 0)))
         (random (make-random-source 0)))
    (ok (null (propose-move source problem point random)))
    (ok (eql (random-integer random *two-64*) 16294208416658607535))))

;;; Other sources

(deftest a-function-is-a-source
  (let* ((calls '())
         (source (lambda (problem values random)
                   (push (list problem values random) calls)
                   (list :set 'a (random-integer random 2))))
         (problem (moves-problem))
         (point (moves-point))
         (random (make-random-source 0)))
    ;; called with the three arguments; its value is the move
    (ok (equal (propose-move source problem point random) '(:set a 1)))
    (ok (= (length calls) 1))
    (ok (eq (first (first calls)) problem))
    (ok (eq (second (first calls)) point))
    (ok (eq (third (first calls)) random))
    (ok (null (propose-move (constantly nil) problem point random)))))

(defclass doubling-source ()
  ((name :initarg :name :reader doubling-source-name))
  (:documentation "A problem's own neighbourhood, as an object: the move
that doubles one variable."))

(defmethod propose-move ((source doubling-source) problem values random)
  (declare (ignore problem random))
  (let ((name (doubling-source-name source)))
    (list :step name (cdr (assoc name values)))))

(deftest an-object-with-a-method-is-a-source
  (let ((move (propose-move (make-instance 'doubling-source :name 'n)
                            (moves-problem) (moves-point) (make-random-source 0))))
    (ok (equal move '(:step n 2)))
    (ok (equal (apply-move (moves-problem) (moves-point) move) (moved '((n . 4)))))))

(deftest-parametrize a-symbol-that-names-no-source
    ((source) :rows '((:jump) (:flips) (nil) (flip)))
  (let ((seen :none))
    (handler-case (setf *heuristic-sink*
                        (propose-move source (moves-problem) (moves-point)
                                      (make-random-source 0)))
      (optimize-syntax-error (condition)
        (setf seen (optimize-syntax-error-form condition))))
    (ok (eq seen source))))

;;; DEFAULT-MOVES

(deftest-parametrize the-default-moves-follow-the-kinds
    ((variables moves)
     :rows '(((x) (:nudge))
             (((b :kind :boolean)) (:flip))
             (((n :kind :integer)) (:step))
             ((x (n :kind :integer)) (:step :nudge))
             ((x (b :kind :boolean)) (:flip :nudge))
             (((n :kind :integer) (b :kind :boolean)) (:flip :step))
             ((x (n :kind :integer :lower 0 :upper 3) y (b :kind :boolean)) (:flip :step :nudge))
             (() ())))
  (ok (equal (default-moves (make-problem :variables variables)) moves)))

(deftest default-moves-of-the-moves-problem
  (ok (equal (default-moves (moves-problem)) '(:flip :step :nudge)))
  (ok (signals (setf *heuristic-sink* (default-moves '(x y))) 'type-error)))
