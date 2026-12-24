(in-package #:optimize-protocol/tests)

;;; The 0.3.0 problem: :violation, the kind of each level. NIL and :absolute
;;; are 0.2.0; :squared makes the total of a level the sum of weight times
;;; the square of the violation. What a row is violated by does not change.

(defun pull-problem (&optional (violation '((:weak :squared))))
  "x free. Soft: cap x <= 2, (:strong 3); a x = 0, :weak; b x = 6, (:weak 2).
At x = 4 the rows are violated by 2, 4 and 2: the strong level by 3 * 2 = 6,
or 3 * 2^2 = 12 squared; the weak level by 4 + 2 * 2 = 8, or 4^2 + 2 * 2^2 = 24
squared."
  (make-problem :variables '(x)
                :constraints '((:constraint cap (<= x 2) :strength (:strong 3))
                               (:constraint a (= x 0) :strength :weak)
                               (:constraint b (= x 6) :strength (:weak 2)))
                :violation violation))

;;; problem-violation

(deftest-parametrize violation-of-a-problem
    ((keys violation)
     :rows '(;; none given, NIL, :absolute: 0.2.0
             (()
              ((:strong . :absolute) (:medium . :absolute) (:weak . :absolute)))
             ((:violation nil)
              ((:strong . :absolute) (:medium . :absolute) (:weak . :absolute)))
             ((:violation :absolute)
              ((:strong . :absolute) (:medium . :absolute) (:weak . :absolute)))
             ;; :squared: every level
             ((:violation :squared)
              ((:strong . :squared) (:medium . :squared) (:weak . :squared)))
             ;; per level; a level the list does not name is :absolute
             ((:violation ((:weak :squared)))
              ((:strong . :absolute) (:medium . :absolute) (:weak . :squared)))
             ((:violation ((:strong :squared) (:weak :absolute)))
              ((:strong . :squared) (:medium . :absolute) (:weak . :absolute)))
             ;; every level in force, strongest first, whatever the order of
             ;; the list
             ((:violation ((:weak :squared) (:strong :squared)))
              ((:strong . :squared) (:medium . :absolute) (:weak . :squared)))
             ((:violation ((:weak :absolute) (:medium :squared) (:strong :absolute)))
              ((:strong . :absolute) (:medium . :squared) (:weak . :absolute)))
             ;; the problem's own levels
             ((:levels (must wish))
              ((must . :absolute) (wish . :absolute)))
             ((:levels (must wish) :violation :squared)
              ((must . :squared) (wish . :squared)))
             ((:levels (must wish) :violation ((wish :squared)))
              ((must . :absolute) (wish . :squared)))
             ((:levels (only) :violation ((only :squared)))
              ((only . :squared)))))
  (ok (equal (problem-violation (apply #'make-problem :variables '(x) keys))
             violation)))

(deftest-parametrize make-problem-refuses-violations
    ((levels violation)
     :rows (list
            ;; a kind other than the two
            '(nil :cubed)
            '(nil :square)
            '(nil t)
            '(nil 2)
            '(nil "squared")
            '(nil ((:weak :cubed)))
            '(nil ((:weak nil)))
            '(nil ((:weak 2)))
            ;; a level the problem does not have
            '(nil ((:huge :squared)))
            '(nil ((:required :squared)))
            '(nil ((nil :squared)))
            '(nil ((wish :squared)))
            '((must wish) ((:weak :squared)))
            '((must wish) ((must :squared) (:strong :squared)))
            ;; a level named twice
            '(nil ((:weak :squared) (:weak :squared)))
            '(nil ((:weak :squared) (:strong :absolute) (:weak :absolute)))
            '((must wish) ((wish :absolute) (wish :squared)))
            ;; a malformed entry
            '(nil (:weak :squared))
            '(nil (:weak))
            '(nil ((:weak)))
            '(nil ((:weak :squared :squared)))
            '(nil ((:weak . :squared)))
            '(nil ((:weak :squared) :strong))
            '(nil ((:weak :squared) . :strong))
            '(nil (((:weak) :squared)))))
  ;; the nearest violation that is one
  (ok (problem-violation (make-problem :variables '(x) :levels levels :violation :squared)))
  (ok (signals (make-problem :variables '(x) :levels levels :violation violation)
               'optimize-syntax-error)))

(deftest a-syntax-error-of-a-violation-has-its-readers
  (let ((condition (syntax-error-from
                    (lambda () (make-problem :variables '(x) :violation '((:huge :squared)))))))
    (ok (typep condition 'optimize-syntax-error))
    (ok (stringp (optimize-syntax-error-reason condition)))
    (ok (stringp (princ-to-string condition)))))

;;; problem-form and read-problem

(deftest problem-form-ends-with-the-violation-given
  ;; after the levels, when they were given
  (ok (equal (problem-form (make-problem :variables '(x)
                                         :constraints '((:constraint c (= x 1) :strength wish))
                                         :levels '(must wish)
                                         :violation '((wish :squared))))
             '(:problem :variables (x)
               :constraints ((:constraint c (= x 1) :strength wish))
               :objective nil
               :levels (must wish)
               :violation ((wish :squared)))))
  ;; without levels
  (ok (equal (problem-form (make-problem :variables '(x) :violation :squared))
             '(:problem :variables (x) :constraints nil :objective nil :violation :squared)))
  ;; as given: :absolute is given, and so is a list that changes nothing
  (ok (equal (problem-form (make-problem :variables '(x) :violation :absolute))
             '(:problem :variables (x) :constraints nil :objective nil :violation :absolute)))
  (ok (equal (problem-form (make-problem :variables '(x)
                                         :violation '((:weak :absolute) (:strong :squared))))
             '(:problem :variables (x) :constraints nil :objective nil
               :violation ((:weak :absolute) (:strong :squared)))))
  ;; only when a non-NIL one was given: a 0.2.0 problem has the form it had
  (ok (equal (problem-form (make-problem :variables '(x) :violation nil))
             '(:problem :variables (x) :constraints nil :objective nil)))
  (ok (equal (problem-form (make-problem :variables '(x) :levels '(a b)))
             '(:problem :variables (x) :constraints nil :objective nil :levels (a b))))
  (ok (equal (problem-form (soft-problem)) (problem-form (read-problem (problem-form (soft-problem))))))
  (ok (not (member :violation (problem-form (soft-problem))))))

(deftest read-problem-takes-violation
  ;; keys in any order
  (let ((problem (read-problem '(:problem
                                 :violation ((wish :squared))
                                 :levels (must wish)
                                 :constraints ((:constraint c (= x 1) :strength (wish 2)))
                                 :variables (x)))))
    (ok (equal (problem-violation problem) '((must . :absolute) (wish . :squared))))
    (ok (equal (problem-requirements problem) '(:linear :strengths :quadratic)))
    ;; the form is written in the fixed order of keys
    (ok (equal (problem-form problem)
               '(:problem :variables (x)
                 :constraints ((:constraint c (= x 1) :strength (wish 2)))
                 :objective nil
                 :levels (must wish)
                 :violation ((wish :squared))))))
  (ok (equal (problem-violation (read-problem '(:problem :variables (x) :violation :squared)))
             '((:strong . :squared) (:medium . :squared) (:weak . :squared))))
  ;; :violation NIL is no violation given
  (ok (equal (problem-form (read-problem '(:problem :variables (x) :violation nil)))
             '(:problem :variables (x) :constraints nil :objective nil)))
  ;; what make-problem refuses
  (ok (signals (read-problem '(:problem :variables (x) :violation :cubed))
               'optimize-syntax-error))
  (ok (signals (read-problem '(:problem :variables (x) :violation ((:huge :squared))))
               'optimize-syntax-error))
  (ok (signals (read-problem '(:problem :variables (x) :levels (a b)
                               :violation ((:weak :squared))))
               'optimize-syntax-error))
  ;; a key given twice, a key without a value
  (ok (signals (read-problem '(:problem :variables (x) :violation :squared :violation :squared))
               'optimize-syntax-error))
  (ok (signals (read-problem '(:problem :variables (x) :violation))
               'optimize-syntax-error)))

(defun round-trips-0.3.0-p (problem)
  (let ((again (read-problem (problem-form problem))))
    (and (equal (problem-form again) (problem-form problem))
         (equal (problem-violation again) (problem-violation problem))
         (equal (problem-levels again) (problem-levels problem))
         (equal (problem-rows again) (problem-rows problem))
         (equal (problem-soft-rows again) (problem-soft-rows problem))
         (equal (problem-objective-stages again) (problem-objective-stages problem))
         (equal (problem-requirements again) (problem-requirements problem)))))

(deftest round-trip-with-and-without-violation
  (ok (round-trips-0.3.0-p (pull-problem)))
  (ok (round-trips-0.3.0-p (pull-problem :squared)))
  (ok (round-trips-0.3.0-p (pull-problem :absolute)))
  (ok (round-trips-0.3.0-p (pull-problem nil)))
  (ok (round-trips-0.3.0-p (pull-problem '((:strong :squared) (:weak :absolute)))))
  (ok (round-trips-0.3.0-p
       (make-problem :variables '((x :lower 0) y)
                     :constraints '((<= (+ x y) 9)
                                    (:constraint s (= x y) :strength (wish 1/2)))
                     :objective '(:lex (:minimize (square (- x 1))) (:maximize y))
                     :levels '(must wish)
                     :violation '((wish :squared) (must :absolute)))))
  ;; a 0.2.0 problem round-trips as it did
  (ok (round-trips-0.3.0-p (soft-problem)))
  (ok (round-trips-0.3.0-p (make-problem))))

(deftest-parametrize round-trip-of-generated-problems-with-squared-levels
    ((seed) :rows (loop for seed from 0 below 20 collect (list seed)))
  (ok (round-trips-0.3.0-p (random-squared-problem seed)))
  (ok (round-trips-0.3.0-p (random-quadratic-problem seed))))

;;; restrict-problem

(deftest restriction-keeps-the-violation
  (let* ((problem (pull-problem '((:weak :squared) (:strong :absolute))))
         (restricted (restrict-problem problem '(a cap))))
    (ok (equal (mapcar #'first (problem-soft-rows restricted)) '(cap a)))
    (ok (equal (problem-violation restricted) (problem-violation problem)))
    (ok (equal (problem-form restricted)
               '(:problem :variables (x)
                 :constraints ((:constraint cap (<= x 2) :strength (:strong 3))
                               (:constraint a (= x 0) :strength :weak))
                 :objective nil
                 :violation ((:weak :squared) (:strong :absolute)))))
    (ok (equal (problem-requirements restricted) '(:linear :strengths :quadratic)))
    ;; without the rows of the squared level nothing quadratic is left,
    ;; and the violation is still the problem's
    (let ((strong-only (restrict-problem problem '(cap))))
      (ok (equal (problem-violation strong-only) (problem-violation problem)))
      (ok (equal (problem-requirements strong-only) '(:linear :strengths)))))
  ;; levels and violation together
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint c (= x 1) :strength wish)
                                               (:constraint r (<= x 5)))
                                :levels '(must wish)
                                :violation :squared))
         (restricted (restrict-problem problem '(r))))
    (ok (equal (problem-form restricted)
               '(:problem :variables (x) :constraints ((:constraint r (<= x 5)))
                 :objective nil :levels (must wish) :violation :squared)))))

;;; violations and totals

(deftest-parametrize violations-are-amounts-and-totals-follow-the-kind
    ((violation x violations totals)
     :rows '(;; see PULL-PROBLEM for x = 4
             (nil 4 ((cap . 2) (a . 4) (b . 2)) (6 0 8))
             (:absolute 4 ((cap . 2) (a . 4) (b . 2)) (6 0 8))
             (((:weak :squared)) 4 ((cap . 2) (a . 4) (b . 2)) (6 0 24))
             (((:strong :squared)) 4 ((cap . 2) (a . 4) (b . 2)) (12 0 8))
             (:squared 4 ((cap . 2) (a . 4) (b . 2)) (12 0 24))
             ;; x = 1/2: cap holds; (1/2)^2 + 2 (11/2)^2 = 243/4
             (((:weak :squared)) 1/2 ((a . 1/2) (b . 11/2)) (0 0 243/4))
             (:absolute 1/2 ((a . 1/2) (b . 11/2)) (0 0 23/2))
             ;; x = -3: 3^2 + 2 * 9^2 = 171
             (:squared -3 ((a . 3) (b . 9)) (0 0 171))
             ;; x = 6: 3 * 4^2 = 48, 6^2 = 36
             (:squared 6 ((cap . 4) (a . 6)) (48 0 36))
             ;; a violation below 1 gets smaller when squared
             (:squared 1/3 ((a . 1/3) (b . 17/3)) (0 0 193/3))))
  (let ((problem (pull-problem violation))
        (values (list (cons 'x x))))
    ;; unchanged: not squared, not weighted
    (ok (equal (problem-violations problem values) violations))
    (ok (equal (problem-violation-totals problem values) totals))))

(deftest squared-totals-of-soft-inequalities
  ;; lo: x >= 4, (:weak 1/2); hi: x <= 2, :weak. A row is violated by what
  ;; 0.2.0 says; a squared level sums weight times its square
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint lo (>= x 4) :strength (:weak 1/2))
                                              (:constraint hi (<= x 2) :strength :weak))
                               :violation :squared)))
    (ok (equal (problem-violations problem '((x . 1))) '((lo . 3))))
    (ok (equal (problem-violation-totals problem '((x . 1))) '(0 0 9/2)))
    ;; x = 3: both by 1
    (ok (equal (problem-violations problem '((x . 3))) '((lo . 1) (hi . 1))))
    (ok (equal (problem-violation-totals problem '((x . 3))) '(0 0 3/2)))
    ;; x = 7: hi by 5
    (ok (equal (problem-violation-totals problem '((x . 7))) '(0 0 25)))))

(deftest squared-totals-have-one-entry-per-level
  (let ((problem (make-problem :variables '(x)
                               :constraints '((:constraint c (= x 1) :strength b))
                               :levels '(a b c d)
                               :violation '((b :squared) (d :squared)))))
    (ok (equal (problem-violation-totals problem '((x . 4))) '(0 9 0 0))))
  ;; no soft rows
  (ok (equal (problem-violation-totals (make-problem :variables '(x) :violation :squared)
                                       '((x . 4)))
             '(0 0 0))))

(deftest solution-violations-are-amounts
  ;; make-solution computes the violations as before: not squared
  (let* ((problem (pull-problem :squared))
         (solution (make-solution problem :optimal :values '((x . 4)))))
    (ok (equal (solution-violations solution) '((cap . 2) (a . 4) (b . 2))))
    (ok (equal (problem-violation-totals problem (solution-values solution)) '(12 0 24)))))
