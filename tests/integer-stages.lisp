(in-package #:optimize-protocol/tests)

;;; 0.5.0: integer variables through the stages (strengths, :lex), a stage
;;; that answers :FEASIBLE, sessions with integer variables, and the kind
;;; in the change stream.

(defclass unproven-backend ()
  ((unproven-from :initarg :unproven-from :initform nil :reader unproven-backend-unproven-from
                  :documentation "From this call on (the first is 1) an answer
with values is :FEASIBLE, with BOUND as its bound.")
   (bound :initarg :bound :initform nil :reader unproven-backend-bound)
   (calls :initform '() :accessor unproven-backend-calls))
  (:documentation "Declares (:linear :integer). Records (problem budget) per
call, last call first, and answers with the status and the values of the
reference backend: as :OPTIMAL, or as :FEASIBLE from the call it was told."))

(defmethod backend-capabilities ((backend unproven-backend))
  (list :linear :integer))

(defmethod backend-solve ((backend unproven-backend) problem &key budget)
  (push (list problem budget) (unproven-backend-calls backend))
  (let ((from (unproven-backend-unproven-from backend))
        (solution (solve problem :backend (make-instance 'reference-backend))))
    (ecase (solution-status solution)
      (:optimal
       (if (and from (>= (length (unproven-backend-calls backend)) from))
           (make-solution problem :feasible :values (solution-values solution)
                                            :bound (unproven-backend-bound backend))
           (make-solution problem :optimal :values (solution-values solution))))
      (:infeasible (make-solution problem :infeasible))
      (:unbounded (make-solution problem :unbounded)))))

(defun unproven-problems (backend)
  "The problems BACKEND was given, first call first."
  (reverse (mapcar #'first (unproven-backend-calls backend))))

(defun whole-soft-problem ()
  "n an integer in [0, 5]. Required: cap n <= 4. want: 2n = 5, :strong: no
integer meets it, 2 and 3 miss it by 1. more: n >= 3, :weak, picks 3.
Minimise n: nothing left to choose."
  (make-problem :variables '((n :kind :integer :lower 0 :upper 5))
                :constraints '((:constraint cap (<= n 4))
                               (:constraint want (= (* 2 n) 5) :strength :strong)
                               (:constraint more (>= n 3) :strength :weak))
                :objective '(:minimize n)))

(deftest strengths-with-integer-variables-go-through-the-stages
  (let* ((backend (make-instance 'unproven-backend))
         (problem (whole-soft-problem))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (eq (solution-problem solution) problem))
    (ok (equal (solution-values solution) '((n . 3))))
    (ok (equal (solution-violations solution) '((want . 1))))
    (ok (eql (solution-objective solution) 3))
    ;; soft rows: no single bound
    (ok (null (solution-bound solution)))
    ;; each stage is a problem of integer variables, without strengths
    (let ((stages (unproven-problems backend)))
      (ok (>= (length stages) 1))
      (ok (every (lambda (stage)
                   (equal (problem-requirements stage) '(:linear :integer)))
                 stages))
      (ok (every (lambda (stage)
                   (member 'n (problem-integer-variables stage)))
                 stages)))))

(deftest lex-with-integer-variables-goes-through-the-stages
  (let* ((backend (make-instance 'unproven-backend))
         (problem (item-problem :objective '(:lex (:maximize (+ a b c))
                                             (:minimize (+ (* 2 a) (* 3 b) c)))))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((a . 1) (b . 0) (c . 1))))
    (ok (equal (solution-objective solution) '(2 3)))
    (ok (null (solution-bound solution)))
    (ok (= 3 (length (unproven-problems backend))))
    (ok (every (lambda (stage)
                 (equal (problem-requirements stage) '(:linear :integer)))
               (unproven-problems backend)))))

(deftest a-stage-that-answers-feasible-ends-the-solve
  ;; whichever stage it is
  (let* ((unlimited (make-instance 'unproven-backend))
         (problem (whole-soft-problem))
         (stages (progn (solve problem :backend unlimited)
                   (length (unproven-backend-calls unlimited)))))
    (ok (>= stages 2))
    (loop for stage from 1 to stages
          do (let* ((backend (make-instance 'unproven-backend :unproven-from stage :bound 77))
                    (solution (solve problem :backend backend))
                    (values (solution-values solution)))
               (ok (eq (solution-status solution) :feasible))
               (ok (eq (solution-problem solution) problem))
               ;; the caller's variables, at a point of the required rows
               (ok (equal (mapcar #'car values) '(n)))
               (ok (eq t (check-certificate problem (list :feasible :values values))))
               (ok (equal (solution-certificate solution) (list :feasible :values values)))
               ;; what an answer with values has
               (ok (eql (solution-objective solution) (cdr (first values))))
               (ok (equal (solution-violations solution)
                          (solution-violations
                           (make-solution problem :optimal :values values))))
               (ok (null (solution-duals solution)))
               ;; the stage's bound is not the problem's
               (ok (null (solution-bound solution)))
               (ok (null (solution-gap solution)))
               ;; no stage after it
               (ok (= (length (unproven-backend-calls backend)) stage))
               ;; the last stage unproven: every stage before it was at its
               ;; optimum, so these are the values of the optimum
               (when (= stage stages)
                 (ok (equal values '((n . 3)))))))))

(deftest a-feasible-answer-without-stages-is-the-backend-s
  ;; nothing to stage: SOLVE returns what the backend answered
  (let* ((backend (make-instance 'unproven-backend :unproven-from 1 :bound 32/3))
         (problem (item-problem))
         (solution (solve problem :backend backend)))
    (ok (eq (solution-status solution) :feasible))
    (ok (equal (solution-values solution) '((a . 1) (b . 1) (c . 0))))
    (ok (eql (solution-bound solution) 32/3))
    (ok (eql (solution-gap solution) 5/3))
    (ok (= 1 (length (unproven-backend-calls backend))))))

(deftest a-backend-without-integer-is-refused-for-a-boolean
  ;; a Boolean requires :integer: the 0.1.0 check, nothing new
  (let ((backend (make-instance 'staging-backend)))
    (ok (signals (setf *sink* (solve (item-problem) :backend backend)) 'optimize-unsupported))
    (ok (null (staging-backend-calls backend)))
    (ok (equal (handler-case (solve (item-problem) :backend backend)
                 (optimize-unsupported (condition)
                   (optimize-unsupported-missing condition)))
               '(:integer)))))

;;; Sessions

(deftest update-treats-feasible-as-an-answer
  ;; the backend's session answers :FEASIBLE: values and delta, as :OPTIMAL
  (let ((session (stream-session)))
    (told session)
    (setf (recording-session-answers session)
          (list (cons :feasible '((z . 1) (y . 2) (x . 3)))
                (cons :feasible '((x . 3) (y . 5) (z . 1)))
                (cons :budget nil)
                (cons :optimal '((x . 3) (y . 5) (z . 0)))))
    (ok (equal (update-of session) '(((x nil 3) (y nil 2) (z nil 1)) :feasible)))
    (ok (eq (session-status session) :feasible))
    (ok (equal (session-values session) '((x . 3) (y . 2) (z . 1))))
    (ok (equal (update-of session) '(((y 2 5)) :feasible)))
    (ok (equal (update-of session) '(nil :budget)))
    (ok (equal (session-values session) '((x . 3) (y . 5) (z . 1))))
    (ok (equal (update-of session) '(((z 1 0)) :optimal)))))

(deftest a-re-solving-session-with-an-unproven-answer
  (let* ((backend (make-instance 'unproven-backend :unproven-from 2))
         (session (make-session (make-problem :variables '((n :kind :integer :lower 0 :upper 5))
                                              :constraints '((:constraint cap (<= (* 2 n) 7)))
                                              :objective '(:maximize n))
                                :backend backend)))
    (ok (equal (update-of session) '(((n nil 3)) :optimal)))
    (ok (eq (add-constraint session '(:constraint tight (<= (* 2 n) 3))) 'tight))
    (ok (equal (update-of session) '(((n 3 1)) :feasible)))
    (ok (eq (session-status session) :feasible))
    (ok (equal (session-values session) '((n . 1))))
    (ok (eq (add-variable session '(b :kind :boolean)) 'b))
    (ok (eq (add-constraint session '(:constraint both (>= (+ n b) 2))) 'both))
    (ok (equal (update-of session) '(((b nil 1)) :feasible)))
    (ok (equal (problem-variables (session-problem session))
               '((n :kind :integer :lower 0 :upper 5) (b :kind :boolean))))))

(deftest a-sessions-backend-without-integer-is-refused
  (let ((problem (make-problem :variables '((b :kind :boolean)))))
    (ok (signals (setf *sink* (make-session problem :backend (make-instance 'session-backend)))
                 'optimize-unsupported))
    ;; and a variable that would need it
    (let ((session (stream-session)))
      (told session)
      (ok (signals (setf *sink* (add-variable session '(b :kind :boolean)))
                   'optimize-unsupported))
      (ok (null (told session)))
      (ok (null (member 'b (mapcar #'variable-name
                                   (problem-variables (session-problem session)))))))))

;;; The change stream: a variable that is not real is told with its kind

(defun integer-session-backend ()
  (make-instance 'session-backend
                 :capabilities (list :linear :integer :strengths :lex :sessions)))

(deftest integer-variables-are-told-with-their-kind
  (let ((session (make-session
                  (make-problem :variables '(x
                                             (n :kind :integer :lower 0 :upper 3)
                                             (b :kind :boolean)
                                             (m :kind :integer)
                                             (c :kind :boolean :lower 1)
                                             (y :kind :real :lower 0))
                                :constraints '((:constraint pick (<= (+ n b c) 3))))
                  :backend (integer-session-backend))))
    (ok (equal (told session)
               '(;; a real variable: as in 0.2.0
                 (:add-variable x)
                 ;; the kind as declared, then the bound rows as before
                 (:add-variable n :integer)
                 (:add-row (:lower n) >= ((n . 1)) 0 nil)
                 (:add-row (:upper n) <= ((n . 1)) 3 nil)
                 ;; a Boolean's 0 and 1 are rows
                 (:add-variable b :boolean)
                 (:add-row (:lower b) >= ((b . 1)) 0 nil)
                 (:add-row (:upper b) <= ((b . 1)) 1 nil)
                 (:add-variable m :integer)
                 (:add-variable c :boolean)
                 (:add-row (:lower c) >= ((c . 1)) 1 nil)
                 (:add-row (:upper c) <= ((c . 1)) 1 nil)
                 (:add-variable y)
                 (:add-row (:lower y) >= ((y . 1)) 0 nil)
                 (:add-row pick <= ((n . 1) (b . 1) (c . 1)) 3 nil))))
    ;; added later: the same
    (ok (eq (add-variable session '(d :kind :boolean :upper 0)) 'd))
    (ok (equal (told session)
               '((:add-variable d :boolean)
                 (:add-row (:lower d) >= ((d . 1)) 0 nil)
                 (:add-row (:upper d) <= ((d . 1)) 0 nil))))
    (ok (eq (add-variable session '(k :kind :integer)) 'k))
    (ok (equal (told session) '((:add-variable k :integer))))
    (ok (eq (add-variable session '(w :kind :real)) 'w))
    (ok (equal (told session) '((:add-variable w))))
    ;; removed: its bound rows first, then the variable, without a kind
    (ok (eq t (remove-variable session 'd)))
    (let ((changes (told session)))
      (ok (= 3 (length changes)))
      (ok (equal (third changes) '(:remove-variable d)))
      (ok (null (set-exclusive-or (butlast changes)
                                  '((:remove-row (:lower d)) (:remove-row (:upper d)))
                                  :test #'equal))))
    (ok (eq t (remove-variable session 'k)))
    (ok (equal (told session) '((:remove-variable k))))))
