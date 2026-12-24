(in-package #:optimize-protocol/tests)

;;; Sessions in 0.3.0: a session's problem keeps its :violation, a wish
;;; follows the kind of its level, and :quadratic is checked as any
;;; capability, at MAKE-SESSION and at the change that would require it.
;;; The helpers are those of sessions.lisp and session-backend.lisp.

(defun share-problem ()
  "Two panels share a width of 100: total left + right = 100. Each wants to
be 80 wide, :weak, and the weak level is squared: (l - 80)^2 + (r - 80)^2 on
l + r = 100 is least at (50 50)."
  (make-problem :variables '((left :lower 0) (right :lower 0))
                :constraints '((:constraint total (= (+ left right) 100))
                               (:constraint wide-left (= left 80) :strength :weak)
                               (:constraint wide-right (= right 80) :strength :weak))
                :violation :squared))

(defun unsupported-from (thunk)
  "The OPTIMIZE-UNSUPPORTED that calling THUNK signals, or NIL when it
returns."
  (handler-case (progn (funcall thunk) nil)
    (optimize-unsupported (condition) condition)))

;;; session-problem

(deftest a-session-keeps-the-violation
  (let ((session (make-session (share-problem) :backend (make-instance 'reference-backend))))
    (ok (equal (session-form session)
               '(:problem
                 :variables ((left :lower 0) (right :lower 0))
                 :constraints ((:constraint total (= (+ left right) 100))
                               (:constraint wide-left (= left 80) :strength :weak)
                               (:constraint wide-right (= right 80) :strength :weak))
                 :objective nil
                 :violation :squared)))
    (ok (equal (problem-violation (session-problem session))
               '((:strong . :squared) (:medium . :squared) (:weak . :squared))))
    (ok (equal (problem-requirements (session-problem session))
               '(:linear :strengths :quadratic)))
    ;; through the changes
    (add-constraint session '(:constraint cap (<= left 40)))
    (add-variable session 'spare)
    (remove-constraint session 'wide-right)
    (ok (equal (session-form session)
               '(:problem
                 :variables ((left :lower 0) (right :lower 0) spare)
                 :constraints ((:constraint total (= (+ left right) 100))
                               (:constraint wide-left (= left 80) :strength :weak)
                               (:constraint cap (<= left 40)))
                 :objective nil
                 :violation :squared)))
    ;; data: it reads back
    (ok (equal (problem-form (read-problem (session-form session))) (session-form session))))
  ;; with the levels, as given
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint c (= x 1) :strength wish))
                                             :levels '(must wish)
                                             :violation '((wish :squared)))
                               :backend (make-instance 'reference-backend))))
    (ok (equal (session-form session)
               '(:problem :variables (x)
                 :constraints ((:constraint c (= x 1) :strength wish))
                 :objective nil
                 :levels (must wish)
                 :violation ((wish :squared)))))
    (ok (equal (problem-violation (session-problem session))
               '((must . :absolute) (wish . :squared)))))
  ;; a 0.2.0 session has the form it had
  (ok (not (member :violation (session-form (split-session))))))

;;; the re-solving session with a squared level

(deftest a-session-with-a-squared-level
  (let ((session (make-session (share-problem) :backend (make-instance 'reference-backend))))
    (ok (equal (update-of session) '(((left nil 50) (right nil 50)) :optimal)))
    ;; a required row: left = 40 is the nearest it gets to 80
    (ok (eq (add-constraint session '(:constraint cap (<= left 40))) 'cap))
    (ok (equal (update-of session) '(((left 50 40) (right 50 60)) :optimal)))
    ;; without it, and with a second wish for the left panel, twice as
    ;; heavy: 3 (l - 80)^2 + (r - 80)^2 with r = 100 - l,
    ;; 6 (l - 80) + 2 (l - 20) = 0 at l = 65
    (ok (eq t (remove-constraint session 'cap)))
    (ok (eq (add-constraint session '(:constraint more (= left 80) :strength (:weak 2))) 'more))
    (ok (equal (update-of session) '(((left 40 65) (right 60 35)) :optimal)))
    (ok (equal (solution-violations
                (make-solution (session-problem session) :optimal
                               :values (session-values session)))
               '((wide-left . 15) (wide-right . 45) (more . 15))))
    ;; nothing changed: nothing moves
    (ok (equal (update-of session) '(nil :optimal)))))

(deftest a-wish-follows-the-kind-of-its-level
  ;; a: x = 0, :weak, the weak level squared. A wish for 6 at :weak shares
  ;; the error with it: x^2 + (x - 6)^2 is least at 3
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint a (= x 0) :strength :weak))
                                             :violation '((:weak :squared)))
                               :backend (make-instance 'reference-backend))))
    (ok (equal (update-of session) '(((x nil 0)) :optimal)))
    (ok (eq (add-edit-variable session 'x :weak) 'x))
    (ok (eql (suggest-value session 'x 6) 6))
    (ok (equal (session-form session)
               '(:problem :variables (x)
                 :constraints ((:constraint a (= x 0) :strength :weak)
                               (:constraint (:edit x) (= x 6) :strength :weak))
                 :objective nil
                 :violation ((:weak :squared)))))
    (ok (equal (update-of session) '(((x 0 3)) :optimal)))
    ;; a later suggestion: x^2 + (x - 1)^2 at 1/2
    (ok (eql (suggest-value session 'x 1) 1))
    (ok (equal (update-of session) '(((x 3 1/2)) :optimal)))
    ;; with a weight: x^2 + 2 (x - 6)^2, 2x + 4 (x - 6) = 0 at 4
    (ok (eq t (remove-edit-variable session 'x)))
    (ok (eq (add-edit-variable session 'x '(:weak 2)) 'x))
    (ok (eql (suggest-value session 'x 6) 6))
    (ok (equal (update-of session) '(((x 1/2 4)) :optimal)))
    ;; at :strong, which is absolute and stronger, the wish is met
    (ok (eq t (remove-edit-variable session 'x)))
    (ok (eq (add-edit-variable session 'x) 'x))
    (ok (eql (suggest-value session 'x 6) 6))
    (ok (equal (update-of session) '(((x 4 6)) :optimal)))))

(deftest a-session-with-a-quadratic-objective
  ;; the objective of a session does not change: KKT-PROBLEM, (1 1); without
  ;; right, x goes to 3
  (let ((session (make-session (kkt-problem) :backend (make-instance 'reference-backend))))
    (ok (equal (getf (rest (session-form session)) :objective)
               '(:minimize (+ (square (- x 3)) (square (- y 2))))))
    (ok (equal (update-of session) '(((x nil 1) (y nil 1)) :optimal)))
    (ok (eq t (remove-constraint session 'right)))
    (ok (equal (update-of session) '(((x 1 3)) :optimal)))
    ;; a variable of the objective is in use
    (let ((condition (session-error-from (lambda () (remove-variable session 'y)))))
      (ok (typep condition 'optimize-session-error))
      (ok (eq (optimize-session-error-reason condition) :variable-in-use)))
    (ok (equal (getf (rest (session-form session)) :objective)
               '(:minimize (+ (square (- x 3)) (square (- y 2))))))))

;;; make-session checks the backend as solve does

(deftest-parametrize make-session-refuses-a-backend-without-quadratic
    ((sessions-p capabilities problem-keys missing)
     :rows '(;; a backend with :SESSIONS declares what the problem requires
             (t (:linear :strengths :lex :sessions)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :violation :squared)
              (:quadratic))
             (t (:linear :sessions)
              (:variables (x) :objective (:minimize (square x)))
              (:quadratic))
             (t (:linear :sessions)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :violation ((:weak :squared)))
              (:strengths :quadratic))
             ;; a backend without :SESSIONS: the checks of SOLVE
             (nil (:linear)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :violation :squared)
              (:quadratic))
             (nil (:linear :strengths :lex)
              (:variables (x) :objective (:lex (:minimize x) (:minimize (square x))))
              (:quadratic))))
  (let* ((backend (if sessions-p
                      (make-instance 'session-backend :capabilities capabilities)
                      (make-instance 'recording-backend :capabilities capabilities)))
         (problem (apply #'make-problem problem-keys))
         (refusal (refusal-of (lambda () (make-session problem :backend backend)))))
    (destructuring-bind (&optional condition restarts) refusal
      (ok (typep condition 'optimize-unsupported))
      (ok (not (typep condition 'optimize-non-convex)))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) missing))
      ;; USE-BACKEND only
      (ok (equal restarts '(t nil))))
    ;; before the backend makes a session, and without a solve
    (if sessions-p
        (ok (null (session-backend-sessions backend)))
        (ok (null (recording-backend-calls backend))))))

(deftest-parametrize make-session-refuses-a-problem-that-is-not-convex
    ((sessions-p capabilities missing)
     :rows '((t (:linear :quadratic :strengths :lex :sessions) (:nonconvex))
             (t (:linear :sessions) (:quadratic :nonconvex))
             (nil (:linear :quadratic) (:nonconvex))
             (nil (:linear) (:quadratic :nonconvex))))
  (let* ((backend (if sessions-p
                      (make-instance 'session-backend :capabilities capabilities)
                      (make-instance 'recording-backend :capabilities capabilities)))
         (problem (saddle-problem))
         (refusal (refusal-of (lambda () (make-session problem :backend backend)))))
    (destructuring-bind (&optional condition restarts) refusal
      (ok (typep condition 'optimize-non-convex))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) missing))
      (ok (eql (optimize-non-convex-objective condition) 0))
      (ok (minusp (curvature-along problem 0 (optimize-non-convex-direction condition))))
      ;; USE-BACKEND only: a session is of the problem it was given
      (ok (equal restarts '(t nil))))
    (if sessions-p
        (ok (null (session-backend-sessions backend)))
        (ok (null (recording-backend-calls backend))))))

(deftest use-backend-for-a-quadratic-session
  ;; to a backend that declares :quadratic: the re-solving session
  (let* ((lacking (make-instance 'session-backend))
         (reference (make-instance 'reference-backend))
         (session (handler-bind ((optimize-unsupported
                                   (lambda (condition) (use-backend reference condition))))
                    (make-session (share-problem) :backend lacking))))
    (ok (typep session 'session))
    (ok (eq (session-backend session) reference))
    (ok (null (session-backend-sessions lacking)))
    (ok (equal (update-of session) '(((left nil 50) (right nil 50)) :optimal))))
  ;; a problem that is not convex, to a backend with :nonconvex, checked again
  (let* ((convex-only (make-instance 'recording-backend :capabilities (list :linear :quadratic)))
         (heuristic (make-instance 'recording-backend
                                   :capabilities (list :linear :quadratic :nonconvex)))
         (session (handler-bind ((optimize-non-convex
                                   (lambda (condition) (use-backend heuristic condition))))
                    (make-session (saddle-problem) :backend convex-only))))
    (ok (typep session 'session))
    (ok (eq (session-backend session) heuristic))
    ;; and still no solve
    (ok (null (recording-backend-calls heuristic)))))

;;; a backend with :SESSIONS and :quadratic

(deftest a-sessions-backend-reads-the-kinds-from-the-problem
  (let* ((backend (make-instance 'session-backend
                                 :capabilities (list :linear :strengths :lex :quadratic
                                                     :sessions)))
         (problem (make-problem :variables '(x)
                                :constraints '((:constraint a (= x 0) :strength :weak)
                                               (:constraint b (= x 6) :strength (:strong 2)))
                                :violation '((:weak :squared))))
         (session (make-session problem :backend backend)))
    (ok (typep session 'recording-session))
    ;; the problem it was given has the kinds
    (ok (equal (problem-violation (first (session-backend-problems backend)))
               '((:strong . :absolute) (:medium . :absolute) (:weak . :squared))))
    ;; the change stream is unchanged: a row has its level and its weight
    (ok (equal (told session)
               '((:add-variable x)
                 (:add-row a = ((x . 1)) 0 :weak 1)
                 (:add-row b = ((x . 1)) 6 :strong 2))))
    ;; a row of the squared level is a row like another
    (ok (eq (add-constraint session '(:constraint c (<= x 2) :strength (:weak 3))) 'c))
    (ok (equal (told session) '((:add-row c <= ((x . 1)) 2 :weak 3))))
    (ok (equal (problem-violation (session-problem session))
               '((:strong . :absolute) (:medium . :absolute) (:weak . :squared))))))

;;; a change that would make :quadratic required

(deftest a-change-that-needs-quadratic-on-a-sessions-backend
  ;; the weak level is squared and has no row yet: nothing is required
  (let* ((backend (make-instance 'session-backend))
         (form '(:problem :variables (x) :constraints ((:constraint c (<= x 5)))
                 :objective nil :violation ((:weak :squared))))
         (session (make-session (read-problem form) :backend backend)))
    (ok (typep session 'recording-session))
    (ok (equal (told session) '((:add-variable x) (:add-row c <= ((x . 1)) 5 nil))))
    ;; a soft row of the squared level
    (let ((condition (unsupported-from
                      (lambda ()
                        (add-constraint session '(:constraint s (= x 1) :strength :weak))))))
      (ok (typep condition 'optimize-unsupported))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) '(:quadratic))))
    ;; the session is as it was, and was told nothing
    (ok (null (told session)))
    (ok (equal (session-form session) form))
    ;; a row of an absolute level is taken
    (ok (eq (add-constraint session '(:constraint s (= x 1) :strength :strong)) 's))
    (ok (equal (told session) '((:add-row s = ((x . 1)) 1 :strong 1))))))

(deftest a-wish-that-needs-quadratic-on-a-sessions-backend
  ;; an edit variable of a squared level: refused, when it is added or when
  ;; its first value is suggested
  (let* ((backend (make-instance 'session-backend))
         (form '(:problem :variables (x) :constraints ((:constraint c (<= x 5)))
                 :objective nil :violation ((:weak :squared))))
         (session (make-session (read-problem form) :backend backend)))
    (told session)
    (let ((condition (unsupported-from
                      (lambda ()
                        (add-edit-variable session 'x :weak)
                        (suggest-value session 'x 3)))))
      (ok (typep condition 'optimize-unsupported))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) '(:quadratic))))
    (ok (null (told session)))
    (ok (equal (session-form session) form)))
  ;; of an absolute level: as 0.2.0
  (let* ((backend (make-instance 'session-backend))
         (session (make-session (make-problem :variables '(x) :violation '((:weak :squared)))
                                :backend backend)))
    (told session)
    (ok (eq (add-edit-variable session 'x :strong) 'x))
    (ok (eql (suggest-value session 'x 3) 3))
    (ok (equal (told session) '((:add-row (:edit x) = ((x . 1)) 3 :strong 1))))))

(deftest a-change-that-needs-quadratic-on-a-re-solving-session
  ;; a backend without :SESSIONS and without :quadratic: as for any
  ;; capability, and :strengths is still never missing
  (let* ((backend (make-instance 'staging-backend))
         (session (make-session (make-problem :variables '(x)
                                              :constraints '((:constraint c (<= x 5))
                                                             (:constraint s (= x 8)
                                                              :strength :strong))
                                              :violation '((:weak :squared)))
                                :backend backend)))
    (ok (equal (update-of session) '(((x nil 5)) :optimal)))
    (let* ((before (session-state session))
           (condition (unsupported-from
                       (lambda ()
                         (add-constraint session '(:constraint a (= x 0) :strength :weak))))))
      (ok (typep condition 'optimize-unsupported))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) '(:quadratic)))
      (ok (equal (session-state session) before)))
    ;; what it can take is taken
    (ok (eq (add-constraint session '(:constraint a (= x 0) :strength :medium)) 'a))
    (ok (equal (update-of session) '(nil :optimal))))
  ;; with :quadratic the same change is taken: s: x = 8 leaves x = 5, and
  ;; the weak rows a: x = 0 and b: x = 2 have no say left
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint c (<= x 5))
                                                            (:constraint s (= x 8)
                                                             :strength :strong))
                                             :violation '((:weak :squared)))
                               :backend (quadratic-staging-backend))))
    (ok (eq (add-constraint session '(:constraint a (= x 0) :strength :weak)) 'a))
    (ok (equal (update-of session) '(((x nil 5)) :optimal)))
    ;; without s the squared level decides: x^2 + (x - 2)^2 at 1
    (ok (eq (add-constraint session '(:constraint b (= x 2) :strength :weak)) 'b))
    (ok (eq t (remove-constraint session 's)))
    (ok (equal (update-of session) '(((x 5 1)) :optimal)))))
