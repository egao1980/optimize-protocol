(in-package #:optimize-protocol/tests)

;;; Sessions on a backend without :SESSIONS: the protocol's re-solving
;;; session over the reference backend. Every operation, every reason of
;;; OPTIMIZE-SESSION-ERROR, SESSION-PROBLEM as data, deltas, statuses.

(defun split-problem ()
  "Two panels share a width of 100: total left + right = 100, the bare
relation at position 1 left >= 20, both at least 0, and even: left = right,
:weak. Every optimum used in this file is the only one: |left - right| =
|2 left - 100| is least at left = 50 alone, and with a bound or a wish on
left it is least at the point of the allowed interval nearest to 50, or to
the wish."
  (make-problem :variables '((left :lower 0) (right :lower 0))
                :constraints '((:constraint total (= (+ left right) 100))
                               (>= left 20)
                               (:constraint even (= left right) :strength :weak))))

(defun split-session (&optional (backend (make-instance 'reference-backend)))
  (make-session (split-problem) :backend backend))

(defun session-form (session)
  (problem-form (session-problem session)))

(defun update-of (session &rest keys)
  "What UPDATE returns, as a list: (delta status)."
  (multiple-value-list (apply #'update session keys)))

(defun session-error-from (thunk)
  "The OPTIMIZE-SESSION-ERROR that calling THUNK signals, or NIL when it
returns."
  (handler-case (progn (funcall thunk) nil)
    (optimize-session-error (condition) condition)))

(defun session-state (session)
  "What an operation that signals must leave as it was."
  (list (session-form session)
        (session-edit-variables session)
        (session-values session)
        (session-status session)))

;;; make-session

(deftest make-session-does-not-solve
  (let* ((backend (make-instance 'plain-backend))
         (session (split-session backend)))
    (ok (typep session 'session))
    (ok (eq (session-backend session) backend))
    (ok (zerop (plain-backend-solves backend)))
    ;; no answer yet
    (ok (null (session-status session)))
    (ok (null (session-values session)))
    (ok (equal (values-of (lambda () (session-value session 'left))) '(nil nil)))
    (ok (null (session-edit-variables session)))
    ;; UPDATE is what solves
    (ok (equal (update-of session) '(((left nil 50) (right nil 50)) :optimal)))
    (ok (plusp (plain-backend-solves backend)))))

(deftest make-session-takes-the-backend-as-solve-does
  ;; the default backend
  (let* ((backend (make-instance 'reference-backend))
         (session (let ((*optimize-backend* backend))
                    (make-session (split-problem)))))
    (ok (eq (session-backend session) backend)))
  ;; none
  (let ((*optimize-backend* nil))
    (ok (signals (make-session (split-problem)) 'optimize-no-backend)))
  ;; USE-BACKEND gives the session its backend
  (let* ((backend (make-instance 'reference-backend))
         (restart-seen nil)
         (session (let ((*optimize-backend* nil))
                    (handler-bind ((optimize-no-backend
                                     (lambda (condition)
                                       (declare (ignore condition))
                                       (setf restart-seen (and (find-restart 'use-backend) t))
                                       (use-backend backend))))
                      (make-session (split-problem))))))
    (ok restart-seen)
    (ok (typep session 'session))
    (ok (eq (session-backend session) backend))))

(deftest make-session-checks-the-backend-as-solve-does
  ;; a backend without :SESSIONS: the checks of SOLVE. :integer is missing
  (let* ((backend (make-instance 'staging-backend))
         (problem (make-problem :variables '((n :kind :integer))
                                :constraints '((:constraint c (= n 3) :strength :weak))))
         (condition (handler-case (progn (make-session problem :backend backend) nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (eq (optimize-unsupported-backend condition) backend))
    (ok (equal (optimize-unsupported-missing condition) '(:integer)))
    ;; USE-BACKEND, checked again
    (let* ((capable (make-instance 'recording-backend :capabilities (list :linear :integer)))
           (session (handler-bind ((optimize-unsupported
                                     (lambda (condition) (use-backend capable condition))))
                      (make-session problem :backend backend))))
      (ok (typep session 'session))
      (ok (eq (session-backend session) capable))
      ;; and still no solve
      (ok (null (recording-backend-calls capable)))))
  ;; strengths and :lex are never missing there: sessions work on every backend
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint c (= x 3) :strength :weak))
                                             :objective '(:lex (:minimize x)))
                               :backend (make-instance 'reference-backend))))
    (ok (typep session 'session))
    (ok (equal (update-of session) '(((x nil 3)) :optimal)))))

(deftest a-refused-session-offers-use-backend-for-its-condition
  ;; optimize-protocol#22, #2: a problem with a Boolean variable, on a backend
  ;; without :INTEGER. Inside the handler the restart is there, and it belongs
  ;; to the condition: an unrelated one does not see it (CLHS 9.1.4.2.2)
  (let ((problem (make-problem :variables '((a :kind :boolean))))
        (capable (make-instance 'recording-backend :capabilities (list :linear :integer)))
        (offered nil)
        (unrelated t))
    (let ((session (handler-bind
                       ((optimize-unsupported
                          (lambda (condition)
                            (setf offered (and (member 'use-backend (compute-restarts condition)
                                                       :key #'restart-name)
                                               t)
                                  unrelated (find-restart 'use-backend
                                                          (make-condition 'simple-error)))
                            (use-backend capable condition))))
                     (make-session problem :backend (make-instance 'staging-backend)))))
      (ok offered)
      (ok (null unrelated))
      (ok (eq (session-backend session) capable)))))

;;; session-problem

(deftest session-problem-is-the-problem-as-data
  ;; without levels and without an objective
  (ok (equal (session-form (split-session))
             '(:problem
               :variables ((left :lower 0) (right :lower 0))
               :constraints ((:constraint total (= (+ left right) 100))
                             (:constraint 1 (>= left 20))
                             (:constraint even (= left right) :strength :weak))
               :objective nil)))
  ;; every constraint is written (:constraint id relation), with :strength
  ;; as given when it is soft; the objective and the levels are the initial ones
  (let* ((problem (make-problem :variables '(x (y :lower 0 :upper 10))
                                :constraints '((<= (+ x y) 4)
                                               (:constraint firm (>= x -5) :strength :required)
                                               (:constraint want (= x 3) :strength (wish 2))
                                               (>= y 1))
                                :objective '(:lex (:minimize x) (:maximize y))
                                :levels '(must wish)))
         (session (make-session problem :backend (make-instance 'reference-backend)))
         (as-it-stands (session-problem session)))
    (ok (equal (problem-form as-it-stands)
               '(:problem
                 :variables (x (y :lower 0 :upper 10))
                 :constraints ((:constraint 0 (<= (+ x y) 4))
                               (:constraint firm (>= x -5))
                               (:constraint want (= x 3) :strength (wish 2))
                               (:constraint 3 (>= y 1)))
                 :objective (:lex (:minimize x) (:maximize y))
                 :levels (must wish))))
    ;; the same problem, in rows
    (ok (equal (problem-rows as-it-stands) (problem-rows problem)))
    (ok (equal (problem-soft-rows as-it-stands) (problem-soft-rows problem)))
    (ok (equal (problem-objective-stages as-it-stands) (problem-objective-stages problem)))
    (ok (equal (problem-levels as-it-stands) '(must wish)))
    ;; data: it reads back
    (ok (equal (problem-form (read-problem (problem-form as-it-stands)))
               (problem-form as-it-stands)))))

(deftest session-problem-follows-the-changes
  (let ((session (split-session)))
    (add-variable session '(gap :lower 5 :upper 15))
    (add-constraint session '(:constraint roomy (>= (+ left gap) 30) :strength (:medium 3)))
    (add-constraint session '(<= left 90))
    (add-constraint session '(:constraint said (<= right 95) :strength :required))
    (add-variable session 'spare)
    (add-edit-variable session 'right '(:weak 1/2))
    (add-edit-variable session 'left)
    (suggest-value session 'left 70)
    (suggest-value session 'right 25)
    (remove-constraint session 1)
    ;; the edit variables in order of adding, each with its strength as
    ;; given and its wish
    (ok (equal (session-edit-variables session)
               '((right (:weak 1/2) 25) (left :strong 70))))
    ;; the variables in order of declaration, then of adding; the initial
    ;; constraints in order, then the added ones in order of adding; then
    ;; one per edit variable with a wish, in order of ADD-EDIT-VARIABLE
    (ok (equal (session-form session)
               '(:problem
                 :variables ((left :lower 0) (right :lower 0) (gap :lower 5 :upper 15) spare)
                 :constraints ((:constraint total (= (+ left right) 100))
                               (:constraint even (= left right) :strength :weak)
                               (:constraint roomy (>= (+ left gap) 30) :strength (:medium 3))
                               (:constraint 2 (<= left 90))
                               (:constraint said (<= right 95))
                               (:constraint (:edit right) (= right 25) :strength (:weak 1/2))
                               (:constraint (:edit left) (= left 70) :strength :strong))
                 :objective nil)))
    ;; the initial problem is not touched
    (ok (equal (problem-form (split-problem))
               '(:problem
                 :variables ((left :lower 0) (right :lower 0))
                 :constraints ((:constraint total (= (+ left right) 100))
                               (>= left 20)
                               (:constraint even (= left right) :strength :weak))
                 :objective nil)))))

;;; update: deltas, values, statuses

(deftest update-returns-what-changed
  (let ((session (split-session)))
    ;; the first update: every variable, from no value
    (ok (equal (update-of session) '(((left nil 50) (right nil 50)) :optimal)))
    (ok (eq (session-status session) :optimal))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (values-of (lambda () (session-value session 'right))) '(50 t)))
    (ok (equal (values-of (lambda () (session-value session 'nope))) '(nil nil)))
    ;; nothing changed: an empty delta
    (ok (equal (update-of session) '(nil :optimal)))
    ;; a change moves nothing before the next update
    (ok (eql (add-constraint session '(<= left 40)) 2))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (update-of session) '(((left 50 40) (right 50 60)) :optimal)))
    (ok (equal (session-values session) '((left . 40) (right . 60))))
    ;; a change that moves nothing: an empty delta
    (add-constraint session '(:constraint loose (<= left 80)))
    (ok (equal (update-of session) '(nil :optimal)))
    (ok (eq t (remove-constraint session 2)))
    (ok (equal (update-of session) '(((left 40 50) (right 60 50)) :optimal)))))

(deftest update-lists-only-the-variables-that-moved
  (let ((session (split-session)))
    (update session)
    ;; a new variable has no value until the next update, and its first
    ;; value comes from NIL; the others did not move
    (ok (eq (add-variable session '(gap :lower 5 :upper 15)) 'gap))
    (ok (equal (values-of (lambda () (session-value session 'gap))) '(nil nil)))
    (ok (eq (add-constraint session '(:constraint g (= gap 8))) 'g))
    (ok (equal (update-of session) '(((gap nil 8)) :optimal)))
    (ok (equal (session-values session) '((left . 50) (right . 50) (gap . 8))))
    ;; only gap moves, in declaration order among the others
    (remove-constraint session 'g)
    (add-constraint session '(:constraint g (= gap 9)))
    (ok (equal (update-of session) '(((gap 8 9)) :optimal)))
    (add-constraint session '(<= left 30))
    (remove-constraint session 'g)
    (add-constraint session '(:constraint g (= gap 6)))
    (ok (equal (update-of session) '(((left 50 30) (right 50 70) (gap 9 6)) :optimal)))))

(deftest an-infeasible-update-keeps-the-values
  (let ((session (split-session)))
    (update session)
    ;; a change never signals because the problem became infeasible
    (ok (eq (add-constraint session '(:constraint narrow (<= left 10))) 'narrow))
    (ok (equal (update-of session) '(nil :infeasible)))
    (ok (eq (session-status session) :infeasible))
    ;; the last answer that worked is still there
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (values-of (lambda () (session-value session 'left))) '(50 t)))
    (ok (equal (update-of session) '(nil :infeasible)))
    ;; the core, by constraint id: left >= 20 against left <= 10
    (ok (equal (values-of (lambda () (session-infeasible-core session))) '((1 narrow) t)))
    (ok (equal (values-of (lambda () (session-infeasible-core session :minimal nil)))
               (values-of (lambda ()
                            (infeasible-core (session-problem session)
                                             :backend (session-backend session)
                                             :minimal nil)))))
    ;; once the conflict is gone the session answers again; the delta is
    ;; against the values it kept
    (remove-constraint session 'narrow)
    (add-constraint session '(:constraint narrow (<= left 45)))
    (ok (equal (update-of session) '(((left 50 45) (right 50 55)) :optimal)))
    (ok (eq (session-status session) :optimal))
    (ok (equal (values-of (lambda () (session-infeasible-core session))) '(nil nil))))
  ;; infeasible from the first update: no values
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint lo (>= x 5))
                                                            (:constraint hi (<= x 3))
                                                            (:constraint s (= x 4) :strength :weak)))
                               :backend (make-instance 'reference-backend))))
    (ok (equal (update-of session) '(nil :infeasible)))
    (ok (null (session-values session)))
    (ok (equal (values-of (lambda () (session-infeasible-core session))) '((lo hi) t)))
    (remove-constraint session 'lo)
    ;; s: x = 4 cannot be met under hi: x <= 3; 3 is nearest
    (ok (equal (update-of session) '(((x nil 3)) :optimal)))))

(deftest an-unbounded-update-keeps-the-values
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint c (>= x 1)))
                                             :objective '(:minimize x))
                               :backend (make-instance 'reference-backend))))
    (ok (equal (update-of session) '(((x nil 1)) :optimal)))
    (remove-constraint session 'c)
    (ok (equal (update-of session) '(nil :unbounded)))
    (ok (eq (session-status session) :unbounded))
    (ok (equal (session-values session) '((x . 1))))
    ;; no integer id so far: the first bare relation is 0
    (ok (eql (add-constraint session '(>= x 3)) 0))
    (ok (equal (update-of session) '(((x 1 3)) :optimal)))))

(deftest budget-in-update
  (let ((session (split-session)))
    ;; every solve takes a step
    (ok (equal (update-of session :budget 0) '(nil :budget)))
    (ok (eq (session-status session) :budget))
    (ok (null (session-values session)))
    ;; the session is still usable
    (ok (equal (update-of session :budget 1000000) '(((left nil 50) (right nil 50)) :optimal)))
    (add-constraint session '(<= left 40))
    (ok (equal (update-of session :budget 0) '(nil :budget)))
    ;; the values stay
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    ;; STORE-VALUE goes on to the answer
    (let* ((signals 0)
           (answer (handler-bind ((optimize-budget-exceeded
                                    (lambda (condition)
                                      (incf signals)
                                      (store-value 1000000 condition))))
                     (update-of session :budget 0))))
      (ok (equal answer '(((left 50 40) (right 50 60)) :optimal)))
      (ok (>= signals 1)))
    (ok (eq (session-status session) :optimal))))

(deftest session-solution-is-the-answer-of-the-last-update
  (let ((session (split-session)))
    (ok (null (session-solution session)) "nothing before the first update")
    (update session)
    (let ((solution (session-solution session)))
      (ok (eq (solution-status solution) :optimal))
      (ok (equal (solution-values solution) (session-values session)))
      (ok (solution-exact-p solution))
      (ok (equal (problem-form (solution-problem solution)) (session-form session)))
      (ok (eq solution (session-solution session)) "it does not solve again"))
    (testing "a change: the problem has no answer until the next update"
      (add-edit-variable session 'left)
      (ok (session-solution session) "an edit without a wish changes nothing")
      (suggest-value session 'left 70)
      (ok (null (session-solution session)))
      (update session)
      (ok (equal (solution-values (session-solution session)) '((left . 70) (right . 30)))))
    (testing "every kind of change"
      (flet ((gone-after (change)
               (update session)
               (funcall change)
               (null (session-solution session))))
        (ok (gone-after (lambda () (remove-edit-variable session 'left))))
        (ok (gone-after (lambda () (add-variable session 'gap))))
        (ok (gone-after (lambda () (remove-variable session 'gap))))
        (ok (gone-after (lambda () (add-constraint session '(:constraint cap (<= left 40))))))
        (ok (gone-after (lambda () (remove-constraint session 'cap))))))
    (testing "an infeasible answer has no values, and a certificate"
      (add-constraint session '(<= left 10))
      (update session)
      (let ((solution (session-solution session)))
        (ok (eq (solution-status solution) :infeasible))
        (ok (null (solution-values solution)))
        (ok (session-values session) "the session keeps the ones before")
        (ok (check-certificate (session-problem session) (solution-certificate solution)))))))

;;; constraints

(deftest add-constraint-returns-the-id
  (let ((session (split-session)))
    ;; a bare relation: the smallest non-negative integer greater than every
    ;; integer id the session has had. The initial problem has 1 (a position).
    (ok (eql (add-constraint session '(<= left 90)) 2))
    (ok (eql (add-constraint session '(<= left 91)) 3))
    ;; an explicit id is returned as it is
    (ok (eq (add-constraint session '(:constraint cap (<= left 92))) 'cap))
    (ok (eql (add-constraint session '(:constraint 7 (<= left 93) :strength :weak)) 7))
    (ok (equal (add-constraint session '(:constraint (:edit right) (>= right 5) :strength :medium))
               '(:edit right)))
    ;; an explicit integer id counts
    (ok (eql (add-constraint session '(<= left 94)) 8))
    ;; so does one that was removed: has had
    (ok (eq t (remove-constraint session 8)))
    (ok (eq t (remove-constraint session 7)))
    (ok (eql (add-constraint session '(<= left 95)) 9))
    (ok (equal (mapcar #'second (problem-constraints (session-problem session)))
               '(total 1 even 2 3 cap (:edit right) 9))))
  ;; a session with no integer id starts at 0
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint a (<= x 1))))
                               :backend (make-instance 'reference-backend))))
    (ok (eql (add-constraint session '(>= x 0)) 0))
    (ok (eql (add-constraint session '(>= x -1)) 1))))

(deftest remove-constraint-takes-any-constraint-id
  (let ((session (split-session)))
    (add-constraint session '(:constraint (:edit right) (>= right 5) :strength :medium))
    ;; an initial one, by its position; a soft one; one with an (:edit name) id
    (ok (eq t (remove-constraint session 1)))
    (ok (eq t (remove-constraint session 'even)))
    (ok (eq t (remove-constraint session (list :edit 'right))))
    (ok (equal (session-form session)
               '(:problem
                 :variables ((left :lower 0) (right :lower 0))
                 :constraints ((:constraint total (= (+ left right) 100)))
                 :objective nil)))
    ;; gone: unknown from now on
    (ok (signals (remove-constraint session 1) 'optimize-session-error))))

;;; variables

(deftest add-and-remove-variables
  (let ((session (split-session)))
    (update session)
    (ok (eq (add-variable session 'free) 'free))
    (ok (eq (add-variable session '(gap :lower 5 :upper 15)) 'gap))
    (ok (equal (problem-variables (session-problem session))
               '((left :lower 0) (right :lower 0) free (gap :lower 5 :upper 15))))
    ;; the bounds are rows of the session's problem
    (ok (equal (last (problem-rows (session-problem session)) 2)
               '(((:lower gap) >= ((gap . 1)) 5) ((:upper gap) <= ((gap . 1)) 15))))
    (add-constraint session '(:constraint g (= (+ gap free) 8)))
    (add-constraint session '(:constraint f (= free 1)))
    (ok (equal (update-of session) '(((free nil 1) (gap nil 7)) :optimal)))
    ;; in use while a constraint mentions it
    (ok (signals (remove-variable session 'gap) 'optimize-session-error))
    (remove-constraint session 'g)
    ;; its own bounds do not hold it
    (ok (eq t (remove-variable session 'gap)))
    ;; a removed variable leaves the values at the change
    (ok (equal (session-values session) '((left . 50) (right . 50) (free . 1))))
    (ok (equal (values-of (lambda () (session-value session 'gap))) '(nil nil)))
    (ok (equal (problem-variables (session-problem session))
               '((left :lower 0) (right :lower 0) free)))
    ;; and is not in a delta
    (ok (equal (update-of session) '(nil :optimal)))
    ;; the name is free again
    (ok (eq (add-variable session '(gap :upper 2)) 'gap))
    (add-constraint session '(:constraint g (= gap 2)))
    (ok (equal (update-of session) '(((gap nil 2)) :optimal)))))

;;; edit variables

(deftest edit-variables-and-wishes
  (let ((session (split-session)))
    (update session)
    ;; the strength defaults to :strong
    (ok (eq (add-edit-variable session 'left) 'left))
    (ok (equal (session-edit-variables session) '((left :strong nil))))
    ;; before the first suggestion an edit variable adds nothing
    (ok (equal (session-form session) (session-form (split-session))))
    (ok (equal (update-of session) '(nil :optimal)))
    ;; a wish is a soft constraint of the session's problem
    (ok (eql (suggest-value session 'left 70) 70))
    (ok (equal (session-edit-variables session) '((left :strong 70))))
    (ok (equal (last (problem-constraints (session-problem session)))
               '((:constraint (:edit left) (= left 70) :strength :strong))))
    (ok (equal (problem-soft-rows (session-problem session))
               '((even = ((left . 1) (right . -1)) 0 :weak 1)
                 ((:edit left) = ((left . 1)) 70 :strong 1))))
    ;; :strong beats even, which is :weak
    (ok (equal (update-of session) '(((left 50 70) (right 50 30)) :optimal)))
    ;; a later suggestion replaces the value; the number is read as
    ;; constants are, and returned as a rational
    (ok (eql (suggest-value session 'left 10.5) 21/2))
    (ok (equal (session-edit-variables session) '((left :strong 21/2))))
    (ok (= 1 (count '(:edit left) (problem-constraints (session-problem session))
                    :key #'second :test #'equal)))
    ;; the wish cannot be met under left >= 20: the nearest
    (ok (equal (update-of session) '(((left 70 20) (right 30 80)) :optimal)))
    ;; REMOVE-EDIT-VARIABLE drops the wish
    (ok (eq t (remove-edit-variable session 'left)))
    (ok (null (session-edit-variables session)))
    (ok (equal (session-form session) (session-form (split-session))))
    (ok (equal (update-of session) '(((left 20 50) (right 80 50)) :optimal)))
    ;; another edit variable, with a level and a weight
    (ok (eq (add-edit-variable session 'right '(:medium 2)) 'right))
    (ok (equal (session-edit-variables session) '((right (:medium 2) nil))))
    (ok (eql (suggest-value session 'right 100) 100))
    (ok (equal (session-edit-variables session) '((right (:medium 2) 100))))
    (ok (equal (last (problem-constraints (session-problem session)))
               '((:constraint (:edit right) (= right 100) :strength (:medium 2)))))
    ;; right as near to 100 as left >= 20 allows
    (ok (equal (update-of session) '(((left 50 20) (right 50 80)) :optimal)))
    ;; an edit variable can be one again after it was removed
    (ok (eq t (remove-edit-variable session 'right)))
    (ok (eq (add-edit-variable session 'right :weak) 'right))
    (ok (equal (session-edit-variables session) '((right :weak nil))))))

(deftest edit-variables-with-the-problem-s-own-levels
  (let ((session (make-session (make-problem :variables '(x)
                                             :constraints '((:constraint home (= x 0) :strength wish))
                                             :levels '(must wish))
                               :backend (make-instance 'reference-backend))))
    ;; the default strength, :strong, is not a level of this problem
    (ok (signals (add-edit-variable session 'x) 'optimize-syntax-error))
    (ok (null (session-edit-variables session)))
    (ok (eq (add-edit-variable session 'x '(must 3)) 'x))
    (ok (eql (suggest-value session 'x 5) 5))
    (ok (equal (session-form session)
               '(:problem
                 :variables (x)
                 :constraints ((:constraint home (= x 0) :strength wish)
                               (:constraint (:edit x) (= x 5) :strength (must 3)))
                 :objective nil
                 :levels (must wish))))
    (ok (equal (update-of session) '(((x nil 5)) :optimal)))))

;;; misuse: optimize-session-error

(defun busy-session ()
  "SPLIT-SESSION with: spare, a variable nothing mentions; held, an edit
variable with no wish; left, an edit variable with the wish 70; and a
constraint whose id is (:edit right). Never updated."
  (let ((session (split-session)))
    (add-variable session '(spare :lower 0))
    (add-variable session 'held)
    (add-edit-variable session 'left)
    (suggest-value session 'left 70)
    (add-edit-variable session 'held '(:weak 2))
    (add-constraint session '(:constraint (:edit right) (>= right 5) :strength :medium))
    session))

(deftest-parametrize session-errors
    ((operation reason datum)
     :rows (list
            ;; the id of nothing, of a bound, of an edit variable
            (list (lambda (session) (remove-constraint session 'nope)) :unknown-constraint 'nope)
            (list (lambda (session) (remove-constraint session 5)) :unknown-constraint 5)
            (list (lambda (session) (remove-constraint session (list :lower 'left)))
                  :unknown-constraint '(:lower left))
            (list (lambda (session) (remove-constraint session (list :edit 'left)))
                  :unknown-constraint '(:edit left))
            (list (lambda (session) (remove-constraint session (list :edit 'held)))
                  :unknown-constraint '(:edit held))
            (list (lambda (session) (remove-variable session 'nope)) :unknown-variable 'nope)
            ;; a constraint mentions it
            (list (lambda (session) (remove-variable session 'right)) :variable-in-use 'right)
            (list (lambda (session) (remove-variable session 'left)) :variable-in-use 'left)
            ;; it is an edit variable, and nothing else mentions it
            (list (lambda (session) (remove-variable session 'held)) :variable-in-use 'held)
            (list (lambda (session) (suggest-value session 'right 5)) :not-an-edit-variable 'right)
            (list (lambda (session) (suggest-value session 'spare 5)) :not-an-edit-variable 'spare)
            (list (lambda (session) (remove-edit-variable session 'right))
                  :not-an-edit-variable 'right)
            (list (lambda (session) (remove-edit-variable session 'spare))
                  :not-an-edit-variable 'spare)))
  (let* ((session (busy-session))
         (before (session-state session))
         (condition (session-error-from (lambda () (funcall operation session)))))
    (ok (typep condition 'optimize-session-error))
    (ok (typep condition 'optimize-error))
    (ok (eq (optimize-session-error-session condition) session))
    (ok (eq (optimize-session-error-reason condition) reason))
    (ok (equal (optimize-session-error-datum condition) datum))
    (ok (stringp (princ-to-string condition)))
    ;; an operation that signals leaves the session as it was
    (ok (equal (session-state session) before))))

(deftest-parametrize already-an-edit-variable
    ((name)
     ;; an edit variable with a wish, one without, and a constraint that has
     ;; the id (:edit right)
     :rows '((left) (held) (right)))
  (let* ((session (busy-session))
         (before (session-state session))
         (condition (session-error-from (lambda () (add-edit-variable session name :weak)))))
    (ok (typep condition 'optimize-session-error))
    (ok (eq (optimize-session-error-session condition) session))
    (ok (eq (optimize-session-error-reason condition) :already-an-edit-variable))
    ;; the datum is the id or the name
    (ok (member (optimize-session-error-datum condition) (list name (list :edit name))
                :test #'equal))
    (ok (equal (session-state session) before))))

(deftest a-variable-of-the-objective-is-in-use
  (let* ((session (make-session (make-problem :variables '(x y)
                                              :constraints '((:constraint c (<= x 5)))
                                              :objective '(:lex (:maximize x) (:minimize y)))
                                :backend (make-instance 'reference-backend)))
         (condition (session-error-from (lambda () (remove-variable session 'y)))))
    (ok (typep condition 'optimize-session-error))
    (ok (eq (optimize-session-error-reason condition) :variable-in-use))
    (ok (eq (optimize-session-error-datum condition) 'y))
    (ok (equal (problem-variables (session-problem session)) '(x y)))))

(deftest an-edit-variable-is-a-variable-of-the-session
  ;; not a declared variable: an OPTIMIZE-ERROR, and nothing changes
  (let* ((session (busy-session))
         (before (session-state session)))
    (ok (signals (add-edit-variable session 'nope) 'optimize-error))
    (ok (signals (suggest-value session 'nope 1) 'optimize-session-error))
    (ok (signals (remove-edit-variable session 'nope) 'optimize-session-error))
    (ok (equal (session-state session) before))
    ;; once it is one it can be
    (add-variable session 'nope)
    (ok (eq (add-edit-variable session 'nope) 'nope))))

;;; changes are checked like the problem: optimize-syntax-error

(deftest-parametrize changes-are-checked-like-the-problem
    ((operation)
     :rows (list
            ;; add-constraint: an unknown variable
            (list (lambda (session) (add-constraint session '(<= nope 1))))
            (list (lambda (session) (add-constraint session '(:constraint c (<= (+ left nope) 1)))))
            ;; a duplicate id: of a constraint, of a position, of a wish
            (list (lambda (session) (add-constraint session '(:constraint total (<= left 1)))))
            (list (lambda (session) (add-constraint session '(:constraint 1 (<= left 1)))))
            (list (lambda (session) (add-constraint session '(:constraint even (<= left 1)
                                                              :strength :weak))))
            (list (lambda (session) (add-constraint session '(:constraint (:edit left) (= left 1)))))
            (list (lambda (session) (add-constraint session '(:constraint (:edit right) (= right 1)))))
            ;; an unknown level, a bad weight, a bad key
            (list (lambda (session) (add-constraint session '(:constraint c (<= left 1)
                                                              :strength :huge))))
            (list (lambda (session) (add-constraint session '(:constraint c (<= left 1)
                                                              :strength (:weak 0)))))
            (list (lambda (session) (add-constraint session '(:constraint c (<= left 1) :weight 2))))
            ;; not a constraint
            (list (lambda (session) (add-constraint session '(< left 1))))
            (list (lambda (session) (add-constraint session 'left)))
            (list (lambda (session) (add-constraint session '(:constraint c))))
            (list (lambda (session) (add-constraint session '(:constraint c (<= (* left right) 1)))))
            (list (lambda (session) (add-constraint session '(:constraint (:edit nope) (= left 1)))))
            ;; add-variable: a duplicate name, not a variable
            (list (lambda (session) (add-variable session 'left)))
            (list (lambda (session) (add-variable session '(spare :upper 3))))
            (list (lambda (session) (add-variable session '(fresh :foo 1))))
            (list (lambda (session) (add-variable session '(fresh :lower "a"))))
            (list (lambda (session) (add-variable session :fresh)))
            (list (lambda (session) (add-variable session nil)))
            ;; add-edit-variable: :required, an unknown level, a bad weight
            (list (lambda (session) (add-edit-variable session 'spare :required)))
            (list (lambda (session) (add-edit-variable session 'spare :huge)))
            (list (lambda (session) (add-edit-variable session 'spare '(:strong 0))))
            (list (lambda (session) (add-edit-variable session 'spare '(:strong 1 2))))
            (list (lambda (session) (add-edit-variable session 'spare nil)))
            ;; suggest-value: the number is read as constants are
            (list (lambda (session) (suggest-value session 'left "70")))
            (list (lambda (session) (suggest-value session 'left #c(1 1))))
            (list (lambda (session) (suggest-value session 'left 'right)))
            (list (lambda (session) (suggest-value session 'left nil)))))
  (let* ((session (busy-session))
         (before (session-state session)))
    (ok (signals (funcall operation session) 'optimize-syntax-error))
    (ok (equal (session-state session) before))))

(deftest a-failed-change-uses-no-id
  (let ((session (split-session)))
    (ok (signals (add-constraint session '(<= nope 1)) 'optimize-syntax-error))
    (ok (signals (add-constraint session '(:constraint 5 (<= nope 1))) 'optimize-syntax-error))
    ;; as if they had not been tried
    (ok (eql (add-constraint session '(<= left 90)) 2))
    (ok (equal (update-of session) '(((left nil 50) (right nil 50)) :optimal)))))

;;; generated scripts: each update equals a fresh solve by the reference

(deftest-parametrize sessions-of-generated-scripts
    ((seed) :rows (loop for seed from 0 below 10 collect (list seed)))
  (multiple-value-bind (problem script) (random-session-script seed)
    (ok (find '(:update) script :test #'equal))
    (ok (eq t (run-session-script (make-instance 'reference-backend) problem script)))))
