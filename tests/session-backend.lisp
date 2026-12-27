(in-package #:optimize-protocol/tests)

;;; The backend side of sessions: a backend that declares :SESSIONS returns
;;; its own subclass of SESSION from BACKEND-SESSION, sees every accepted
;;; change as data through SESSION-CHANGE, and answers UPDATE through
;;; SESSION-SOLVE. The protocol does the checking and computes the deltas.

(defclass recording-session (session)
  ((changes :initform '() :accessor recording-session-changes
            :documentation "The changes it was told, last first.")
   (budgets :initform '() :accessor recording-session-budgets
            :documentation "The budget of each SESSION-SOLVE, last first.")
   (answers :initform '() :accessor recording-session-answers
            :documentation "What SESSION-SOLVE answers next: (status . values) each."))
  (:documentation "Solves nothing: records the changes and answers what the
test scripted."))

(defmethod session-change ((session recording-session) change)
  (push (copy-tree change) (recording-session-changes session)))

(defmethod session-solve ((session recording-session) &key budget)
  (push budget (recording-session-budgets session))
  (let ((answer (pop (recording-session-answers session))))
    (values (car answer) (cdr answer))))

(defclass session-backend ()
  ((capabilities :initarg :capabilities
                 :initform (list :linear :strengths :lex :sessions)
                 :reader session-backend-capabilities)
   (sessions :initform '() :accessor session-backend-sessions
             :documentation "The sessions it made, last first.")
   (problems :initform '() :accessor session-backend-problems
             :documentation "The problems BACKEND-SESSION was given, last first."))
  (:documentation "A backend with :SESSIONS whose sessions are RECORDING-SESSIONs."))

(defmethod backend-capabilities ((backend session-backend))
  (session-backend-capabilities backend))

(defmethod backend-session ((backend session-backend) problem)
  (let ((session (make-instance 'recording-session)))
    (push session (session-backend-sessions backend))
    (push problem (session-backend-problems backend))
    session))

(defun told (session)
  "The changes SESSION was told since the last call, first first. The
weight of a required row (level NIL) is left out: the contract fixes the
weight of soft rows only."
  (prog1 (mapcar (lambda (change)
                   (if (and (eq (first change) :add-row)
                            (= (length change) 7)
                            (null (sixth change)))
                       (butlast change)
                       change))
                 (reverse (recording-session-changes session)))
    (setf (recording-session-changes session) '())))

(defun stream-problem ()
  "The required constraints come before the soft ones, and the variable
with two bounds is neither first nor last."
  (make-problem
   :variables '(x (y :lower 0 :upper 10) (z :upper 5))
   :constraints '((<= (+ x y) 4)
                  (:constraint cap (>= (- (* 2 x) z) (+ y 1)))
                  (:constraint want (= x 3) :strength :strong)
                  (:constraint nice (<= z 1) :strength (:weak 2)))
   :objective '(:minimize x)))

(defun stream-session (&optional (backend (make-instance 'session-backend)))
  (make-session (stream-problem) :backend backend))

;;; make-session

(deftest make-session-returns-the-backend-s-session
  (let* ((backend (make-instance 'session-backend))
         (problem (stream-problem))
         (session (make-session problem :backend backend)))
    (ok (typep session 'recording-session))
    (ok (typep session 'session))
    (ok (equal (session-backend-sessions backend) (list session)))
    (ok (eq (session-backend session) backend))
    ;; BACKEND-SESSION is given the problem: its stages and levels are read there
    (ok (equal (problem-form (first (session-backend-problems backend)))
               (problem-form problem)))
    ;; it does not solve
    (ok (null (recording-session-budgets session)))
    (ok (null (session-status session)))
    (ok (null (session-values session)))
    ;; the protocol keeps the problem
    (ok (equal (session-form session)
               '(:problem
                 :variables (x (y :lower 0 :upper 10) (z :upper 5))
                 :constraints ((:constraint 0 (<= (+ x y) 4))
                               (:constraint cap (>= (- (* 2 x) z) (+ y 1)))
                               (:constraint want (= x 3) :strength :strong)
                               (:constraint nice (<= z 1) :strength (:weak 2)))
                 :objective (:minimize x))))))

(defun small-session (&rest answers)
  "A session on x >= 0 whose backend answers ANSWERS, one per update."
  (let ((session (make-session (make-problem :variables '((x :lower 0)) :objective '(:minimize x))
                               :backend (make-instance 'session-backend
                                                       :capabilities '(:linear :sessions :exact)))))
    (setf (recording-session-answers session) answers)
    session))

(deftest session-solution-of-a-backend-that-states-values-only
  (let ((session (small-session '(:optimal (x . 0)) '(:optimal (x . 0.0d0)) '(:budget))))
    (update session)
    (let ((solution (session-solution session)))
      (ok (equal (solution-values solution) '((x . 0))))
      (ok (eql (solution-objective solution) 0) "the objective at the values")
      (ok (solution-exact-p solution))
      (ok (null (solution-duals solution)))
      (ok (null (solution-certificate solution)))
      (ok (eq solution (session-solution session)) "made once"))
    (update session)
    (ok (not (solution-exact-p (session-solution session))) "a float is not exact")
    (update session)
    (ok (eq (solution-status (session-solution session)) :budget))
    (ok (null (solution-values (session-solution session))))
    (ok (equal (session-values session) '((x . 0.0d0))) "the session keeps the ones before"))
  (testing "a backend that does not declare :EXACT"
    (let ((session (stream-session)))
      (setf (recording-session-answers session) '((:optimal (x . 3) (y . 1) (z . 1))))
      (update session)
      (ok (not (solution-exact-p (session-solution session)))))))

(deftest the-default-backend-session-is-a-session
  ;; a backend without :SESSIONS: the protocol's re-solving session
  (ok (typep (backend-session (make-instance 'reference-backend) (stream-problem)) 'session))
  (ok (typep (make-session (stream-problem) :backend (make-instance 'reference-backend))
             'session)))

(deftest make-session-sends-the-initial-problem
  (let ((session (stream-session)))
    ;; every variable with its bounds, then every row
    (ok (equal (told session)
               '((:add-variable x)
                 (:add-variable y)
                 (:add-row (:lower y) >= ((y . 1)) 0 nil)
                 (:add-row (:upper y) <= ((y . 1)) 10 nil)
                 (:add-variable z)
                 (:add-row (:upper z) <= ((z . 1)) 5 nil)
                 (:add-row 0 <= ((x . 1) (y . 1)) 4 nil)
                 (:add-row cap >= ((x . 2) (z . -1) (y . -1)) 1 nil)
                 (:add-row want = ((x . 1)) 3 :strong 1)
                 (:add-row nice <= ((z . 1)) 1 :weak 2))))
    ;; and nothing more
    (ok (null (told session))))
  ;; an empty problem: nothing to send
  (let ((session (make-session (make-problem) :backend (make-instance 'session-backend))))
    (ok (typep session 'recording-session))
    (ok (null (told session))))
  ;; :add-row has seven elements, required or not
  (let ((session (stream-session)))
    (ok (every (lambda (change)
                 (or (not (eq (first change) :add-row))
                     (= (length change) 7)))
               (recording-session-changes session)))
    (ok (= 10 (length (recording-session-changes session))))))

;;; the changes, as data, after they were accepted

(deftest constraints-are-rows-of-the-stream
  (let ((session (stream-session)))
    (told session)
    ;; a required row: level NIL
    (ok (eql (add-constraint session '(>= x -5)) 1))
    (ok (equal (told session) '((:add-row 1 >= ((x . 1)) -5 nil))))
    ;; a soft row: its level and weight; the relation in normal form
    (ok (eq (add-constraint session '(:constraint soft (= (+ x z 1) 3) :strength :medium)) 'soft))
    (ok (equal (told session) '((:add-row soft = ((x . 1) (z . 1)) 2 :medium 1))))
    (ok (eq (add-constraint session '(:constraint heavy (<= (* 2 y) 8) :strength (:weak 0.5)))
            'heavy))
    (ok (equal (told session) '((:add-row heavy <= ((y . 2)) 8 :weak 1/2))))
    (ok (eq (add-constraint session '(:constraint said (<= y 9) :strength :required)) 'said))
    (ok (equal (told session) '((:add-row said <= ((y . 1)) 9 nil))))
    ;; removed, required or soft
    (ok (eq t (remove-constraint session 'cap)))
    (ok (equal (told session) '((:remove-row cap))))
    (ok (eq t (remove-constraint session 'want)))
    (ok (equal (told session) '((:remove-row want))))
    (ok (eq t (remove-constraint session 0)))
    (ok (equal (told session) '((:remove-row 0))))))

(deftest variables-are-told-with-their-bounds
  (let ((session (stream-session)))
    (told session)
    ;; its bounds follow as rows
    (ok (eq (add-variable session '(w :lower 1 :upper 2)) 'w))
    (ok (equal (told session)
               '((:add-variable w)
                 (:add-row (:lower w) >= ((w . 1)) 1 nil)
                 (:add-row (:upper w) <= ((w . 1)) 2 nil))))
    (ok (eq (add-variable session 'v) 'v))
    (ok (equal (told session) '((:add-variable v))))
    (ok (eq (add-variable session '(u :upper 2.5)) 'u))
    (ok (equal (told session)
               '((:add-variable u)
                 (:add-row (:upper u) <= ((u . 1)) 5/2 nil))))
    ;; removed: its bound rows first, then the variable
    (ok (eq t (remove-variable session 'w)))
    (let ((changes (told session)))
      (ok (= 3 (length changes)))
      (ok (equal (third changes) '(:remove-variable w)))
      (ok (null (set-exclusive-or (butlast changes)
                                  '((:remove-row (:lower w)) (:remove-row (:upper w)))
                                  :test #'equal))))
    (ok (eq t (remove-variable session 'u)))
    (ok (equal (told session) '((:remove-row (:upper u)) (:remove-variable u))))
    (ok (eq t (remove-variable session 'v)))
    (ok (equal (told session) '((:remove-variable v))))))

(deftest wishes-are-rows-of-the-stream
  (let ((session (stream-session)))
    (told session)
    ;; before the first suggestion an edit variable adds nothing
    (ok (eq (add-edit-variable session 'x) 'x))
    (ok (null (told session)))
    ;; the first suggestion: a row
    (ok (eql (suggest-value session 'x 3) 3))
    (ok (equal (told session) '((:add-row (:edit x) = ((x . 1)) 3 :strong 1))))
    ;; a later one: a new right-hand side for that row
    (ok (eql (suggest-value session 'x 4.5) 9/2))
    (ok (equal (told session) '((:set-rhs (:edit x) 9/2))))
    (ok (eql (suggest-value session 'x -1) -1))
    (ok (equal (told session) '((:set-rhs (:edit x) -1))))
    ;; a level and a weight
    (ok (eq (add-edit-variable session 'y '(:weak 3)) 'y))
    (ok (eql (suggest-value session 'y 7) 7))
    (ok (equal (told session) '((:add-row (:edit y) = ((y . 1)) 7 :weak 3))))
    ;; dropped: the row goes
    (ok (eq t (remove-edit-variable session 'x)))
    (ok (equal (told session) '((:remove-row (:edit x)))))
    ;; an edit variable that never had a wish has no row to remove
    (ok (eq (add-edit-variable session 'z :medium) 'z))
    (ok (eq t (remove-edit-variable session 'z)))
    (ok (null (told session)))
    ;; and after all that the session's problem says the same
    (ok (equal (problem-soft-rows (session-problem session))
               '((want = ((x . 1)) 3 :strong 1)
                 (nice <= ((z . 1)) 1 :weak 2)
                 ((:edit y) = ((y . 1)) 7 :weak 3))))))

(deftest-parametrize a-refused-change-is-not-told
    ((operation)
     :rows (list
            (list (lambda (session) (add-constraint session '(<= nope 1))))
            (list (lambda (session) (add-constraint session '(:constraint cap (<= x 1)))))
            (list (lambda (session) (add-constraint session '(:constraint c (<= x 1) :strength :huge))))
            (list (lambda (session) (remove-constraint session 'nope)))
            (list (lambda (session) (remove-constraint session (list :upper 'z))))
            (list (lambda (session) (add-variable session 'x)))
            (list (lambda (session) (remove-variable session 'x)))
            (list (lambda (session) (remove-variable session 'nope)))
            (list (lambda (session) (add-edit-variable session 'x :required)))
            (list (lambda (session) (suggest-value session 'x 1)))
            (list (lambda (session) (remove-edit-variable session 'x)))))
  (let ((session (stream-session)))
    (ok (= 10 (length (told session))))
    (ok (signals (funcall operation session) 'optimize-error))
    (ok (null (told session)))
    (ok (equal (session-form session) (session-form (stream-session))))))

;;; update drives session-solve

(deftest update-asks-session-solve
  (let ((session (stream-session)))
    (told session)
    (setf (recording-session-answers session)
          (list (cons :optimal '((z . 1) (y . 2) (x . 3)))
                (cons :optimal '((x . 3) (y . 5) (z . 1)))
                (cons :infeasible nil)
                (cons :budget nil)
                (cons :unbounded nil)
                (cons :optimal '((x . 3) (y . 5) (z . 1)))
                (cons :optimal '((y . 0) (x . 0) (z . 0)))))
    ;; the protocol computes the delta, in declaration order, and keeps the values
    (ok (equal (update-of session) '(((x nil 3) (y nil 2) (z nil 1)) :optimal)))
    (ok (equal (session-values session) '((x . 3) (y . 2) (z . 1))))
    (ok (equal (values-of (lambda () (session-value session 'y))) '(2 t)))
    (ok (eq (session-status session) :optimal))
    (ok (equal (update-of session) '(((y 2 5)) :optimal)))
    ;; statuses are what the session answers; the values stay
    (ok (equal (update-of session) '(nil :infeasible)))
    (ok (eq (session-status session) :infeasible))
    (ok (equal (session-values session) '((x . 3) (y . 5) (z . 1))))
    (ok (equal (update-of session :budget 3) '(nil :budget)))
    (ok (eq (session-status session) :budget))
    (ok (equal (update-of session) '(nil :unbounded)))
    (ok (equal (session-values session) '((x . 3) (y . 5) (z . 1))))
    ;; the same point again: an empty delta
    (ok (equal (update-of session) '(nil :optimal)))
    (ok (equal (update-of session :budget 0) '(((x 3 0) (y 5 0) (z 1 0)) :optimal)))
    ;; one SESSION-SOLVE per update, with its budget
    (ok (equal (reverse (recording-session-budgets session)) '(nil nil nil 3 nil nil 0)))
    ;; UPDATE tells no change
    (ok (null (told session)))))

(deftest update-after-changes-to-the-variables
  (let ((session (stream-session)))
    (setf (recording-session-answers session)
          (list (cons :optimal '((x . 3) (y . 2) (z . 1)))
                (cons :optimal '((x . 3) (y . 2) (z . 1) (w . 9)))
                (cons :optimal '((x . 4) (w . 9) (y . 2)))))
    (update session)
    (add-variable session 'w)
    ;; a variable added since: from NIL
    (ok (equal (update-of session) '(((w nil 9)) :optimal)))
    (ok (equal (session-values session) '((x . 3) (y . 2) (z . 1) (w . 9))))
    ;; a removed variable leaves the values at the change and is in no delta
    (remove-constraint session 'cap)
    (remove-constraint session 'nice)
    (ok (eq t (remove-variable session 'z)))
    (ok (equal (session-values session) '((x . 3) (y . 2) (w . 9))))
    (ok (equal (update-of session) '(((x 3 4)) :optimal)))
    (ok (equal (session-values session) '((x . 4) (y . 2) (w . 9))))))

;;; a :SESSIONS backend must itself declare what the problem requires

(deftest-parametrize make-session-refuses-a-sessions-backend-that-lacks-a-capability
    ((capabilities problem-keys missing)
     :rows '(((:linear :sessions)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak)))
              (:strengths))
             ((:linear :sessions :strengths)
              (:variables (x) :objective (:lex (:minimize x)))
              (:lex))
             ((:linear :sessions)
              (:variables (x) :constraints ((:constraint c (= x 1) :strength :weak))
               :objective (:lex (:minimize x)))
              (:strengths :lex))
             ((:linear :sessions :strengths :lex)
              (:variables ((n :kind :integer)))
              (:integer))
             ((:sessions)
              (:variables (x))
              (:linear))))
  (let* ((backend (make-instance 'session-backend :capabilities capabilities))
         (problem (apply #'make-problem problem-keys))
         (restart-seen nil)
         (condition (handler-case
                        (handler-bind ((optimize-unsupported
                                         (lambda (condition)
                                           (declare (ignore condition))
                                           (setf restart-seen
                                                 (and (find-restart 'use-backend) t)))))
                          (make-session problem :backend backend)
                          nil)
                      (optimize-unsupported (condition) condition))))
    (ok (typep condition 'optimize-unsupported))
    (ok (eq (optimize-unsupported-backend condition) backend))
    (ok (null (set-exclusive-or (optimize-unsupported-missing condition) missing)))
    (ok restart-seen)
    ;; before the backend makes a session
    (ok (null (session-backend-sessions backend)))
    ;; the control: a backend that declares it all is not refused
    (ok (typep (make-session problem
                             :backend (make-instance 'session-backend
                                                     :capabilities (list :linear :integer :strengths
                                                                         :lex :sessions)))
               'recording-session))))

(deftest use-backend-for-a-session
  (let* ((problem (make-problem :variables '(x)
                                :constraints '((:constraint c (= x 1) :strength :weak))))
         (lacking (make-instance 'session-backend :capabilities (list :linear :sessions)))
         (capable (make-instance 'session-backend)))
    ;; to a :SESSIONS backend that declares :strengths
    (let ((session (handler-bind ((optimize-unsupported
                                    (lambda (condition) (use-backend capable condition))))
                     (make-session problem :backend lacking))))
      (ok (typep session 'recording-session))
      (ok (eq (session-backend session) capable))
      (ok (null (session-backend-sessions lacking)))
      (ok (equal (told session)
                 '((:add-variable x) (:add-row c = ((x . 1)) 1 :weak 1)))))
    ;; to a backend without :SESSIONS: the re-solving session, by stages
    (let* ((reference (make-instance 'reference-backend))
           (session (handler-bind ((optimize-unsupported
                                     (lambda (condition) (use-backend reference condition))))
                      (make-session problem :backend lacking))))
      (ok (typep session 'session))
      (ok (not (typep session 'recording-session)))
      (ok (eq (session-backend session) reference))
      (ok (equal (update-of session) '(((x nil 1)) :optimal))))))

(deftest a-change-that-needs-a-missing-capability
  (let* ((backend (make-instance 'session-backend :capabilities (list :linear :sessions)))
         (session (make-session (make-problem :variables '(x y)
                                              :constraints '((:constraint c (<= x 5))))
                                :backend backend)))
    (ok (equal (told session) '((:add-variable x) (:add-variable y) (:add-row c <= ((x . 1)) 5 nil))))
    ;; a soft constraint needs :strengths
    (let ((condition (handler-case
                         (progn (add-constraint session '(:constraint s (= x 1) :strength :weak))
                                nil)
                       (optimize-unsupported (condition) condition))))
      (ok (typep condition 'optimize-unsupported))
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) '(:strengths))))
    ;; an integer variable needs :integer
    (let ((condition (handler-case (progn (add-variable session '(n :kind :integer)) nil)
                       (optimize-unsupported (condition) condition))))
      (ok (typep condition 'optimize-unsupported))
      (ok (equal (optimize-unsupported-missing condition) '(:integer))))
    ;; the session is as it was, and was told nothing
    (ok (null (told session)))
    (ok (equal (session-form session)
               '(:problem :variables (x y) :constraints ((:constraint c (<= x 5))) :objective nil)))
    ;; what it can take is taken
    (ok (eq (add-constraint session '(:constraint r (>= y 1))) 'r))
    (ok (equal (told session) '((:add-row r >= ((y . 1)) 1 nil))))))
