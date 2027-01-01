(in-package #:optimize-protocol)

;;; Sessions: a problem that changes, and the last answer to it. The
;;; protocol's part of a session is the problem as forms, the wishes and the
;;; values; it does all the checking and computes the delta. A backend sees
;;; the changes as data through SESSION-CHANGE, after they were accepted,
;;; and is asked for an answer through SESSION-SOLVE. A backend without
;;; :SESSIONS gets the re-solving session: each UPDATE is a SOLVE of the
;;; problem as it stands.
;;;
;;; Every operation has one shape: compute and check, signalling freely and
;;; touching nothing; commit, with assignments that cannot signal; tell the
;;; backend, which must not signal. So an operation that signals leaves the
;;; session as it was and tells the backend nothing.

(defclass session ()
  ;; Only initforms: a backend makes the instance of its subclass with its
  ;; own initargs, and MAKE-SESSION fills the slots afterwards.
  ((backend :initform nil :accessor %session-backend)
   ;; the variable forms as given, in order of declaration, then of adding
   (variables :initform '() :accessor %session-variables)
   ;; ((id relation strength) ...): the initial constraints in order, then
   ;; the added ones; the strength as given, NIL when required
   (constraints :initform '() :accessor %session-constraints)
   ;; ((name strength value) ...) in order of ADD-EDIT-VARIABLE; the value
   ;; is NIL until one is suggested
   (edits :initform '() :accessor %session-edits)
   (objective :initform nil :accessor %session-objective)
   (levels :initform nil :accessor %session-levels) ; as given; NIL: the default
   (violation :initform nil :accessor %session-violation) ; as given; NIL: none
   ;; greater than every integer id the session has had
   (next-id :initform 0 :accessor %session-next-id)
   ;; the problem as it stands, or NIL when a change was made since
   (problem :initform nil :accessor %session-problem)
   (status :initform nil :accessor %session-status)
   ;; ((name . value) ...) of the last :OPTIMAL or :FEASIBLE update, in
   ;; the order of the session's variables
   (point :initform '() :accessor %session-point)
   ;; what SESSION-SOLUTION gives: the solution of the last update,
   ;; :STATED when only its status and values are known, NIL when there
   ;; was none or a change was made since
   (answer :initform nil :accessor %session-answer))
  (:documentation "A problem that changes, and the last answer to it. A
backend with :SESSIONS subclasses it."))

(defclass re-solving-session (session)
  ()
  (:documentation "The session of a backend without :SESSIONS: it keeps
nothing of its own, and each update solves the problem as it stands."))

(defgeneric backend-session (backend problem)
  (:documentation "A fresh session of BACKEND for PROBLEM: an instance of its
subclass of SESSION for a backend with :SESSIONS. The objective stages and
the levels are read from PROBLEM; its variables and rows follow through
SESSION-CHANGE. The default method returns the re-solving session.")
  (:method (backend problem)
    (declare (ignore backend problem))
    (make-instance 're-solving-session)))

(defgeneric session-change (session change)
  (:documentation "Tell SESSION of CHANGE, data, after the protocol accepted it:
(:add-variable name) for a :REAL variable, (:add-variable name kind) for an
:INTEGER or :BOOLEAN one, (:remove-variable name),
(:add-row id relation terms rhs level weight), (:remove-row id) or
(:set-rhs id rhs). A method must not signal: it records a change it cannot
serve, and SESSION-SOLVE says so.")
  (:method ((session re-solving-session) change)
    (declare (ignore change))
    nil))

(defgeneric session-solve (session &key budget)
  (:documentation "Two values, or three: the status; when :OPTIMAL or
:FEASIBLE, an alist with a value for every variable of SESSION; and, from a
backend that has more to say than these (duals, a certificate, an accuracy),
the SOLUTION of the problem of SESSION with that status and these values, for
SESSION-SOLUTION. A backend that cannot serve a change it was told of says so
here.")
  (:method ((session re-solving-session) &key budget)
    (let ((solution (solve (current-problem session)
                           :backend (%session-backend session)
                           :budget budget)))
      (values (solution-status solution) (solution-values solution) solution))))

;;; The problem as it stands

(defun session-constraint-forms (constraints edits)
  "The constraint forms of a session's problem: every constraint written
(:constraint id relation), with :strength as given when it is soft, then one
per edit variable with a wish."
  (append (loop for (id relation strength) in constraints
                collect (if strength
                            (list :constraint id relation :strength strength)
                            (list :constraint id relation)))
          (loop for (name strength value) in edits
                when value
                  collect (list :constraint (list :edit name) (list '= name value)
                                :strength strength))))

(defun build-problem (session &key (variables (%session-variables session))
                                (constraints (%session-constraints session))
                                (edits (%session-edits session))
                                added)
  "A fresh problem from the forms of SESSION, or from VARIABLES, CONSTRAINTS
and EDITS in their place; ADDED is a list of constraint forms that come
after the constraints. The objective, the levels and the violation are
those of the initial problem. MAKE-PROBLEM checks it all."
  (make-problem :variables variables
                :constraints (append (session-constraint-forms constraints '())
                                     added
                                     (session-constraint-forms '() edits))
                :objective (%session-objective session)
                :levels (%session-levels session)
                :violation (%session-violation session)))

(defun current-problem (session)
  "The problem of SESSION as it stands, built once per change. Internal:
SESSION-PROBLEM hands out a fresh one."
  (or (%session-problem session)
      (setf (%session-problem session) (build-problem session))))

(defun session-error (session reason datum)
  (error 'optimize-session-error :session session :reason reason :datum datum))

(defun check-change (session problem)
  "Signal OPTIMIZE-UNSUPPORTED when PROBLEM, the problem of SESSION after a
change, requires a capability its backend lacks: as MAKE-SESSION checks the
initial problem."
  (let* ((backend (%session-backend session))
         (missing (missing-capabilities problem backend
                                        :strict (strict-session-backend-p backend))))
    (when missing
      (error 'optimize-unsupported :backend backend :missing missing))))

(defun session-variable-form (session name)
  "The form of the variable NAME of SESSION, or NIL."
  (find name (%session-variables session) :key #'variable-name))

(defun tell-variable (session form)
  "Tell the backend of the variable FORM, with its kind unless it is :REAL,
then of its bounds as rows."
  (multiple-value-bind (name lower upper kind) (parse-variable form)
    (session-change session (if (eq kind :real)
                                (list :add-variable name)
                                (list :add-variable name kind)))
    (dolist (row (bound-rows (list (list name lower upper kind))))
      (session-change session (append (list :add-row) row (list nil nil))))))

;;; Making a session

(defun make-session (problem &key backend)
  "A session on PROBLEM with BACKEND, else (default-backend), chosen and
checked as in SOLVE (OPTIMIZE-NO-BACKEND, OPTIMIZE-UNSUPPORTED,
OPTIMIZE-NON-CONVEX, the restart USE-BACKEND; no USE-VALUE: a session is of
the problem it was given). A backend that declares :SESSIONS makes the
session and must itself declare everything PROBLEM requires, :STRENGTHS and
:LEX included; any other backend gets the re-solving session. The session
keeps the violation of PROBLEM. It does not solve."
  (check-type problem problem)
  (let* ((backend (checked-backend problem backend :sessions t))
         (session (backend-session backend problem)))
    (check-type session session)
    (setf (%session-backend session) backend
          (%session-variables session) (copy-tree (%problem-variables problem))
          (%session-constraints session)
          (loop for (id . form) in (%problem-entries problem)
                collect (list (copy-tree id)
                              (copy-tree (constraint-relation form))
                              (copy-tree (constraint-strength form))))
          (%session-edits session) '()
          (%session-objective session) (copy-tree (%problem-objective problem))
          (%session-levels session) (copy-list (%problem-levels-given problem))
          (%session-violation session) (copy-tree (%problem-violation problem))
          (%session-next-id session)
          (loop for (id) in (%problem-entries problem)
                when (integerp id)
                  maximize (1+ id) into next
                finally (return (or next 0)))
          (%session-problem session) nil
          (%session-status session) nil
          (%session-point session) '())
    ;; The initial problem, as changes: every variable with its bounds,
    ;; then every constraint row in constraint order.
    (dolist (form (%problem-variables problem))
      (tell-variable session form))
    (dolist (row (%problem-constraint-rows problem))
      (session-change session (cons :add-row (copy-tree row))))
    session))

(defun session-backend (session)
  "The backend of SESSION."
  (check-type session session)
  (%session-backend session))

(defun session-problem (session)
  "The problem of SESSION as it stands: a fresh problem, equal as
PROBLEM-FORM data to the one a caller would write. The variable forms as
given, in order of declaration and then of adding; every constraint written
(:constraint id relation), with :strength as given when it is soft, the
initial ones and then the added ones; one constraint
(:constraint (:edit name) (= name value) :strength S) per edit variable with
a wish; the objective, the levels and the violation of the initial problem."
  (check-type session session)
  (build-problem session))

;;; Constraints

(defun add-constraint (session constraint)
  "Add CONSTRAINT, a constraint form, to SESSION and return its id. A bare
relation gets the smallest non-negative integer greater than every integer
id the session has had. Signals OPTIMIZE-SYNTAX-ERROR for what MAKE-PROBLEM
would refuse in the changed problem and OPTIMIZE-UNSUPPORTED for a
capability the backend lacks; the session is then as it was. That
OPTIMIZE-UNSUPPORTED offers no USE-BACKEND restart: a session keeps its
backend."
  (check-type session session)
  (let* ((form (if (explicit-constraint-p constraint)
                   constraint
                   (list :constraint (%session-next-id session) constraint)))
         ;; everything MAKE-PROBLEM refuses in the changed problem
         (problem (build-problem session :added (list form)))
         (id (copy-tree (second form)))
         (entry (list id
                      (copy-tree (constraint-relation form))
                      (copy-tree (constraint-strength form))))
         (row (find id (%problem-constraint-rows problem) :key #'first :test #'equal)))
    ;; An edit variable without a wish holds its id too.
    (when (and (consp id) (assoc (second id) (%session-edits session)))
      (syntax-error constraint "the id ~S is used twice" id))
    (check-change session problem)
    (setf (%session-constraints session)
          (append (%session-constraints session) (list entry))
          (%session-problem session) problem
          (%session-answer session) nil)
    (when (integerp id)
      (setf (%session-next-id session) (max (%session-next-id session) (1+ id))))
    (session-change session (cons :add-row (copy-tree row)))
    (copy-tree id)))

(defun remove-constraint (session id)
  "Remove the constraint ID (EQUAL) of SESSION and return T. The id of a
bound, of an edit variable or of nothing is an OPTIMIZE-SESSION-ERROR,
:UNKNOWN-CONSTRAINT."
  (check-type session session)
  (let ((entry (find id (%session-constraints session) :key #'first :test #'equal)))
    (unless entry
      (session-error session :unknown-constraint id))
    (setf (%session-constraints session) (remove entry (%session-constraints session))
          (%session-problem session) nil
          (%session-answer session) nil)
    (session-change session (list :remove-row (copy-tree (first entry))))
    t))

;;; Variables

(defun add-variable (session variable)
  "Add VARIABLE, a variable form with its bounds, to SESSION and return its
name. Signals OPTIMIZE-SYNTAX-ERROR for what MAKE-PROBLEM would refuse (a
name in use, an unknown key) and OPTIMIZE-UNSUPPORTED for a kind the
backend lacks; the session is then as it was. That OPTIMIZE-UNSUPPORTED
offers no USE-BACKEND restart: a session keeps its backend."
  (check-type session session)
  (let* ((form (copy-tree variable))
         (variables (append (%session-variables session) (list form)))
         (problem (build-problem session :variables variables)))
    (check-change session problem)
    (setf (%session-variables session) variables
          (%session-problem session) problem
          (%session-answer session) nil)
    (tell-variable session form)
    (variable-name form)))

(defun expression-mentions-p (expression name)
  "True when the valid expression EXPRESSION mentions the variable NAME, with
a coefficient of zero or only inside a product included."
  (and (assoc name (nth-value 1 (walk-polynomial expression))) t))

(defun variable-in-use-p (session name)
  "True while a constraint or an objective of SESSION mentions the variable
NAME, a constraint has the id (:edit NAME) or it is an edit variable."
  (or (assoc name (%session-edits session))
      ;; the id (:edit NAME) needs NAME declared, whatever the relation says
      (find (list :edit name) (%session-constraints session)
            :key #'first :test #'equal)
      (loop for (nil relation) in (%session-constraints session)
              thereis (or (expression-mentions-p (second relation) name)
                          (expression-mentions-p (third relation) name)))
      (let ((objective (%session-objective session)))
        (loop for single in (if (eq (first objective) :lex)
                                (rest objective)
                                (and objective (list objective)))
                thereis (expression-mentions-p (second single) name)))))

(defun remove-variable (session name)
  "Remove the variable NAME of SESSION and return T; its value leaves
SESSION-VALUES. Signals OPTIMIZE-SESSION-ERROR: :UNKNOWN-VARIABLE when the
session has no such variable, :VARIABLE-IN-USE while a constraint or an
objective mentions it, a constraint names it in an id, (:edit NAME), or it
is an edit variable."
  (check-type session session)
  (let ((form (session-variable-form session name)))
    (unless form
      (session-error session :unknown-variable name))
    (when (variable-in-use-p session name)
      (session-error session :variable-in-use name))
    (setf (%session-variables session) (remove form (%session-variables session))
          (%session-point session) (remove name (%session-point session) :key #'car)
          (%session-problem session) nil
          (%session-answer session) nil)
    (when (variable-lower form)
      (session-change session (list :remove-row (list :lower name))))
    (when (variable-upper form)
      (session-change session (list :remove-row (list :upper name))))
    (session-change session (list :remove-variable name))
    t))

;;; Edit variables

(defun add-edit-variable (session name &optional (strength :strong))
  "Say that values will be suggested for the variable NAME of SESSION, with
STRENGTH, a level or (level weight); return NAME. Before the first
suggestion it adds nothing to the problem. Signals OPTIMIZE-SYNTAX-ERROR
for :REQUIRED, for a strength the problem does not have and when the
objective of the session is a black box (its wish would be a soft row,
which such a problem does not take), OPTIMIZE-SESSION-ERROR with
:UNKNOWN-VARIABLE, or :ALREADY-AN-EDIT-VARIABLE when the id (:edit NAME) is
in use, and OPTIMIZE-UNSUPPORTED for what its wish will need and the
backend lacks: :STRENGTHS on a backend with :SESSIONS or :ANYTIME,
:QUADRATIC on any backend when the level is squared. That
OPTIMIZE-UNSUPPORTED offers no USE-BACKEND restart: a session keeps its
backend."
  (check-type session session)
  (when (eq strength :required)
    (syntax-error strength "the strength of an edit variable is a level or (level weight)"))
  ;; The levels and the violation are fixed for a session: no problem is
  ;; built to read them.
  (let* ((levels (read-levels (%session-levels session)))
         (level (read-strength strength levels)))
    (unless (session-variable-form session name)
      (session-error session :unknown-variable name))
    (when (or (assoc name (%session-edits session))
              (find (list :edit name) (%session-constraints session)
                    :key #'first :test #'equal))
      (session-error session :already-an-edit-variable name))
    ;; Its wish will be a soft row, which a black-box objective does not
    ;; take: refused now, not at the first suggestion.
    (when (%problem-black-box (current-problem session))
      (syntax-error (list :edit name)
                    "a black-box objective takes no soft constraint: ~S cannot be an edit variable"
                    name))
    ;; Of the kind of its level.
    (let* ((backend (%session-backend session))
           (capabilities (backend-capabilities backend))
           (kinds (read-violation (%session-violation session) levels))
           (missing (append (and (strict-session-backend-p backend)
                                 (not (member :strengths capabilities))
                                 (list :strengths))
                            (and (eq (cdr (assoc level kinds)) :squared)
                                 (not (member :quadratic capabilities))
                                 (list :quadratic)))))
      (when missing
        (error 'optimize-unsupported :backend backend :missing missing))))
  (setf (%session-edits session)
        (append (%session-edits session) (list (list name (copy-tree strength) nil))))
  name)

(defun remove-edit-variable (session name)
  "End the edit of the variable NAME of SESSION, dropping its wish; return T.
Signals OPTIMIZE-SESSION-ERROR, :NOT-AN-EDIT-VARIABLE."
  (check-type session session)
  (let ((edit (assoc name (%session-edits session))))
    (unless edit
      (session-error session :not-an-edit-variable name))
    (setf (%session-edits session) (remove edit (%session-edits session))
          (%session-problem session) nil
          (%session-answer session) nil)
    (when (third edit)
      (session-change session (list :remove-row (list :edit name))))
    t))

(defun session-edit-variables (session)
  "((name strength value) ...) for the edit variables of SESSION in order of
adding: the strength as given, the value NIL until one is suggested."
  (check-type session session)
  (copy-tree (%session-edits session)))

(defun suggest-value (session name number)
  "Set the wish of the edit variable NAME of SESSION to NUMBER, read as
constants are, and return it as a rational. From then on the session's
problem has the soft constraint
(:constraint (:edit NAME) (= NAME value) :strength S); a later suggestion
replaces the value. Signals OPTIMIZE-SYNTAX-ERROR for a NUMBER that is not
a finite real and OPTIMIZE-SESSION-ERROR, :NOT-AN-EDIT-VARIABLE."
  (check-type session session)
  (let ((value (or (exact-number number)
                   (syntax-error number "not a finite real number")))
        (edit (assoc name (%session-edits session))))
    (unless edit
      (session-error session :not-an-edit-variable name))
    (destructuring-bind (strength wish) (rest edit)
      (setf (%session-edits session)
            (substitute (list name strength value) edit (%session-edits session))
            (%session-problem session) nil
            (%session-answer session) nil)
      (if wish
          (session-change session (list :set-rhs (list :edit name) value))
          (multiple-value-bind (level weight)
              (read-strength strength (read-levels (%session-levels session)))
            (session-change session (list :add-row (list :edit name) '=
                                          (list (cons name 1)) value level weight)))))
    value))

;;; Updates and the last answer

(defun update (session &key budget)
  "Solve the problem of SESSION as it stands. Two values: the delta and the
status. When the status is :OPTIMAL or :FEASIBLE the values of the session
become the answer, and the delta lists (name old new) for exactly the
variables whose value is not = to the one before, in the order of the
session's variables; OLD is NIL for a variable that had no value. When it is
:INFEASIBLE, :UNBOUNDED or :BUDGET the delta is NIL and the values stay.
BUDGET is NIL or a non-negative integer."
  (check-type session session)
  (check-type budget (or null (integer 0)))
  (multiple-value-bind (status answer solution) (session-solve session :budget budget)
    (check-type status solution-status)
    (check-type solution (or null solution))
    (unless (or (null solution) (eq status (solution-status solution)))
      (invalid-solution (current-problem session) "an ~S answer with an ~S solution"
                        status (solution-status solution)))
    (cond ((member status '(:optimal :feasible))
           (let* ((answered (make-hash-table :test 'eq))
                  ;; complete before anything is assigned
                  (point (progn
                           ;; the first entry of a name wins, as with ASSOC
                           (when (listp answer)
                             (dolist (entry answer)
                               (when (and (consp entry)
                                          (not (nth-value 1 (gethash (car entry) answered))))
                                 (setf (gethash (car entry) answered) (cdr entry)))))
                           (loop for form in (%session-variables session)
                                 for name = (variable-name form)
                                 for value = (gethash name answered)
                                 do (unless (realp value)
                                      (invalid-solution
                                       (current-problem session)
                                       "an ~S answer without a value for ~S" status name))
                                 collect (cons name value))))
                  ;; The values before are a subsequence of the session's
                  ;; variables, in their order: walk the two together.
                  (delta (loop with before = (%session-point session)
                               for (name . value) in point
                               for old = (and before
                                              (eq (car (first before)) name)
                                              (pop before))
                               unless (and old (= (cdr old) value))
                                 collect (list name (and old (cdr old)) value))))
             (setf (%session-point session) point
                   (%session-status session) status
                   (%session-answer session) (or solution :stated))
             (values delta status)))
          (t
           (setf (%session-status session) status
                 (%session-answer session) (or solution :stated))
           (values nil status)))))

(defun session-status (session)
  "The status of the last UPDATE of SESSION; NIL before the first."
  (check-type session session)
  (%session-status session))

(defun session-values (session)
  "((name . value) ...) of the last :OPTIMAL or :FEASIBLE update of SESSION,
in the order of its variables; NIL before the first. A variable added since
has no entry; a removed one has left."
  (check-type session session)
  (copy-alist (%session-point session)))

(defun session-value (session name)
  "Two values: the value of the variable NAME in SESSION-VALUES and T; or NIL
and NIL."
  (check-type session session)
  (let ((entry (assoc name (%session-point session))))
    (if entry
        (values (cdr entry) t)
        (values nil nil))))

(defun stated-solution (session)
  "The status and the values of SESSION as a solution of its problem."
  (let* ((status (%session-status session))
         (point (and (member status '(:optimal :feasible))
                     (%session-point session))))
    (make-solution (current-problem session) status
                   :values point
                   :exact-p (and (member :exact (backend-capabilities (%session-backend session)))
                                 (every #'rationalp (mapcar #'cdr point))))))

(defun session-solution (session)
  "The answer of the last UPDATE of SESSION as a solution of the problem that
update solved, which is SESSION-PROBLEM: what the session shows, for a reader
of solutions (CHECK-CERTIFICATE, the acceptance criteria). It does not solve.
NIL when the problem has no answer: before the first UPDATE, and after a
change until the next one.

It is the solution SESSION-SOLVE gave, with its duals, certificate and
accuracy. A backend that gave none states only a status and values: those are
the solution, exact when the backend declares :EXACT and every value is a
rational. An answer without values has none here, although SESSION-VALUES
keeps the ones before."
  (check-type session session)
  (let ((answer (%session-answer session)))
    (if (eq answer :stated)
        (setf (%session-answer session) (stated-solution session))
        answer)))

(defun session-infeasible-core (session &key (minimal t) budget)
  "INFEASIBLE-CORE of the problem of SESSION as it stands, on its backend, with
MINIMAL and BUDGET as there."
  (check-type session session)
  (infeasible-core (session-problem session)
                   :backend (session-backend session)
                   :minimal minimal
                   :budget budget))
