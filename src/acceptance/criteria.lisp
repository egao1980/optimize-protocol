(in-package #:optimize-protocol/acceptance)

;;; Criteria: logic-protocol rules, facts and a goal, as data. The goal is
;;; a Boolean program over atoms; it is compiled to Datalog rules, one
;;; relation :CRITERION-N per node, so that logic-protocol decides it with
;;; the rest. Nothing here looks at an answer.

(defclass criteria ()
  ((rules :initarg :rules :reader criteria-rules
          :documentation "logic-protocol rules, as given.")
   (facts :initarg :facts :reader criteria-facts
          :documentation "Ground atoms added to those of the answer, as given.")
   (goal :initarg :goal :reader criteria-goal
         :documentation "The Boolean program that must hold, as given."))
  (:documentation "What an answer is judged by. Immutable: EXTEND-CRITERIA
makes new criteria."))

(defmethod print-object ((criteria criteria) stream)
  (print-unreadable-object (criteria stream :type t :identity t)
    (format stream "~D rule~:P, goal ~S"
            (length (criteria-rules criteria)) (criteria-goal criteria))))

;;; The goal: atom | (and goal...) | (or goal...) | (not goal)

(defun goal-connective (goal)
  "The connective of GOAL, :AND, :OR or :NOT, recognised by name in any
package; NIL when GOAL does not start with one."
  (and (consp goal)
       (symbolp (first goal))
       (find (symbol-name (first goal)) '(:and :or :not) :test #'string=)))

(defun proper-list-p (object)
  "True when OBJECT is a list that ends in NIL: not dotted, not circular."
  (do ((slow object (cdr slow))
       (fast object (cddr fast)))
      (nil)
    (cond ((null fast) (return t))
          ((atom fast) (return nil))
          ((null (cdr fast)) (return t))
          ((atom (cdr fast)) (return nil))
          ((eq (cddr fast) (cdr slow)) (return nil)))))

(defun check-goal (goal &optional (whole goal))
  "GOAL when it is in the grammar; else OPTIMIZE-SYNTAX-ERROR with WHOLE,
the goal it is a part of, as its form."
  (flet ((refuse (reason &rest arguments)
           (error 'optimize-syntax-error
                  :form whole :reason (apply #'format nil reason arguments))))
    (let ((connective (goal-connective goal)))
      (cond ((null connective)
             (unless (logic-protocol:logic-atom-p goal)
               (refuse "~S is not an atom, (and goal...), (or goal...) or (not goal)" goal)))
            ((not (proper-list-p goal))
             (refuse "~S is not a proper list" goal))
            ((and (eq connective :not) (/= (length goal) 2))
             (refuse "~S: not takes one goal" goal))
            (t
             (dolist (part (rest goal))
               (check-goal part whole)))))
    goal))

(defun make-criteria (&key rules facts (goal '(and)))
  "Criteria: RULES, logic-protocol rules (rule HEAD :- BODY...); FACTS,
ground atoms added to those of the answer; GOAL, a Boolean program
atom | (and goal...) | (or goal...) | (not goal), which must hold. (and)
holds, (or) does not. A goal outside the grammar is an
OPTIMIZE-SYNTAX-ERROR. A rule or fact logic-protocol refuses is its own
LOGIC-ERROR, from JUDGE."
  (check-type rules list)
  (check-type facts list)
  (check-goal goal)
  (make-instance 'criteria :rules rules :facts facts :goal goal))

(defun extend-criteria (criteria &key rules facts (goal nil goal-p))
  "New criteria: those of CRITERIA with RULES and FACTS after its own, and
GOAL in place of its goal when given."
  (check-type criteria criteria)
  (make-criteria :rules (append (criteria-rules criteria) rules)
                 :facts (append (criteria-facts criteria) facts)
                 :goal (if goal-p goal (criteria-goal criteria))))

;;; The goal compiler

(defstruct (goal-node (:constructor make-goal-node (goal kind head children))
                      (:copier nil))
  "A node of a compiled goal: the GOAL it stands for, its KIND (:ATOM,
:AND, :OR or :NOT), the atom HEAD that holds when the goal does, and the
nodes of its parts."
  (goal nil :read-only t)
  (kind :atom :type (member :atom :and :or :not) :read-only t)
  (head nil :type cons :read-only t)
  (children '() :type list :read-only t))

(defun compile-goal (goal)
  "Two values: the logic-protocol rules that state GOAL, one relation
:CRITERION-N per node, numbered from 0 in preorder; and the root node.
Every atom has a node of its own, so a negation is always over a ground
head. (and) is a rule without a body; (or) has no rule, so nothing derives
it."
  (let ((counter -1)
        (rules '()))
    (labels ((rule (head &rest body)
               (push `(logic-protocol:rule ,head ,@(and body (cons :- body))) rules))
             (walk (goal)
               (let* ((head (list (intern (format nil "CRITERION-~D" (incf counter))
                                          :keyword)))
                      (kind (or (goal-connective goal) :atom))
                      (children (and (not (eq kind :atom))
                                     (mapcar #'walk (rest goal))))
                      (heads (mapcar #'goal-node-head children)))
                 (ecase kind
                   (:atom (rule head goal))
                   (:and (apply #'rule head heads))
                   (:or (dolist (part heads) (rule head part)))
                   (:not (rule head `(not ,(first heads)))))
                 (make-goal-node goal kind head children))))
      (let ((root (walk goal)))
        (values (nreverse rules) root)))))

;;; The default criteria

(defconstant +default-coarseness-limit+ 1
  "The limit on the coarseness of a quantity the default criteria state, as
the fact (:coarseness-limit 1): an interval whose half-width exceeds the
expected size of the quantity says nothing about it.")

(defvar *default-criteria*
  (make-criteria
   :rules '((logic-protocol:rule (:outside ?k ?s)
                                 :- (:measured ?k ?s ?lo ?hi) (:at-least ?k ?s ?l) (< ?hi ?l))
            (logic-protocol:rule (:outside ?k ?s)
                                 :- (:measured ?k ?s ?lo ?hi) (:at-most ?k ?s ?u) (> ?lo ?u))
            (logic-protocol:rule (:crossing ?k ?s)
                                 :- (:measured ?k ?s ?lo ?hi) (:at-least ?k ?s ?l) (< ?lo ?l) (>= ?hi ?l))
            (logic-protocol:rule (:crossing ?k ?s)
                                 :- (:measured ?k ?s ?lo ?hi) (:at-most ?k ?s ?u) (> ?hi ?u) (<= ?lo ?u))
            (logic-protocol:rule (:answered) :- (:status :optimal))
            (logic-protocol:rule (:answered) :- (:status :feasible))
            (logic-protocol:rule (:contradicted) :- (:outside ?k ?s))
            (logic-protocol:rule (:unsure) :- (:strict ?k) (:crossing ?k ?s))
            (logic-protocol:rule (:coarse)
                                 :- (:accuracy ?a) (:accuracy-limit ?l) (> ?a ?l))
            ;; The interval and the estimate decide nothing: they are in the
            ;; body so that the explanation names them.
            (logic-protocol:rule (:wide ?k ?s)
                                 :- (:coarseness ?k ?s ?r) (:coarseness-limit ?l) (> ?r ?l)
                                 (:measured ?k ?s ?lo ?hi) (:expected ?k ?s ?e))
            (logic-protocol:rule (:coarse) :- (:wide ?k ?s)))
   :facts (list (list :coarseness-limit +default-coarseness-limit+))
   :goal '(and (:answered) (not (:contradicted)) (not (:unsure)) (not (:coarse))))
  "The modest criteria: there is an answer, proven optimal or not, nothing
the problem requires is contradicted by the interval facts, and no interval
is wide compared with the expected size of its quantity. A quantity is
outside when its whole interval misses a limit, and crossing when the limit
lies inside its interval. It is wide when its coarseness, the half-width of
its interval over its estimate, exceeds a :COARSENESS-LIMIT; one without an
estimate is not judged for that. The fact (:strict KIND) makes crossing not
good enough for that kind; (:coarseness-limit L) with L below
+DEFAULT-COARSENESS-LIMIT+ is a stricter limit, and a looser one needs
criteria of its own; (:accuracy-limit L) refuses an answer coarser than L; a
limit on :GAP or :RELATIVE-GAP says how far from proven is good enough.")
