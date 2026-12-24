(in-package #:optimize-protocol/acceptance)

;;; Judging: the facts of the answer, the criteria's and the caller's go
;;; into one logic-protocol program on a logic-backend-datalog backend of
;;; the judge's own, with the criteria's rules and the compiled goal. The
;;; verdict, the results and the explanation are what HOLDS-P and EXPLAIN
;;; say of that program. Lisp measures and prints; it compares nothing that
;;; decides acceptance.

(defclass judgement ()
  ((solution :initarg :solution :reader judgement-solution
             :documentation "The solution judged.")
   (criteria :initarg :criteria :reader judgement-criteria
             :documentation "The criteria it was judged by.")
   (facts :initarg :facts :reader judgement-facts
          :documentation "The base facts: the answer's, the criteria's, then the caller's.")
   (accepted-p :initarg :accepted-p :reader judgement-accepted-p
               :documentation "T when the goal holds, else NIL.")
   (results :initarg :results :reader judgement-results
            :documentation "((goal . T|NIL) ...): one entry per part of a goal
(and g1 ... gn), in order; of any other goal one entry, the goal.")
   (explanation :initarg :explanation :reader judgement-explanation
                :documentation "The explanation, text: a head line and one line per result.")
   (program :initarg :program :reader judgement-program
            :documentation "The logic-protocol program the judgement was read from."))
  (:documentation "What JUDGE says of a solution. Immutable."))

(defmethod print-object ((judgement judgement) stream)
  (print-unreadable-object (judgement stream :type t :identity t)
    (format stream "~:[not accepted~;accepted~], status ~S"
            (judgement-accepted-p judgement) (judgement-status judgement))))

(defun judgement-status (judgement)
  "The status of the solution judged. It and JUDGEMENT-ACCEPTED-P are
independent."
  (solution-status (judgement-solution judgement)))

(defun judgement-query (judgement pattern)
  "The answers of logic-protocol's QUERY for PATTERN over the facts of
JUDGEMENT and everything its criteria derive from them."
  (logic-protocol:query (judgement-program judgement) pattern))

;;; Printing: symbols by name in lower case and without a package,
;;; keywords with their colon, numbers as rationals.

(defun write-term (term stream)
  "Write TERM, a goal, a literal or a fact, to STREAM."
  (typecase term
    (cons
     (write-char #\( stream)
     (loop for (element . more) on term
           do (write-term element stream)
              (cond ((consp more) (write-char #\Space stream))
                    (more (write-string " . " stream)
                          (write-term more stream))))
     (write-char #\) stream))
    (keyword
     (write-char #\: stream)
     (write-string (string-downcase (symbol-name term)) stream))
    (symbol
     (write-string (string-downcase (symbol-name term)) stream))
    (t
     (let ((*print-base* 10) (*print-radix* nil) (*print-readably* nil)
           (*print-escape* t) (*print-pretty* nil))
       (prin1 term stream)))))

;;; The explanation

(defun missing-literals (program node)
  "The literals logic-protocol's why-not names for the atom of NODE, which
does not hold, each once. EXPLAIN takes a fact, so an atom with variables
is asked through the head of its node; so is an atom the why-not gives no
reason for, a relation no rule derives."
  (flet ((reasons (fact)
           (let ((trace (logic-protocol:explain program fact)))
             (when (typep trace 'logic-protocol:why-not)
               (remove-duplicates
                (mapcar #'logic-protocol:reason-literal
                        (logic-protocol:why-not-reasons trace))
                :test #'equal :from-end t)))))
    (let ((atom (goal-node-goal node)))
      (or (and (logic-protocol:ground-atom-p atom) (reasons atom))
          (reasons (goal-node-head node))))))

(defun forbidden-facts (program node)
  "The base facts of one proof of the atom under NODE, a (not ATOM) that
does not hold: the facts that make the forbidden thing true."
  (let ((proof (logic-protocol:explain
                program (goal-node-head (first (goal-node-children node))))))
    (when (typep proof 'logic-protocol:proof)
      (logic-protocol:proof-base-facts proof))))

(defun write-result (program node held-p stream)
  "One result line for NODE and, when it does not hold, what logic-protocol
says of it: under a (not ATOM) the facts of a proof of the atom, under an
atom a line `no LITERAL' per reason, under any other goal nothing more."
  (format stream "~%  ~:[failed~;held~] " held-p)
  (write-term (goal-node-goal node) stream)
  (unless held-p
    (let ((kind (goal-node-kind node))
          (children (goal-node-children node)))
      (cond ((eq kind :atom)
             (dolist (literal (missing-literals program node))
               (format stream "~%    no ")
               (write-term literal stream)))
            ((and (eq kind :not) (eq (goal-node-kind (first children)) :atom))
             (dolist (fact (forbidden-facts program node))
               (format stream "~%    ")
               (write-term fact stream)))))))

(defun explanation-text (program status accuracy accepted-p nodes results)
  "The explanation: the head line, then one line per result with its
detail lines."
  (with-output-to-string (stream)
    (format stream "~:[not accepted~;accepted~]: status " accepted-p)
    (write-term status stream)
    (write-string ", accuracy " stream)
    (write-term accuracy stream)
    (loop for node in nodes
          for (nil . held-p) in results
          do (write-result program node held-p stream))))

(defun explain-judgement (judgement &optional (stream *standard-output*))
  "Write the explanation of JUDGEMENT to STREAM. Returns JUDGEMENT."
  (write-string (judgement-explanation judgement) stream)
  judgement)

;;; The judge

(defun result-nodes (root)
  "The nodes JUDGEMENT-RESULTS reports: the parts of a top-level AND, in
order; of any other goal the goal itself."
  (if (eq (goal-node-kind root) :and)
      (goal-node-children root)
      (list root)))

(defun judge (solution &key (criteria *default-criteria*) accuracy facts)
  "Judge SOLUTION by CRITERIA: a judgement, whether the answer is accepted
or not. The facts are those of the answer read with ACCURACY (see
ANSWER-FACTS), those of the criteria, then FACTS, the caller's purpose:
more facts of the same kinds. The decision is logic-protocol's, on a
logic-backend-datalog backend of the judge's own. A rule or a fact
logic-protocol refuses is its own LOGIC-ERROR."
  (check-type criteria criteria)
  (let ((status (solution-status solution))
        (accuracy-used (accuracy-used solution accuracy))
        (base (append (answer-facts solution :accuracy accuracy)
                      (criteria-facts criteria)
                      facts)))
    (multiple-value-bind (goal-rules root) (compile-goal (criteria-goal criteria))
      (let* ((program (logic-protocol:make-program
                       :backend (logic-backend-datalog:make-datalog-backend)
                       :rules (append (criteria-rules criteria) goal-rules)
                       :facts base))
             (nodes (result-nodes root))
             (accepted-p (and (logic-protocol:holds-p program (goal-node-head root)) t))
             (results (loop for node in nodes
                            collect (cons (goal-node-goal node)
                                          (and (logic-protocol:holds-p
                                                program (goal-node-head node))
                                               t)))))
        (make-instance 'judgement
                       :solution solution :criteria criteria :facts base
                       :accepted-p accepted-p :results results :program program
                       :explanation (explanation-text program status accuracy-used
                                                      accepted-p nodes results))))))
