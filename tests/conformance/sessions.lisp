(in-package #:optimize-protocol/conformance)

;;; Conformance, 0.2.0: sessions. Every backend runs this: its own session
;;; when it declares :SESSIONS, the protocol's re-solving session when it
;;; does not.
;;;
;;; Which optimal point a session holds is the backend's choice. A scripted
;;; session here has one optimal point at every update, worked out by hand,
;;; and is compared by delta; a generated one is compared at every update
;;; with a fresh solve of SESSION-PROBLEM by the oracle, in status,
;;; violation totals and objectives.

(defun expected-delta (before after)
  "The delta UPDATE must return when the values went from BEFORE to AFTER,
both ((name . value) ...): (name old new) for each name of AFTER whose
value is not = to the one in BEFORE, OLD being NIL for a name BEFORE does
not have."
  (loop for (name . value) in after
        for old = (assoc name before)
        unless (and old (= (cdr old) value))
          collect (list name (and old (cdr old)) value)))

(defun apply-session-operation (session operation)
  "Apply OPERATION, an element of a session script, to SESSION. What the
operation returns; for (:update), the delta and the status."
  (destructuring-bind (name &rest arguments) operation
    (ecase name
      (:add-constraint (add-constraint session (first arguments)))
      (:remove-constraint (remove-constraint session (first arguments)))
      (:add-variable (add-variable session (first arguments)))
      (:remove-variable (remove-variable session (first arguments)))
      (:add-edit-variable (add-edit-variable session (first arguments) (second arguments)))
      (:suggest-value (suggest-value session (first arguments) (second arguments)))
      (:remove-edit-variable (remove-edit-variable session (first arguments)))
      (:update (update session)))))

(defun run-session-script (backend problem script
                           &key (oracle (make-instance 'reference-backend)))
  "Make a session of BACKEND on PROBLEM and apply SCRIPT, a list of
operations as RANDOM-SESSION-SCRIPT writes them. At every (:update) the
session is compared with a fresh solve of its SESSION-PROBLEM by ORACLE, a
backend (the reference backend by default):

- the status UPDATE returns, and SESSION-STATUS, equal the oracle's;
- when :OPTIMAL: SESSION-VALUES names the session's variables in order,
  satisfies the required rows (PROBLEM-SATISFIED-P), and has the oracle's
  violation totals and objectives; the delta is exactly what changed
  between SESSION-VALUES before and after;
- otherwise: the delta is NIL and SESSION-VALUES is as it was;
- an update right after an :OPTIMAL update has an empty delta.

Two values: T when everything agreed, else NIL; and the disagreements, a
list of (index what expected actual), INDEX being the position of the
update in SCRIPT. It makes no Rove assertion: wrap it in OK."
  (let ((session (make-session problem :backend backend))
        (disagreements '())
        (after-optimal-update nil))
    (loop for operation in script
          for index from 0
          do (if (eq (first operation) :update)
                 (let ((before (session-values session)))
                   (multiple-value-bind (delta status) (update session)
                     (flet ((expect (what expected actual)
                              (unless (equal expected actual)
                                (push (list index what expected actual) disagreements))))
                       (let* ((current (session-problem session))
                              (fresh (solve current :backend oracle))
                              (values (session-values session)))
                         (expect :status (solution-status fresh) status)
                         (expect :session-status status (session-status session))
                         (cond ((and (eq status :optimal)
                                     (eq (solution-status fresh) :optimal))
                                (expect :names
                                        (mapcar #'variable-name (problem-variables current))
                                        (mapcar #'car values))
                                (expect :satisfied t
                                        (and (ignore-errors (problem-satisfied-p current values))
                                             t))
                                (expect :violation-totals
                                        (problem-violation-totals current (solution-values fresh))
                                        (ignore-errors
                                         (problem-violation-totals current values)))
                                (expect :objectives
                                        (stage-objectives current (solution-values fresh))
                                        (ignore-errors (stage-objectives current values)))
                                (expect :delta (expected-delta before values) delta)
                                (when after-optimal-update
                                  (expect :empty-delta nil delta)))
                               ((not (eq status :optimal))
                                (expect :delta nil delta)
                                (expect :values-kept before values))))
                       (setf after-optimal-update (eq status :optimal)))))
                 (progn
                   (apply-session-operation session operation)
                   (setf after-optimal-update nil))))
    (values (null disagreements) (reverse disagreements))))

(defun open-session (problem)
  "A session of the backend under test on PROBLEM."
  (make-session problem :backend *backend*))

(defun updated (session &rest keys)
  "What UPDATE returns, as a list: (delta status)."
  (multiple-value-list (apply #'update session keys)))

(defun split-problem ()
  "Two panels share a width of 100: total left + right = 100, the bare
relation at position 1 left >= 20, both at least 0, and even: left = right,
:weak. |left - right| = |2 left - 100| is least at left = 50 alone; with a
bound or a :strong wish on left it is least at the point of the allowed
interval nearest to 50, or to the wish. So every update of the scripted
sessions below has one optimal point."
  (make-problem :variables '((left :lower 0) (right :lower 0))
                :constraints '((:constraint total (= (+ left right) 100))
                               (>= left 20)
                               (:constraint even (= left right) :strength :weak))))

(defun expect-session-sound (session)
  "After an :OPTIMAL update: the values name the session's variables in
order, satisfy its required rows, and are what SESSION-VALUE reads."
  (let ((problem (session-problem session))
        (values (session-values session)))
    (ok (eq (session-status session) :optimal))
    (ok (equal (mapcar #'car values)
               (mapcar #'variable-name (problem-variables problem))))
    (ok (eq t (problem-satisfied-p problem values)))
    (ok (every (lambda (entry)
                 (equal (multiple-value-list (session-value session (car entry)))
                        (list (cdr entry) t)))
               values))
    (when (capable-p :exact)
      (ok (every #'rationalp (mapcar #'cdr values))))))

;;; A scripted session

(deftest a-session-does-not-solve-until-update
  (let ((session (open-session (split-problem))))
    (ok (typep session 'session))
    (ok (eq (session-backend session) *backend*))
    (ok (null (session-status session)))
    (ok (null (session-values session)))
    (ok (equal (multiple-value-list (session-value session 'left)) '(nil nil)))
    (ok (equal (problem-form (session-problem session))
               '(:problem
                 :variables ((left :lower 0) (right :lower 0))
                 :constraints ((:constraint total (= (+ left right) 100))
                               (:constraint 1 (>= left 20))
                               (:constraint even (= left right) :strength :weak))
                 :objective nil)))
    (ok (equal (updated session) '(((left nil 50) (right nil 50)) :optimal)))
    (expect-session-sound session)))

(deftest a-scripted-session
  (let ((session (open-session (split-problem))))
    (ok (equal (updated session) '(((left nil 50) (right nil 50)) :optimal)))
    ;; an empty delta when nothing changed
    (ok (equal (updated session) '(nil :optimal)))
    ;; a required row: left <= 40 pulls left to 40
    (ok (eql (add-constraint session '(<= left 40)) 2))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (updated session) '(((left 50 40) (right 50 60)) :optimal)))
    (expect-session-sound session)
    ;; removed: back to even
    (ok (eq t (remove-constraint session 2)))
    (ok (equal (updated session) '(((left 40 50) (right 60 50)) :optimal)))
    ;; a divider dragged: a :strong wish beats even, which is :weak
    (ok (eq (add-edit-variable session 'left) 'left))
    (ok (equal (updated session) '(nil :optimal)))
    (ok (eql (suggest-value session 'left 70) 70))
    (ok (equal (updated session) '(((left 50 70) (right 50 30)) :optimal)))
    (ok (eql (suggest-value session 'left 72) 72))
    (ok (equal (updated session) '(((left 70 72) (right 30 28)) :optimal)))
    (expect-session-sound session)
    (ok (equal (session-edit-variables session) '((left :strong 72))))
    (ok (equal (last (problem-constraints (session-problem session)))
               '((:constraint (:edit left) (= left 72) :strength :strong))))
    ;; dragged past what the required rows allow: the nearest, 20
    (ok (eql (suggest-value session 'left 21/2) 21/2))
    (ok (equal (updated session) '(((left 72 20) (right 28 80)) :optimal)))
    (ok (equal (problem-violations (session-problem session) (session-values session))
               '((even . 60) ((:edit left) . 19/2))))
    ;; the drag ends
    (ok (eq t (remove-edit-variable session 'left)))
    (ok (equal (updated session) '(((left 20 50) (right 80 50)) :optimal)))
    (ok (equal (updated session) '(nil :optimal)))))

(deftest a-session-with-variables-added-and-removed
  (let ((session (open-session (split-problem))))
    (updated session)
    ;; gap: no value until the next update, then from NIL; the others stay
    (ok (eq (add-variable session '(gap :lower 5 :upper 15)) 'gap))
    (ok (equal (multiple-value-list (session-value session 'gap)) '(nil nil)))
    (ok (eq (add-constraint session '(:constraint g (= gap 8))) 'g))
    (ok (equal (updated session) '(((gap nil 8)) :optimal)))
    (ok (equal (session-values session) '((left . 50) (right . 50) (gap . 8))))
    (expect-session-sound session)
    ;; in use while g mentions it
    (ok (signals (remove-variable session 'gap) 'optimize-session-error))
    (ok (eq t (remove-constraint session 'g)))
    (ok (eq t (remove-variable session 'gap)))
    ;; a removed variable leaves the values at the change
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    (ok (equal (updated session) '(nil :optimal)))
    (expect-session-sound session)))

(deftest a-session-keeps-its-values-across-an-infeasible-update
  (let ((session (open-session (split-problem))))
    (updated session)
    ;; left >= 20 against left <= 10
    (ok (eq (add-constraint session '(:constraint narrow (<= left 10))) 'narrow))
    (ok (equal (updated session) '(nil :infeasible)))
    (ok (eq (session-status session) :infeasible))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    ;; the session's core, by constraint id
    (ok (equal (multiple-value-list (session-infeasible-core session)) '((1 narrow) t)))
    ;; it keeps working: still infeasible, then feasible again
    (ok (equal (updated session) '(nil :infeasible)))
    (ok (eq t (remove-constraint session 'narrow)))
    (ok (eq (add-constraint session '(:constraint narrow (<= left 45))) 'narrow))
    (ok (equal (updated session) '(((left 50 45) (right 50 55)) :optimal)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '(nil nil)))
    (expect-session-sound session))
  ;; infeasible from the first update: no values to keep
  (let ((session (open-session
                  (make-problem :variables '(x)
                                :constraints '((:constraint lo (>= x 5))
                                               (:constraint hi (<= x 3))
                                               (:constraint s (= x 4) :strength :weak))))))
    (ok (equal (updated session) '(nil :infeasible)))
    (ok (null (session-values session)))
    (ok (equal (multiple-value-list (session-infeasible-core session)) '((lo hi) t)))
    (ok (eq t (remove-constraint session 'lo)))
    ;; s: x = 4 under hi: x <= 3 is nearest at 3
    (ok (equal (updated session) '(((x nil 3)) :optimal)))))

(deftest a-session-with-an-objective
  ;; the objective of a session does not change; it comes after the wishes
  (let ((session (open-session (make-problem :variables '(x)
                                             :constraints '((:constraint c (>= x 1)))
                                             :objective '(:minimize x)))))
    (ok (equal (updated session) '(((x nil 1)) :optimal)))
    (ok (eq (add-edit-variable session 'x :weak) 'x))
    (ok (eql (suggest-value session 'x 6) 6))
    (ok (equal (updated session) '(((x 1 6)) :optimal)))
    (ok (eq t (remove-edit-variable session 'x)))
    (ok (equal (updated session) '(((x 6 1)) :optimal)))
    ;; unbounded: the values stay
    (ok (eq t (remove-constraint session 'c)))
    (ok (equal (updated session) '(nil :unbounded)))
    (ok (eq (session-status session) :unbounded))
    (ok (equal (session-values session) '((x . 1))))
    ;; no integer id so far: the first bare relation is 0
    (ok (eql (add-constraint session '(>= x 3)) 0))
    (ok (equal (updated session) '(((x 1 3)) :optimal)))))

(deftest budget-in-a-session
  (let ((session (open-session (split-problem))))
    ;; every update takes a step
    (ok (equal (updated session :budget 0) '(nil :budget)))
    (ok (eq (session-status session) :budget))
    (ok (null (session-values session)))
    ;; the session is still usable, and the next update goes on
    (ok (equal (updated session) '(((left nil 50) (right nil 50)) :optimal)))
    (add-constraint session '(<= left 40))
    (ok (equal (updated session :budget 0) '(nil :budget)))
    (ok (equal (session-values session) '((left . 50) (right . 50))))
    ;; STORE-VALUE goes on to the answer
    (let* ((signals 0)
           (answer (handler-bind ((optimize-budget-exceeded
                                    (lambda (condition)
                                      (incf signals)
                                      (store-value 1000000 condition))))
                     (updated session :budget 0))))
      (ok (equal answer '(((left 50 40) (right 50 60)) :optimal)))
      (ok (>= signals 1)))
    (expect-session-sound session)))

(deftest misuse-of-a-session-leaves-it-as-it-was
  (let ((session (open-session (split-problem))))
    (updated session)
    (add-edit-variable session 'left)
    (suggest-value session 'left 70)
    (let ((form (problem-form (session-problem session))))
      (flet ((reason-of (thunk)
               (handler-case (progn (funcall thunk) nil)
                 (optimize-session-error (condition)
                   (optimize-session-error-reason condition)))))
        (ok (eq (reason-of (lambda () (remove-constraint session 'nope))) :unknown-constraint))
        (ok (eq (reason-of (lambda () (remove-constraint session (list :lower 'left))))
                :unknown-constraint))
        (ok (eq (reason-of (lambda () (remove-constraint session (list :edit 'left))))
                :unknown-constraint))
        (ok (eq (reason-of (lambda () (remove-variable session 'nope))) :unknown-variable))
        (ok (eq (reason-of (lambda () (remove-variable session 'right))) :variable-in-use))
        (ok (eq (reason-of (lambda () (suggest-value session 'right 1))) :not-an-edit-variable))
        (ok (eq (reason-of (lambda () (remove-edit-variable session 'right)))
                :not-an-edit-variable))
        (ok (eq (reason-of (lambda () (add-edit-variable session 'left)))
                :already-an-edit-variable)))
      (ok (signals (add-constraint session '(<= nope 1)) 'optimize-syntax-error))
      (ok (signals (add-constraint session '(:constraint total (<= left 1)))
                   'optimize-syntax-error))
      (ok (signals (add-variable session 'left) 'optimize-syntax-error))
      (ok (signals (add-edit-variable session 'right :required) 'optimize-syntax-error))
      ;; nothing changed, and the next update moves what the wish moves
      (ok (equal (problem-form (session-problem session)) form))
      (ok (equal (session-values session) '((left . 50) (right . 50))))
      (ok (equal (updated session) '(((left 50 70) (right 50 30)) :optimal))))))

;;; Generated sessions against the oracle

(defun expect-session-script (problem script)
  (multiple-value-bind (agreed disagreements)
      (run-session-script *backend* problem script)
    (ok (null disagreements))
    (ok (eq agreed t))))

(deftest-parametrize generated-sessions-equal-the-oracle
    ((seed) :rows (loop for seed from 0 below 30 collect (list seed)))
  (multiple-value-bind (problem script) (random-session-script seed)
    (expect-session-script problem script)))

(deftest-parametrize generated-one-variable-sessions-equal-the-oracle
    ((seed) :rows (loop for seed from 200 below 220 collect (list seed)))
  (multiple-value-bind (problem script)
      (random-session-script seed :length 12 :variables 1 :max-variables 2)
    (expect-session-script problem script)))

(deftest a-script-as-data
  ;; a script written by hand, in the operations RANDOM-SESSION-SCRIPT uses
  (expect-session-script
   (split-problem)
   '((:update)
     (:update)
     (:add-constraint (<= left 40))
     (:update)
     (:add-edit-variable left (:medium 2))
     (:suggest-value left 30)
     (:update)
     (:add-constraint (:constraint narrow (<= left 10)))
     (:update)
     (:remove-constraint narrow)
     (:remove-edit-variable left)
     (:add-variable (gap :lower 5 :upper 15))
     (:update)
     (:remove-variable gap)
     (:update)
     (:update))))
