(in-package #:optimize-protocol/tests)

;;; Stand-ins for a heuristic backend, written with the public interface
;;; only. They are not backends to ship.
;;;
;;; CLIMBER is a seeded hill climber with restarts over the sources of moves
;;; of its run. It is the backend the anytime laws are shown on
;;; (tests/anytime.lisp) and the one that must pass the heuristic
;;; conformance suite. One step is one point looked at: the first step looks
;;; at the start (the hint, completed with the value nearest 0 inside the
;;; bounds); a later step draws a source, asks it for a move and looks at
;;; the point it leads to, or, after PATIENCE steps that made nothing
;;; better, at a point drawn inside the bounds. A point is scored by how
;;; much it breaks the rows and integrality, then by its objective; the
;;; climber moves to a point that is not worse. A feasible point better than
;;; every one before is reported as the incumbent; while there is none, the
;;; least-violating point is reported as the nearest. Infeasible points are
;;; searched through and never reported as incumbents.
;;;
;;; Everything its search depends on is in the run: stopping after any step
;;; and going on changes nothing.
;;;
;;; The wrong ones, each of which must fail the heuristic suite for its own
;;; reason: SLOPPY (reports its first point as feasible, whatever it
;;; breaks), SEEDLESS (draws from a source of its own, not from the seed),
;;; BOASTFUL (not anytime: answers :OPTIMAL without a proof), FORGETFUL
;;; (starts again at every advance), HASTY (stops at the first feasible
;;; point), DEAF (ignores the hint).
;;;
;;; PUPPET is an :ANYTIME backend that searches nothing: each step of its
;;; run calls the next function of a script with the run, so a test says
;;; exactly what a backend reports and when.

(defclass climber ()
  ((patience :initarg :patience :initform 12 :reader climber-patience)
   (run-class :initarg :run-class :initform 'climber-run :reader climber-run-class)
   ;; (problem seed hint moves) per BACKEND-RUN, newest first
   (made :initform '() :accessor climber-made))
  (:documentation "A seeded hill climber with restarts: the honest stand-in."))

(defmethod backend-capabilities ((backend climber))
  (list :linear :integer :black-box :anytime :moves :heuristic))

(defclass climber-run (anytime-run)
  ((backend :initarg :backend :reader climb-backend)
   (problem :initarg :problem :reader climb-problem)
   (moves :initarg :moves :reader climb-moves)
   (seed :initarg :seed :reader climb-seed)
   (random :initarg :random :accessor climb-random)
   (start :initarg :start :reader climb-start)
   (current :initform nil :accessor climb-current)  ; NIL until the first step
   (score :initform nil :accessor climb-score)      ; (violation . cost) of CURRENT
   (best :initform nil :accessor climb-best)        ; the cost of the incumbent
   (least :initform nil :accessor climb-least)      ; the violation of the nearest
   (idle :initform 0 :accessor climb-idle)          ; steps since something got better
   (steps :initform 0 :accessor climb-steps)))

(defmethod run-steps ((run climber-run))
  (climb-steps run))

;;; Scoring a point, through the public readers

(defun point-violation (problem point)
  "By how much POINT breaks the rows of PROBLEM, summed, plus how far its
integer variables are from integers. 0 exactly when it is a point of the
problem."
  (flet ((value (name) (cdr (assoc name point))))
    (+ (loop for (nil relation terms rhs) in (problem-rows problem)
             for left = (loop for (name . coefficient) in terms
                              sum (* coefficient (value name)))
             sum (ecase relation
                   (<= (max 0 (- left rhs)))
                   (>= (max 0 (- rhs left)))
                   (= (abs (- left rhs)))))
       (loop for name in (problem-integer-variables problem)
             sum (abs (- (value name) (round (value name))))))))

(defun point-cost (problem point)
  "The objective of PROBLEM at POINT as a number to make small: negated
under :MAXIMIZE, 0 without an objective."
  (let ((objective (problem-objective-value problem point)))
    (cond ((null objective) 0)
          ((eq (problem-objective-terms problem) :maximize) (- objective))
          (t objective))))

(defun broken-rows (problem point)
  "The ids of the rows of PROBLEM that POINT breaks, in row order."
  (flet ((value (name) (cdr (assoc name point))))
    (loop for (id relation terms rhs) in (problem-rows problem)
          for left = (loop for (name . coefficient) in terms
                           sum (* coefficient (value name)))
          unless (ecase relation
                   (<= (<= left rhs))
                   (>= (>= left rhs))
                   (= (= left rhs)))
            collect id)))

(defun better-score-p (new old)
  (or (< (car new) (car old))
      (and (= (car new) (car old)) (< (cdr new) (cdr old)))))

;;; Points

(defun start-point (problem hint)
  "The hint, completed: a variable it does not name starts at the value
nearest 0 inside its bounds; an integer variable starts at an integer."
  (loop for variable in (problem-variables problem)
        for name = (variable-name variable)
        for lower = (variable-lower variable)
        for upper = (variable-upper variable)
        for given = (assoc name hint)
        for value = (cond (given (cdr given))
                          ((and lower (> lower 0)) lower)
                          ((and upper (< upper 0)) upper)
                          (t 0))
        collect (cons name (if (eq (variable-kind variable) :real)
                               value
                               (round value)))))

(defun drawn-point (problem current random)
  "A point drawn inside the bounds: an integer variable anywhere in its
range, a real one on a sixteenth of its span; a variable without both
bounds keeps its value of CURRENT."
  (loop for variable in (problem-variables problem)
        for name = (variable-name variable)
        for lower = (variable-lower variable)
        for upper = (variable-upper variable)
        collect (cons name
                      (cond ((not (and lower upper))
                             (cdr (assoc name current)))
                            ((eq (variable-kind variable) :real)
                             (if (< lower upper)
                                 (+ lower (* (- upper lower)
                                             (/ (random-integer random 17) 16)))
                                 lower))
                            ((<= (ceiling lower) (floor upper))
                             (+ (ceiling lower)
                                (random-integer random
                                                (1+ (- (floor upper) (ceiling lower))))))
                            (t (cdr (assoc name current)))))))

;;; The search

(defgeneric climb-finished-p (run)
  (:documentation "True when the search of RUN has nothing more to do.")
  (:method ((run climber-run))
    (let ((problem (climb-problem run)))
      (and (climb-current run)
           (or (null (climb-moves run))
               ;; without an objective the first feasible point is the answer
               (and (climb-best run) (null (problem-objective problem))))))))

(defgeneric climb-consider (run point score)
  (:documentation "Report POINT, whose score is SCORE, when it is the best
feasible point so far, or the nearest while there is none. True when the
protocol says to stop.")
  (:method ((run climber-run) point score)
    (destructuring-bind (violation . cost) score
      (cond ((zerop violation)
             (when (or (null (climb-best run)) (< cost (climb-best run)))
               (setf (climb-best run) cost)
               (report-incumbent run point)))
            ((and (null (climb-best run))
                  (or (null (climb-least run)) (< violation (climb-least run))))
             (setf (climb-least run) violation)
             (report-nearest run point)
             nil)))))

(defun climb-step (run)
  "One step of RUN: look at one point. True when the protocol says to stop.
The state is complete before anything is reported."
  (let* ((problem (climb-problem run))
         (random (climb-random run))
         (current (climb-current run))
         (jump (or (null current)
                   (>= (climb-idle run) (climber-patience (climb-backend run)))))
         (candidate
           (cond ((null current)
                  (climb-start run))
                 (jump
                  (drawn-point problem current random))
                 (t
                  (let* ((sources (climb-moves run))
                         (source (nth (random-integer random (length sources)) sources))
                         (move (propose-move source problem current random)))
                    (and move (apply-move problem current move)))))))
    (incf (climb-steps run))
    (cond ((null candidate)
           (incf (climb-idle run))
           nil)
          (t
           (let ((score (cons (point-violation problem candidate)
                              (point-cost problem candidate))))
             (cond ((or jump (better-score-p score (climb-score run)))
                    (setf (climb-current run) candidate
                          (climb-score run) score
                          (climb-idle run) 0))
                   ((equal score (climb-score run))
                    ;; sideways: move, and count it as nothing better
                    (setf (climb-current run) candidate)
                    (incf (climb-idle run)))
                   (t
                    (incf (climb-idle run))))
             (climb-consider run candidate score))))))

(defmethod backend-run ((backend climber) problem &key seed hint moves)
  (push (list problem seed hint moves) (climber-made backend))
  (make-instance (climber-run-class backend)
                 :backend backend :problem problem :moves moves :seed seed
                 :random (make-random-source seed)
                 :start (start-point problem hint)))

(defmethod run-advance ((run climber-run) &key budget)
  (let ((allowed budget)
        (taken 0))
    (loop
      (when (climb-finished-p run)
        (return :finished))
      (when (and allowed (>= taken allowed))
        (let ((more (signal-budget-exceeded budget)))
          (if more
              (incf allowed more)
              (return :budget))))
      (when (run-deadline-passed-p run)
        (return :budget))
      (incf taken)
      (when (climb-step run)
        (return :budget)))))

(defun climber (&rest initargs)
  (apply #'make-instance 'climber initargs))

;;; The wrong ones

(defclass sloppy-run (climber-run) ())

(defmethod climb-consider ((run sloppy-run) point score)
  ;; the first point it sees is its answer, whatever it breaks
  (if (climb-best run)
      (call-next-method)
      (progn (setf (climb-best run) (cdr score))
             (report-incumbent run point))))

(defun sloppy-climber ()
  "Reports an infeasible point as its incumbent."
  (make-instance 'climber :run-class 'sloppy-run))

(defclass seedless-climber (climber)
  ((draws :initform 0 :accessor seedless-climber-draws)))

(defmethod backend-run ((backend seedless-climber) problem &key seed hint moves)
  (declare (ignore seed))
  ;; a source of its own: every run draws differently
  (call-next-method backend problem
                    :seed (incf (seedless-climber-draws backend))
                    :hint hint :moves moves))

(defun seedless-climber ()
  "Ignores the seed."
  (make-instance 'seedless-climber))

(defclass forgetful-run (climber-run) ())

(defmethod run-advance :before ((run forgetful-run) &key budget)
  (declare (ignore budget))
  ;; every advance starts the search again
  (setf (climb-random run) (make-random-source (climb-seed run))
        (climb-current run) nil
        (climb-score run) nil
        (climb-idle run) 0))

(defun forgetful-climber ()
  "Loses the state of its search between advances."
  (make-instance 'climber :run-class 'forgetful-run))

(defclass hasty-run (climber-run) ())

(defmethod climb-finished-p ((run hasty-run))
  (or (climb-best run) (call-next-method)))

(defun hasty-climber ()
  "Stops at the first feasible point it finds."
  (make-instance 'climber :run-class 'hasty-run))

(defclass deaf-climber (climber) ())

(defmethod backend-run ((backend deaf-climber) problem &key seed hint moves)
  (declare (ignore hint))
  (call-next-method backend problem :seed seed :hint nil :moves moves))

(defun deaf-climber ()
  "Ignores the hint."
  (make-instance 'deaf-climber))

(defclass boastful-backend ()
  ((inner :initform (make-instance 'climber) :reader boastful-backend-inner))
  (:documentation "Not anytime: one solve, which is a climb, and an answer
that says :OPTIMAL with nothing to prove it."))

(defmethod backend-capabilities ((backend boastful-backend))
  (list :linear :integer :black-box :heuristic))

(defmethod backend-solve ((backend boastful-backend) problem &key budget)
  (let ((found (solve problem :backend (boastful-backend-inner backend)
                              :seed 0 :budget (or budget 300))))
    (if (solution-values found)
        (make-solution problem :optimal :values (solution-values found))
        (make-solution problem :budget))))

(defun boastful-backend ()
  (make-instance 'boastful-backend))

;;; The puppet

(defclass puppet ()
  ((script :initarg :script :initform '() :reader puppet-script)
   (capabilities :initarg :capabilities
                 :initform (list :linear :integer :black-box :anytime)
                 :reader puppet-capabilities))
  (:documentation "An :ANYTIME backend whose run does what its script says:
a list of functions of the run, one per step; a true value ends the
advance. The run is finished when the script is."))

(defmethod backend-capabilities ((backend puppet))
  (puppet-capabilities backend))

(defclass puppet-run (anytime-run)
  ((script :initarg :script :accessor puppet-run-script)
   (steps :initform 0 :accessor puppet-run-steps)
   ;; the budgets RUN-ADVANCE was called with, newest first
   (advances :initform '() :accessor puppet-run-advances)))

(defmethod backend-run ((backend puppet) problem &key seed hint moves)
  (declare (ignore problem seed hint moves))
  (make-instance 'puppet-run :script (copy-list (puppet-script backend))))

(defmethod run-steps ((run puppet-run))
  (puppet-run-steps run))

(defmethod run-advance ((run puppet-run) &key budget)
  (push budget (puppet-run-advances run))
  (loop
    (when (null (puppet-run-script run))
      (return :finished))
    (let ((action (pop (puppet-run-script run))))
      (incf (puppet-run-steps run))
      (when (funcall action run)
        (return :budget)))))

(defun puppet (&rest script)
  (make-instance 'puppet :script script))

(defun reporting (x y &rest keys)
  "A step that reports the point (X Y) as an incumbent and stops when the
protocol says so."
  (lambda (run)
    (apply #'report-incumbent run (list (cons 'x x) (cons 'y y)) keys)))

(defun pausing ()
  "A step that does nothing and ends the advance."
  (constantly t))

;;; The stand-in itself

(deftest-parametrize a-point-is-scored-by-what-it-breaks
    ((x y violation broken cost)
     ;; the whole numbers: c: x + y <= 4, d: x <= 3, both in [0, 5];
     ;; maximise 3x + 2y
     :rows '((3 1 0 () -11)
             (0 0 0 () 0)
             ;; c by 1, d by 1
             (4 1 2 (c d) -14)
             ;; c by 6, d by 2
             (5 5 8 (c d) -25)
             ;; d by 3, the upper bound of x by 1
             (6 -2 6 (d (:upper x) (:lower y)) -14)
             ;; half way between integers
             (5/2 1 1/2 () -19/2)))
  (let ((problem (whole-problem))
        (point (list (cons 'x x) (cons 'y y))))
    (ok (eql (point-violation problem point) violation))
    (ok (equal (broken-rows problem point) broken))
    (ok (eql (point-cost problem point) cost))))
