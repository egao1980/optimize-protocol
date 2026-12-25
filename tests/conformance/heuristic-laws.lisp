(in-package #:optimize-protocol/conformance/heuristic)

;;; The heuristic suite, laws added after the independent review of 0.7.0.
;;; Three backends that were plainly wrong passed the suite as it was
;;; sealed; each law here refuses one of them (the stand-ins are in
;;; tests/review-climbers.lisp), and the honest climber keeps all three.
;;;
;;; - Stopping at an incumbent and going on changes nothing. The sealed
;;;   suite splits a run by budgets only; here the run is stopped at every
;;;   incumbent, by UNTIL and by STOP-RUN, which is when a backend whose
;;;   state is not complete before it reports goes wrong.
;;; - A run leaves nothing in its backend. On a problem no run has been
;;;   given yet, a seed gives the same run before and after the runs of
;;;   another seed.
;;; - A hint is a start whatever it is: after one step a run is not worse
;;;   than its partial hint allows, and not farther from a point than its
;;;   infeasible hint.
;;;
;;; Rules of this file: tests are added to the suite here, the sealed ones
;;; are not touched; a law is one that every correct backend keeps,
;;; whatever its step looks at.

(defun interrupted-trail (problem seed budget stop)
  "TRAIL of a run of PROBLEM with SEED that is stopped at each of its
incumbents and advanced again, until it has taken BUDGET steps or has
finished. STOP is :UNTIL (the test of the run holds once for each new
answer) or :STOP-RUN (the observer invokes the restart)."
  (let* ((seen '())
         (acknowledged nil)
         (run (new-run problem
                       :seed seed
                       :on-improve (lambda (solution)
                                     (push (solution-objective solution) seen)
                                     (when (eq stop :stop-run)
                                       (stop-run)))
                       :until (and (eq stop :until)
                                   (lambda (solution)
                                     (not (eq solution acknowledged)))))))
    ;; each advance takes a step or ends the run, unless the backend is
    ;; wrong in another way: the loop is bounded for that one
    (loop repeat (1+ budget)
          for left = (- budget (run-steps run))
          while (plusp left)
          do (multiple-value-bind (solution reason) (advance run :budget left)
               (setf acknowledged solution)
               (when (eq reason :finished)
                 (return))))
    (let ((solution (run-solution run)))
      (list (reverse seen) (solution-status solution) (solution-values solution)
            (run-steps run) (run-improvements run)))))

(deftest stopping-at-each-incumbent-and-going-on-changes-nothing
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        (loop for (problem) in (cons (list (conflict-problem)) (fixed-problems))
              for whole = (trail problem :seed seed :budget 80)
              do (ok (equal (interrupted-trail problem seed 80 :until) whole))
                 (ok (equal (interrupted-trail problem seed 80 :stop-run) whole))))))

;;; Nothing is kept in the backend

(defvar *unseen-problems* 0
  "How many problems UNSEEN-PROBLEM has made.")

(defun unseen-problem ()
  "A knapsack that no run was given before: maximise 6a + 5b + 4c + 3d +
2e + f + k over Booleans on cap: 3a + 4b + 2c + 3d + e + 2f <= 8, where the
constant k is new at each call, so that the form of the problem is. All
zeros is a point, worth k; a c d weigh 8 and are worth 13 + k, and nothing
of weight 8 or less is worth more."
  (let ((k (incf *unseen-problems*)))
    (make-problem :variables '((a :kind :boolean) (b :kind :boolean) (c :kind :boolean)
                               (d :kind :boolean) (e :kind :boolean) (f :kind :boolean))
                  :constraints '((:constraint cap (<= (+ (* 3 a) (* 4 b) (* 2 c) (* 3 d)
                                                         e (* 2 f))
                                                      8)))
                  :objective `(:maximize (+ (* 6 a) (* 5 b) (* 4 c) (* 3 d) (* 2 e) f ,k)))))

(deftest a-run-leaves-nothing-in-its-backend
  ;; the same backend object, the same problem: the run of a seed is the
  ;; same before and after the runs of another seed
  (let* ((problem (unseen-problem))
         (first (trail problem :seed 1 :budget 60))
         (other (trail problem :seed 2 :budget 60))
         (again (trail problem :seed 1 :budget 60))
         (other-again (trail problem :seed 2 :budget 60)))
    (ok (equal again first))
    (ok (equal other-again other))))

;;; Hints that are not points

(defun heavy-problem ()
  "Maximise 100y + x + z over integers in [0, 9] on cap: x + y + z <= 27,
which every point of the box keeps. A point with y = 9 is worth 900 or
more; any other is worth 818 or less."
  (make-problem :variables '((x :kind :integer :lower 0 :upper 9)
                             (y :kind :integer :lower 0 :upper 9)
                             (z :kind :integer :lower 0 :upper 9))
                :constraints '((:constraint cap (<= (+ x y z) 27)))
                :objective '(:maximize (+ (* 100 y) x z))))

(deftest a-partial-hint-is-where-a-run-starts
  ;; the hint names one variable of three; whatever the others start at,
  ;; the start is a point, and the first step looks at it
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        (let ((solution (answer (heavy-problem) :seed seed :budget 1 :hint '((y . 9)))))
          (ok (solution-values solution))
          (ok (and (solution-objective solution)
                   (>= (solution-objective solution) 900)))))))

(deftest an-infeasible-hint-is-where-a-run-starts
  ;; a alone covers ab and ac and leaves bc open: one row broken, where all
  ;; zeros breaks three. After one step a run has a point, or is no farther
  ;; from one than its hint
  (if (not (capable-p :anytime))
      (skip "the backend does not declare :ANYTIME")
      (dolist (seed (seeds))
        (let ((run (new-run (cover-problem) :seed seed :hint '((a . 1) (b . 0) (c . 0)))))
          (advance run :budget 1)
          (multiple-value-bind (nearest rows) (run-nearest run)
            (cond ((solution-values (run-solution run))
                   (ok (null nearest)))
                  (nearest
                   (ok (<= (length rows) 1)))
                  (t
                   ;; a backend need not say where it is
                   (ok (eq (solution-status (run-solution run)) :budget)))))))))
