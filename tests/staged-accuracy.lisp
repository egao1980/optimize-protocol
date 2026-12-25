(in-package #:optimize-protocol/tests)

;;; 0.5.0, optimize-protocol#15: a solution the protocol builds by stages
;;; (strengths, :lex) states an accuracy: the coarsest SOLUTION-ACCURACY of
;;; the stage answers it was built from; none when an inexact stage answer
;;; stated none; 0 when every answer was exact. For every status a staged
;;; solve returns. ANSWER-FACTS then reads the answer with what was stated.

(defclass stating-backend ()
  ((accuracies :initarg :accuracies :initform '(1/1000)
               :reader stating-backend-accuracies
               :documentation "What each call states, the first call first, the
last entry for every call after it: an accuracy; NIL, an inexact answer that
states none; :EXACT, an exact answer.")
   (ending :initarg :ending :initform nil :reader stating-backend-ending
           :documentation "NIL, or (CALL . STATUS): that call, the first is 1,
answers STATUS, :FEASIBLE with the reference's values or :BUDGET.")
   (calls :initform 0 :accessor stating-backend-calls))
  (:documentation "Declares (:linear), so a problem with a soft row or a :lex
objective goes through the protocol's stages. Answers with the status and the
values of the reference backend, stating what it was told to state."))

(defmethod backend-capabilities ((backend stating-backend))
  '(:linear))

(defmethod backend-solve ((backend stating-backend) problem &key budget)
  (declare (ignore budget))
  (let* ((call (incf (stating-backend-calls backend)))
         (accuracies (stating-backend-accuracies backend))
         (stated (nth (min (1- call) (1- (length accuracies))) accuracies))
         (keys (if (eq stated :exact) '() (list :exact-p nil :accuracy stated)))
         (ending (stating-backend-ending backend))
         (reference (solve problem :backend (make-instance 'reference-backend)))
         (status (if (and ending (= call (car ending)))
                     (cdr ending)
                     (solution-status reference))))
    (if (member status '(:optimal :feasible))
        (apply #'make-solution problem status :values (solution-values reference) keys)
        (apply #'make-solution problem status keys))))

(defun staged (problem &rest initargs)
  "Two values: the answer to PROBLEM of a STATING-BACKEND made with INITARGS,
and the number of calls it took."
  (let* ((backend (apply #'make-instance 'stating-backend initargs))
         (solution (solve problem :backend backend)))
    (values solution (stating-backend-calls backend))))

(defun wish-problem ()
  "The problem of optimize-protocol#15: x >= 0 and the weak row w: x = 3.
Two stages: the required rows, then the level :weak."
  (make-problem :variables '((x :lower 0))
                :constraints '((:constraint w (= x 3) :strength :weak))))

(defun order-problem ()
  "x and y in [0, 4], cap: x + y <= 6; first maximise x, then y: (4 2).
Three stages: the required rows, then one per objective."
  (make-problem :variables '((x :lower 0 :upper 4) (y :lower 0 :upper 4))
                :constraints '((:constraint cap (<= (+ x y) 6)))
                :objective '(:lex (:maximize x) (:maximize y))))

(deftest a-plain-answer-keeps-the-accuracy-its-backend-stated
  ;; no stages: the backend's own solution, as in 0.4.0
  (multiple-value-bind (solution calls)
      (staged (make-problem :variables '((x :lower 0 :upper 3))
                            :objective '(:maximize x)))
    (ok (= calls 1))
    (ok (eq (solution-status solution) :optimal))
    (ok (null (solution-exact-p solution)))
    (ok (eql (solution-accuracy solution) 1/1000))))

(deftest a-solution-of-strengths-states-the-accuracy-of-its-stages
  ;; the reproduction of #15
  (multiple-value-bind (solution calls) (staged (wish-problem))
    (ok (= calls 2))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 3))))
    (ok (null (solution-exact-p solution)))
    (ok (eql (solution-accuracy solution) 1/1000))))

(deftest a-solution-of-lex-states-the-accuracy-of-its-stages
  (multiple-value-bind (solution calls) (staged (order-problem))
    (ok (= calls 3))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 4) (y . 2))))
    (ok (null (solution-exact-p solution)))
    (ok (eql (solution-accuracy solution) 1/1000))))

(deftest-parametrize the-accuracy-of-a-staged-solution-is-the-coarsest-stated
    ((accuracies expected exact-p)
     :rows '(;; whichever stage stated it
             ((1/1000 1/10 1/100) 1/10 nil)
             ((1/10 1/1000 1/100) 1/10 nil)
             ((1/1000 1/100 1/10) 1/10 nil)
             ((1/100 1/100 1/100) 1/100 nil)
             ;; a float is read as a rational, as MAKE-SOLUTION reads it
             ((1/1000 0.5d0 1/100) 1/2 nil)
             ;; an exact stage answer has accuracy 0: the others decide
             ((:exact 1/1000 :exact) 1/1000 nil)
             ((1/100 :exact 1/1000) 1/100 nil)
             ;; an inexact stage answer that states none: the protocol invents none
             ((1/1000 nil 1/100) nil nil)
             ((nil 1/1000 1/100) nil nil)
             ((1/1000 1/100 nil) nil nil)
             ((:exact nil :exact) nil nil)
             ((nil nil nil) nil nil)
             ;; every answer exact: exact, 0, as before
             ((:exact :exact :exact) 0 t)))
  (multiple-value-bind (solution calls) (staged (order-problem) :accuracies accuracies)
    (ok (= calls 3))
    (ok (eq (solution-status solution) :optimal))
    (ok (equal (solution-values solution) '((x . 4) (y . 2))))
    (ok (eql (solution-accuracy solution) expected))
    (ok (eq (and (solution-exact-p solution) t) exact-p))))

(deftest an-infeasible-staged-answer-states-the-accuracy-of-its-stage
  ;; the required rows have no point: the first stage ends the solve
  (let ((problem (make-problem :variables '((x :lower 0))
                               :constraints '((:constraint low (<= x -1))
                                              (:constraint w (= x 3) :strength :weak)))))
    (multiple-value-bind (solution calls) (staged problem :accuracies '(1/100 1/10))
      (ok (= calls 1))
      (ok (eq (solution-status solution) :infeasible))
      (ok (null (solution-exact-p solution)))
      (ok (eql (solution-accuracy solution) 1/100)))
    (multiple-value-bind (solution calls) (staged problem :accuracies '(nil))
      (ok (= calls 1))
      (ok (eq (solution-status solution) :infeasible))
      (ok (null (solution-accuracy solution))))
    (multiple-value-bind (solution calls) (staged problem :accuracies '(:exact))
      (ok (= calls 1))
      (ok (eq (solution-status solution) :infeasible))
      (ok (eql (solution-accuracy solution) 0)))))

(deftest an-unbounded-staged-answer-states-the-coarsest-accuracy
  ;; the second objective is unbounded: three stages answered
  (let ((problem (make-problem :variables '((x :lower 0 :upper 4) (y :lower 0))
                               :objective '(:lex (:maximize x) (:maximize y)))))
    (multiple-value-bind (solution calls) (staged problem :accuracies '(1/1000 1/10 1/100))
      (ok (= calls 3))
      (ok (eq (solution-status solution) :unbounded))
      (ok (null (solution-exact-p solution)))
      (ok (eql (solution-accuracy solution) 1/10)))
    (multiple-value-bind (solution calls) (staged problem :accuracies '(1/1000 1/100 1/10))
      (ok (= calls 3))
      (ok (eq (solution-status solution) :unbounded))
      (ok (eql (solution-accuracy solution) 1/10)))
    (multiple-value-bind (solution calls) (staged problem :accuracies '(1/1000 nil 1/10))
      (ok (= calls 3))
      (ok (eq (solution-status solution) :unbounded))
      (ok (null (solution-accuracy solution))))))

(deftest-parametrize a-stage-that-ends-the-solve-states-with-the-stages-before-it
    ((status accuracies expected)
     :rows '(;; the second of three stages ends the solve: the third states nothing
             (:feasible (1/1000 1/100 1/10) 1/100)
             (:feasible (1/10 1/100 1/1000) 1/10)
             (:feasible (1/1000 nil 1/10) nil)
             (:feasible (nil 1/100 1/10) nil)
             (:feasible (:exact 1/100 1/10) 1/100)
             (:budget (1/1000 1/100 1/10) 1/100)
             (:budget (1/10 1/100 1/1000) 1/10)
             (:budget (1/1000 nil 1/10) nil)
             (:budget (:exact 1/100 1/10) 1/100)))
  (multiple-value-bind (solution calls)
      (staged (order-problem) :accuracies accuracies :ending (cons 2 status))
    (ok (= calls 2))
    (ok (eq (solution-status solution) status))
    (ok (null (solution-exact-p solution)))
    (ok (eql (solution-accuracy solution) expected))))

(deftest the-facts-of-a-staged-answer-are-read-with-the-accuracy-it-carries
  ;; #15: the facts said (:accuracy 1/1000000), finer than anything stated
  (let ((facts (answer-facts (staged (wish-problem)))))
    (ok (member '(:accuracy 1/1000) facts :test #'equal))
    (ok (not (member '(:accuracy 1/1000000) facts :test #'equal)))
    ;; x = 3 at 1/1000: 3 -+ 3/1000
    (ok (member '(:measured :value x 2997/1000 3003/1000) facts :test #'equal))
    (ok (member '(:measured :row w 2997/1000 3003/1000) facts :test #'equal))
    (ok (not (member '(:exact) facts :test #'equal))))
  (let ((facts (answer-facts (staged (order-problem) :accuracies '(1/1000 1/10 1/100)))))
    (ok (member '(:accuracy 1/10) facts :test #'equal))
    ;; x = 4 at 1/10: 4 -+ 2/5
    (ok (member '(:measured :value x 18/5 22/5) facts :test #'equal)))
  ;; the caller's accuracy still wins
  (ok (member '(:accuracy 1/100)
              (answer-facts (staged (wish-problem)) :accuracy 1/100)
              :test #'equal))
  ;; a stage stated none: ANSWER-FACTS falls back as in 0.4.0
  (let ((facts (answer-facts (staged (wish-problem) :accuracies '(1/1000 nil)))))
    (ok (member (list :accuracy +default-accuracy+) facts :test #'equal))
    (ok (not (member '(:exact) facts :test #'equal))))
  ;; exact stages: an exact answer
  (let ((facts (answer-facts (staged (wish-problem) :accuracies '(:exact)))))
    (ok (member '(:accuracy 0) facts :test #'equal))
    (ok (member '(:exact) facts :test #'equal))
    (ok (member '(:measured :value x 3 3) facts :test #'equal))))

(deftest a-staged-answer-is-judged-with-the-accuracy-it-carries
  ;; an accuracy limit sees what the stages stated, not the default
  (let ((solution (staged (wish-problem) :accuracies '(1/1000 1/10))))
    (ok (eql (solution-accuracy solution) 1/10))
    (ok (eq t (judgement-accepted-p (judge solution))))
    (ok (null (judgement-accepted-p (judge solution :facts '((:accuracy-limit 1/100))))))
    (ok (eq t (judgement-accepted-p (judge solution :facts '((:accuracy-limit 1/10))))))
    (ok (eql 0 (search "accepted: status :optimal, accuracy 1/10"
                       (judgement-explanation (judge solution)))))))
