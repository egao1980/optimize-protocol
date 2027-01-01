(in-package #:optimize-protocol/tests)

;;; 0.7.0, after the independent review: sessions and cores beside the new
;;; objective and the new backends. An edit variable is a soft row to come,
;;; so a session of a black-box problem refuses it at once. A heuristic or
;;; :ANYTIME backend proves nothing, so it has no core unless it declares
;;; :CORE. A re-solving session on an :ANYTIME backend solves through a
;;; run, and is refused at the change what that run would be refused.

(defclass tabulating-backend ()
  ()
  (:documentation "A one-shot backend that declares :BLACK-BOX: it answers
with the best point of the box [0, 3] x [0, 3], by enumeration."))

(defmethod backend-capabilities ((backend tabulating-backend))
  (list :linear :integer :black-box))

(defmethod backend-solve ((backend tabulating-backend) problem &key budget)
  (declare (ignore budget))
  (let ((best nil)
        (least nil))
    (dotimes (x 4)
      (dotimes (y 4)
        (let ((point (at x y)))
          (when (problem-satisfied-p problem point)
            (let ((value (problem-objective-value problem point)))
              (when (or (null least) (< value least))
                (setf best point
                      least value)))))))
    (if best
        (make-solution problem :optimal :values best)
        (make-solution problem :infeasible))))

(defun sum-of (x y)
  (+ x y))

(defun black-box-session ()
  "Minimise SUM-OF over integers in [0, 3] on c: x + y >= 2: 2, first at
(0 2)."
  (make-session (make-problem :variables '((x :lower 0 :upper 3 :kind :integer)
                                           (y :lower 0 :upper 3 :kind :integer))
                              :constraints '((:constraint c (>= (+ x y) 2)))
                              :objective '(:minimize (:function sum-of (x y))))
                :backend (make-instance 'tabulating-backend)))

;;; Edit variables and a black box

(deftest a-black-box-session-refuses-an-edit-variable
  (let ((session (black-box-session)))
    (ok (eq (nth-value 1 (update session)) :optimal))
    (ok (typep (signalled (lambda () (add-edit-variable session 'x)))
               'optimize-syntax-error))
    (ok (typep (signalled (lambda () (add-edit-variable session 'y :weak)))
               'optimize-syntax-error))
    ;; the session is as it was: no edit variable, a problem, an answer
    (ok (null (session-edit-variables session)))
    (let ((condition (signalled (lambda () (suggest-value session 'x 3)))))
      (ok (typep condition 'optimize-session-error))
      (when (typep condition 'optimize-session-error)
        (ok (eq (optimize-session-error-reason condition) :not-an-edit-variable))))
    (ok (null (signalled (lambda () (session-problem session)))))
    (ok (eq (nth-value 1 (update session)) :optimal))
    (ok (equal (session-values session) (at 0 2)))
    ;; as a soft constraint is refused
    (ok (typep (signalled (lambda ()
                            (add-constraint session '(:constraint wish (= x 3)
                                                      :strength :weak))))
               'optimize-syntax-error))
    ;; a required one is taken
    (ok (eq (add-constraint session '(:constraint more (>= x 1))) 'more))
    (ok (eq (nth-value 1 (update session)) :optimal))
    (ok (equal (session-values session) (at 1 1)))))

;;; Cores

(deftest-parametrize a-backend-that-proves-nothing-has-no-core
    ((capabilities)
     :rows '(((:linear :integer :anytime :heuristic))
             ((:linear :integer :anytime))
             ((:linear :integer :heuristic))))
  ;; x >= 5 and x <= 3 over a real x in [0, 9]
  (let* ((problem (make-problem :variables '((x :lower 0 :upper 9))
                                :constraints '((:constraint lo (>= x 5))
                                               (:constraint hi (<= x 3)))))
         (backend (make-instance 'puppet :capabilities capabilities))
         (condition (signalled (lambda () (infeasible-core problem :backend backend)))))
    (ok (typep condition 'optimize-unsupported))
    (when (typep condition 'optimize-unsupported)
      (ok (eq (optimize-unsupported-backend condition) backend))
      (ok (equal (optimize-unsupported-missing condition) '(:core))))
    ;; USE-BACKEND gives one that can
    (ok (equal (multiple-value-list
                (handler-bind ((optimize-unsupported
                                 (lambda (condition) (use-backend (reference) condition))))
                  (infeasible-core problem :backend backend)))
               '((lo hi) t)))))

(deftest the-climber-has-no-core
  (ok (typep (signalled (lambda () (infeasible-core (no-point-problem) :backend (climber))))
             'optimize-unsupported))
  ;; nor has a session on it
  (let ((session (make-session (no-point-problem) :backend (climber))))
    (ok (typep (signalled (lambda () (session-infeasible-core session)))
               'optimize-unsupported))))

(defclass budget-noting-backend (reference-backend)
  ((budgets :initform '() :accessor noted-budgets))
  (:documentation "The reference backend, noting the budget of each solve."))

(defmethod backend-solve :before ((backend budget-noting-backend) problem &key budget)
  (declare (ignore problem))
  (push budget (noted-budgets backend)))

(deftest the-core-of-a-session-takes-a-budget
  (let* ((backend (make-instance 'budget-noting-backend))
         (session (make-session (make-problem :variables '(x)
                                              :constraints '((:constraint low (>= x 2))
                                                             (:constraint other (<= x 9))
                                                             (:constraint high (<= x 1))))
                                :backend backend)))
    (ok (equal '(low high) (session-infeasible-core session :budget 1000)))
    (ok (noted-budgets backend))
    (ok (every #'eql (noted-budgets backend)
               (make-list (length (noted-budgets backend)) :initial-element 1000)))
    (setf (noted-budgets backend) '())
    (ok (equal '(low high) (session-infeasible-core session)))
    (ok (every #'null (noted-budgets backend)))))

(deftest the-core-of-a-fact-session-takes-a-budget
  (let* ((backend (make-instance 'budget-noting-backend))
         (program (logic-protocol:make-program
                   :facts '((:variable "x" "a")
                            (:row "low" "a" :>= 2) (:term "low" "a" "x" "a" 1)
                            (:row "high" "a" :<= 1) (:term "high" "a" "x" "a" 1))))
         (session (optimize-protocol/logic:make-fact-session program :backend backend))
         (core (optimize-protocol/logic:explain-core session :budget 1000)))
    (ok (equal '((:row "high" "a" :<= 1) (:row "low" "a" :>= 2))
               (sort (copy-list (optimize-protocol/logic:core-explanation-core core))
                     #'string< :key #'second)))
    (ok (notany #'null (noted-budgets backend)))))

;;; Sessions on an :ANYTIME backend

(deftest a-session-on-an-anytime-backend-solves-through-a-run
  (let* ((backend (climber))
         (session (make-session (whole-problem) :backend backend)))
    ;; no budget: nothing would end the run, as from SOLVE
    (ok (typep (signalled (lambda () (update session))) 'optimize-unlimited-run))
    (ok (null (session-status session)))
    ;; the budget of the update is the budget of the advance; the seed is 0
    (multiple-value-bind (delta status) (update session :budget 300)
      (ok (eq status :feasible))
      (ok (equal delta '((x nil 3) (y nil 1)))))
    (ok (eql (second (first (climber-made backend))) 0))
    ;; STORE-VALUE answers the condition with a budget
    (ok (eq (nth-value 1 (handler-bind ((optimize-unlimited-run
                                          (lambda (condition) (store-value 300 condition))))
                           (update session)))
            :feasible))
    ;; a change, and the next update is a new run
    (add-constraint session '(:constraint less (<= x 2)))
    (ok (eq (nth-value 1 (update session :budget 300)) :feasible))
    (ok (equal (session-values session) (at 2 2)))
    ;; a run that finds no point answers :BUDGET, and the values stay
    (add-constraint session '(:constraint never (>= x 4)))
    (ok (eq (nth-value 1 (update session :budget 50)) :budget))
    (ok (equal (session-values session) (at 2 2)))))

(deftest a-session-on-an-anytime-backend-wants-what-its-run-wants
  ;; the stages are not used inside a run, so a soft row needs :STRENGTHS
  ;; of the backend itself: refused when the session is made
  (let ((condition (signalled
                    (lambda ()
                      (make-session (whole-problem
                                     :constraints '((:constraint wish (= x 1)
                                                     :strength :weak)))
                                    :backend (climber))))))
    (ok (typep condition 'optimize-unsupported))
    (when (typep condition 'optimize-unsupported)
      (ok (equal (optimize-unsupported-missing condition) '(:strengths)))))
  ;; and when it is changed: the session is then as it was
  (let ((session (make-session (whole-problem) :backend (climber))))
    (let ((condition (signalled
                      (lambda ()
                        (add-constraint session '(:constraint wish (= x 1)
                                                  :strength :weak))))))
      (ok (typep condition 'optimize-unsupported))
      (when (typep condition 'optimize-unsupported)
        (ok (equal (optimize-unsupported-missing condition) '(:strengths)))))
    (let ((condition (signalled (lambda () (add-edit-variable session 'x)))))
      (ok (typep condition 'optimize-unsupported))
      (when (typep condition 'optimize-unsupported)
        (ok (equal (optimize-unsupported-missing condition) '(:strengths)))))
    (ok (null (session-edit-variables session)))
    (ok (equal (problem-constraints (session-problem session))
               (problem-constraints (whole-problem))))
    (ok (eq (nth-value 1 (update session :budget 300)) :feasible))))
