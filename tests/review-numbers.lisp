(in-package #:optimize-protocol/tests)

;;; 0.7.0, after the independent review: numbers that are not finite, and
;;; the arguments of a source of moves. An infinity or a NaN is no value of
;;; a black box (OPTIMIZE-BLACK-BOX-ERROR), no number of a hint or of a move
;;; (OPTIMIZE-SYNTAX-ERROR), no timeout and no reading of the clock
;;; (TYPE-ERROR): never a raw arithmetic error. A built-in source checks its
;;; arguments before it draws.

(defun non-finite-numbers ()
  "Infinities and a NaN, where the implementation can make them; else NIL,
and the tests that need them are skipped."
  #+sbcl
  (flet ((difference (a b)
           ;; at run time: the compiler would fold it, and warn
           (declare (notinline -))
           (sb-int:with-float-traps-masked (:invalid)
             (- a b))))
    (list sb-ext:double-float-positive-infinity
          sb-ext:single-float-negative-infinity
          (difference sb-ext:double-float-positive-infinity
                      sb-ext:double-float-positive-infinity)))
  #-sbcl
  '())

(defun non-finite-or-skip ()
  "NON-FINITE-NUMBERS; without any, the test that asks is one skipped test."
  (or (non-finite-numbers)
      (progn (skip "this implementation gives the tests no infinity")
        '())))

;;; A black box

(deftest a-black-box-value-that-is-not-finite
  (dolist (value (non-finite-or-skip))
    (let* ((problem (black-bowl-problem :function (constantly value)))
           (form (second (problem-objective problem)))
           (condition (signalled (lambda () (problem-objective-value problem (at 2 1))))))
      (ok (typep condition 'optimize-black-box-error))
      (when (typep condition 'optimize-black-box-error)
        (ok (equal (optimize-black-box-error-form condition) form))
        (ok (eq (optimize-black-box-error-value condition) value)))
      ;; the same from MAKE-SOLUTION, which evaluates
      (ok (typep (signalled (lambda () (make-solution problem :feasible :values (at 2 1))))
                 'optimize-black-box-error)))))

;;; A hint, a timeout, the clock, a move

(deftest a-hint-number-that-is-not-finite
  (dolist (number (non-finite-or-skip))
    (let* ((backend (climber))
           (pair (cons 'x number))
           (condition (signalled (lambda ()
                                   (make-run (whole-problem) :backend backend
                                                             :hint (list pair '(y . 1)))))))
      (ok (typep condition 'optimize-syntax-error))
      (when (typep condition 'optimize-syntax-error)
        (ok (eq (optimize-syntax-error-form condition) pair)))
      ;; before the backend is asked for a run
      (ok (null (climber-made backend)))
      ;; the same from SOLVE
      (ok (typep (signalled (lambda ()
                              (solve (whole-problem) :backend backend :budget 5
                                                     :hint (list pair))))
                 'optimize-syntax-error)))))

(deftest a-timeout-that-is-not-finite
  (dolist (timeout (non-finite-or-skip))
    (let ((run (make-run (whole-problem) :backend (climber))))
      (ok (typep (signalled (lambda () (advance run :timeout timeout))) 'type-error))
      (ok (eql (run-steps run) 0))
      (ok (typep (signalled (lambda ()
                              (solve (whole-problem) :backend (climber) :timeout timeout)))
                 'type-error)))))

(deftest a-reading-of-the-clock-that-is-not-finite
  (dolist (reading (non-finite-or-skip))
    (let* ((run (make-run (whole-problem) :backend (climber)))
           (*run-clock* (constantly reading))
           (condition (signalled (lambda () (advance run :timeout 3)))))
      (ok (typep condition 'type-error))
      (when (typep condition 'type-error)
        (ok (eq (type-error-datum condition) reading)))
      (ok (eql (run-steps run) 0)))))

(deftest a-move-number-that-is-not-finite
  (dolist (number (non-finite-or-skip))
    (dolist (move (list (list :step 'n number)
                        (list :set 'x number)))
      (let ((condition (signalled (lambda ()
                                    (apply-move (moves-problem) (moves-point) move)))))
        (ok (typep condition 'optimize-syntax-error))
        (when (typep condition 'optimize-syntax-error)
          (ok (eq (optimize-syntax-error-form condition) move)))))
    ;; the inner move of a composition
    (let* ((inner (list :step 'n number))
           (condition (signalled (lambda ()
                                   (apply-move (moves-problem) (moves-point)
                                               (list :moves '(:set a 1) inner))))))
      (ok (typep condition 'optimize-syntax-error))
      (when (typep condition 'optimize-syntax-error)
        (ok (eq (optimize-syntax-error-form condition) inner))))))

;;; A source checks before it draws

(deftest-parametrize a-built-in-source-refuses-a-point-before-it-draws
    ((source) :rows '((:flip) (:step) (:swap) (:nudge)))
  ;; a point that names one variable of seven
  (let* ((random (make-random-source 1))
         (copy (copy-random-source random))
         (condition (signalled (lambda ()
                                 (propose-move source (moves-problem) '((b . 1)) random)))))
    (ok (typep condition 'optimize-error))
    ;; the source did not move
    (ok (eql (random-integer random 1000) (random-integer copy 1000)))))

(deftest a-source-is-named-before-its-other-arguments-are-read
  ;; the symbol is the first thing wrong
  (dolist (arguments (list (list (moves-problem) (moves-point) nil)
                           (list nil (moves-point) (make-random-source 0))
                           (list (moves-problem) '((b . 1)) (make-random-source 0))))
    (let ((condition (signalled (lambda () (apply #'propose-move :bogus arguments)))))
      (ok (typep condition 'optimize-syntax-error))
      (when (typep condition 'optimize-syntax-error)
        (ok (eq (optimize-syntax-error-form condition) :bogus)))))
  ;; then the problem and the random source, as types
  (ok (typep (signalled (lambda () (propose-move :flip nil (moves-point) (make-random-source 0))))
             'type-error))
  (ok (typep (signalled (lambda () (propose-move :flip (moves-problem) (moves-point) nil)))
             'type-error)))
