(in-package #:optimize-protocol/logic)

(defparameter +vocabulary+ '(:variable :row :term)
  "The relations whose facts, in a program's model, are the problem.")

(defun vocabulary-fact-p (fact)
  "True when FACT is a fact of one of the relations of +VOCABULARY+."
  (and (consp fact) (member (first fact) +vocabulary+) t))

(defun problem-facts (program)
  "The vocabulary facts in PROGRAM's model, sorted by LOGIC-PROTOCOL:FACT<."
  (logic-protocol:sort-facts
   (loop for relation in +vocabulary+
         append (copy-list (logic-protocol:program-facts program :relation relation)))))

;;; The parts of a fact. A name is a pair of constants, compared with EQUAL.

(defun fact-pair (fact)
  "The pair that names the variable or the row of FACT: (N K) or (F K)."
  (list (second fact) (third fact)))

(defun term-variable (fact)
  "The pair (N J) of the variable of a :TERM fact."
  (list (fourth fact) (fifth fact)))

(defun variable-fact-kind (fact)
  "The kind of a well-formed :VARIABLE fact; :REAL when none is written."
  (if (cdddr fact) (fourth fact) :real))

(defun row-fact-level (fact)
  "The level of a well-formed :ROW fact, or NIL: a required row."
  (let ((level (sixth fact)))
    (if (and (nthcdr 5 fact) (not (eq level :required))) level nil)))

;;; The checks. Pure: facts and the levels in force to the first reason that
;;; has offending facts, with all of them.

(defun well-formed-p (fact)
  "True when the vocabulary fact FACT has one of the six shapes."
  (let ((arguments (and (listp (rest fact)) (null (cdr (last fact))) (length (rest fact)))))
    (and arguments
         (case (first fact)
           (:variable
            (or (= arguments 2)
                (and (= arguments 3)
                     (member (fourth fact) '(:real :integer :boolean)) t)))
           (:row
            (and (<= 4 arguments 6)
                 (member (fourth fact) '(:<= :>= :=))
                 (rationalp (fifth fact))
                 (or (< arguments 5) (symbolp (sixth fact)))
                 (or (< arguments 6)
                     (and (rationalp (seventh fact)) (plusp (seventh fact))))))
           (:term
            (and (= arguments 5) (rationalp (sixth fact))))))))

(defun facts-by-pair (facts relation)
  "An EQUAL table from pair to the facts of RELATION in FACTS that name it."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (fact facts table)
      (when (eq (first fact) relation)
        (push fact (gethash (fact-pair fact) table))))))

(defun first-offence (facts levels)
  "The first reason of the six that has offending facts in FACTS under the
LEVELS in force, and those facts in the order of FACTS; NIL when there is none."
  (flet ((offenders (reason test)
           (let ((found (remove-if-not test facts)))
             (when found
               (return-from first-offence (values reason found))))))
    (offenders :malformed-fact (lambda (fact) (not (well-formed-p fact))))
    (let ((variables (facts-by-pair facts :variable))
          (rows (facts-by-pair facts :row)))
      (offenders :conflicting-variable
                 (lambda (fact)
                   (and (eq (first fact) :variable)
                        (rest (gethash (fact-pair fact) variables)))))
      (offenders :conflicting-row
                 (lambda (fact)
                   (and (eq (first fact) :row)
                        (rest (gethash (fact-pair fact) rows)))))
      (offenders :unknown-level
                 (lambda (fact)
                   (and (eq (first fact) :row)
                        (row-fact-level fact)
                        (not (member (row-fact-level fact) levels)))))
      (offenders :unknown-row
                 (lambda (fact)
                   (and (eq (first fact) :term)
                        (null (gethash (fact-pair fact) rows)))))
      (offenders :unknown-variable
                 (lambda (fact)
                   (and (eq (first fact) :term)
                        (null (gethash (term-variable fact) variables)))))
      nil)))

(defun fact-set (facts)
  "FACTS as an EQUAL table to T."
  (let ((set (make-hash-table :test #'equal)))
    (dolist (fact facts set)
      (setf (gethash fact set) t))))

(defun settled-offenders (reason offenders left-out reflected)
  "Those of OFFENDERS a restart answered before: in LEFT-OUT for the same REASON.
In a conflict the answer was about all facts of the pair, so a fact of the pair
that is neither in LEFT-OUT nor in REFLECTED reopens it."
  (flet ((left-out-p (fact)
           (eq reason (gethash fact left-out))))
    (let ((reopened
            (when (member reason '(:conflicting-variable :conflicting-row))
              (loop for fact in offenders
                    unless (or (left-out-p fact) (gethash fact reflected))
                      collect (fact-pair fact)))))
      (remove-if-not (lambda (fact)
                       (and (left-out-p fact)
                            (not (and reopened
                                      (member (fact-pair fact) reopened :test #'equal)))))
                     offenders))))

(defun checked-facts (program facts levels &key reflected left-out)
  "The facts of FACTS that pass the checks, and an EQUAL table of the others, each
to its reason.

The first reason that has offenders is a LOGIC-OPTIMIZE-ERROR with all of them.
Its restart CONTINUE drops them; KEEP-REFLECTED, offered in a conflict with a
fact of the list REFLECTED, drops the others. Then the rest is checked again
from the first reason. LEFT-OUT is the table an earlier check returned: what it
answered (SETTLED-OFFENDERS) is dropped again without a condition."
  (let ((dropped (make-hash-table :test #'equal))
        (left-out (or left-out (make-hash-table :test #'equal)))
        (reflected-set nil))
    (flet ((drop (reason offenders)
             (dolist (fact offenders)
               (setf (gethash fact dropped) reason))
             (setf facts (remove-if (lambda (fact) (gethash fact dropped)) facts))))
      (loop
        (multiple-value-bind (reason offenders) (first-offence facts levels)
          (unless reason
            (return (values facts dropped)))
          (unless reflected-set
            (setf reflected-set (fact-set reflected)))
          (let ((settled (settled-offenders reason offenders left-out reflected-set)))
            (if settled
                (drop reason settled)
                (let ((known (when (member reason '(:conflicting-variable :conflicting-row))
                               (remove-if-not (lambda (fact) (gethash fact reflected-set))
                                              offenders))))
                  (drop reason
                        (ecase (refuse program reason offenders
                                       :continue t :keep-reflected (and known t))
                          (:continue offenders)
                          (:keep-reflected
                           (remove-if (lambda (fact) (gethash fact reflected-set))
                                      offenders))))))))))))
