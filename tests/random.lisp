(in-package #:optimize-protocol/tests)

;;; 0.7.0, seeded random numbers: SplitMix64 in integer arithmetic, the same
;;; numbers on every Lisp. The words below are those of the reference C
;;; implementation (seed 0 begins #xE220A8397B1DCDAF; seed 1234567 begins
;;; 6457827717110365317); (random-integer source (expt 2 64)) is one word as
;;; it is, floor(w * 2^64 / 2^64).

(defvar *two-64* 18446744073709551616
  "2^64: a limit that makes RANDOM-INTEGER return one word as it is.")

(defun words (source count)
  (loop repeat count collect (random-integer source *two-64*)))

(deftest-parametrize the-first-words-of-a-seed
    ((seed expected)
     :rows '((0 (16294208416658607535 7960286522194355700 487617019471545679
                 17909611376780542444))
             (1 (10451216379200822465 13757245211066428519 17911839290282890590
                 8196980753821780235))
             (42 (13679457532755275413 2949826092126892291 5139283748462763858))
             (1234567 (6457827717110365317 3203168211198807973 9817491932198370423
                       4593380528125082431 16408922859458223821))))
  (ok (equal (words (make-random-source seed) (length expected)) expected)))

(deftest the-seed-is-read-modulo-two-to-the-64
  (ok (equal (words (make-random-source *two-64*) 3)
             '(16294208416658607535 7960286522194355700 487617019471545679)))
  (ok (equal (words (make-random-source (+ *two-64* 42)) 1) '(13679457532755275413))))

(deftest-parametrize integers-below-a-limit
    ((seed n expected)
     ;; floor(w * n / 2^64) of the words of the seed, in order
     :rows '((0 10 (8 4 0 9 1 3))
             (7 6 (2 0 5 3 2 1))
             (7 2 (0 0 1 1 0 0))
             (0 1 (0 0 0))))
  (let ((source (make-random-source seed)))
    (ok (equal (loop repeat (length expected) collect (random-integer source n))
               expected))))

(deftest every-integer-draws-one-word
  ;; also when there is one possible answer
  (let ((source (make-random-source 0)))
    (ok (eql (random-integer source 1) 0))
    (ok (eql (random-integer source *two-64*) 7960286522194355700))
    (ok (eql (random-integer source 10) 0))
    (ok (eql (random-integer source *two-64*) 17909611376780542444))))

(deftest integers-beyond-one-word
  ;; 2^64 + 1 needs two words, the first the most significant:
  ;; floor((w1 * 2^64 + w2) * (2^64 + 1) / 2^128)
  (let ((source (make-random-source 0)))
    (ok (eql (random-integer source (1+ *two-64*)) 16294208416658607536))
    (ok (eql (random-integer source *two-64*) 487617019471545679)))
  ;; 10^40 has 133 bits: three words
  (let ((source (make-random-source 0)))
    (ok (eql (random-integer source (expt 10 40))
             8833108082136426853669870262529653980634))
    (ok (eql (random-integer source *two-64*) 17909611376780542444))))

(deftest-parametrize integers-stay-in-range
    ((seed n) :rows '((0 1) (1 2) (2 3) (3 7) (4 100) (5 65536) (6 1000000007)))
  (let ((source (make-random-source seed)))
    (ok (loop repeat 200
              always (let ((value (random-integer source n)))
                       (and (integerp value) (<= 0 value) (< value n)))))))

(deftest small-ranges-are-covered
  ;; 200 draws below 3 see 0, 1 and 2
  (let ((source (make-random-source 11))
        (seen '()))
    (dotimes (i 200) (pushnew (random-integer source 3) seen))
    (ok (equal (sort seen #'<) '(0 1 2)))))

(deftest fractions-are-exact-rationals
  (let ((source (make-random-source 0)))
    (ok (eql (random-fraction source) 16294208416658607535/18446744073709551616))
    (ok (eql (random-fraction source) 1990071630548588925/4611686018427387904))
    ;; one word each: the third word is next
    (ok (eql (random-integer source *two-64*) 487617019471545679)))
  (let ((source (make-random-source 99)))
    (ok (loop repeat 200
              always (let ((value (random-fraction source)))
                       (and (rationalp value) (<= 0 value) (< value 1)))))))

(deftest two-sources-of-one-seed-agree
  (let ((one (make-random-source 2026))
        (other (make-random-source 2026)))
    (ok (equal (words one 20) (words other 20))))
  (ok (not (equal (words (make-random-source 1) 4) (words (make-random-source 2) 4)))))

(deftest a-copy-goes-its-own-way
  (let* ((source (make-random-source 0))
         (first (random-integer source *two-64*))
         (copy (copy-random-source source)))
    (ok (eql first 16294208416658607535))
    (ok (typep copy 'random-source))
    (ok (not (eq copy source)))
    ;; the copy continues where the source was
    (ok (equal (words copy 2) '(7960286522194355700 487617019471545679)))
    ;; and drawing from it did not move the source
    (ok (equal (words source 3)
               '(7960286522194355700 487617019471545679 17909611376780542444)))
    (ok (eql (random-integer copy *two-64*) 17909611376780542444))))

(deftest a-source-is-a-random-source
  (ok (typep (make-random-source 0) 'random-source))
  (ok (not (typep 0 'random-source))))

(deftest-parametrize a-seed-is-a-non-negative-integer
    ((seed) :rows '((-1) (1/2) (1.0d0) (nil) (:seed)))
  (ok (signals (setf *heuristic-sink* (make-random-source seed)) 'type-error)))

(deftest-parametrize a-limit-is-a-positive-integer
    ((n) :rows '((0) (-3) (1/2) (2.0d0) (nil)))
  (ok (signals (setf *heuristic-sink* (random-integer (make-random-source 0) n))
          'type-error)))

(deftest the-generator-wants-a-source
  (ok (signals (setf *heuristic-sink* (random-integer 0 10)) 'type-error))
  (ok (signals (setf *heuristic-sink* (random-fraction nil)) 'type-error))
  (ok (signals (setf *heuristic-sink* (copy-random-source 7)) 'type-error)))
