(in-package #:optimize-protocol)

;;; Seeded random numbers (0.7.0). A heuristic backend draws every random
;;; choice from a RANDOM-SOURCE made from the seed of its run, so that a
;;; seeded run is the same on every Lisp. CL:RANDOM-STATE cannot be seeded
;;; portably and the stack has no generator library yet; this one moves
;;; there when it exists.
;;;
;;; The algorithm is SplitMix64, in integer arithmetic modulo 2^64 only:
;;;
;;;   state <- (state + #x9E3779B97F4A7C15) mod 2^64
;;;   z <- state
;;;   z <- ((z xor (z >> 30)) * #xBF58476D1CE4E5B9) mod 2^64
;;;   z <- ((z xor (z >> 27)) * #x94D049BB133111EB) mod 2^64
;;;   the word is z xor (z >> 31)
;;;
;;; The state of a fresh source is its seed modulo 2^64. No float, no
;;; CL:RANDOM, no implementation-dependent arithmetic anywhere in this file.
;;; NEXT-WORD is the only place that moves a state; a range is taken by
;;; multiplying and shifting, never by MOD, so the numbers are pinned.

(defstruct (random-source (:constructor %make-random-source (state))
                          (:copier nil))
  "A seeded generator of pseudo-random numbers: SplitMix64. Made by
MAKE-RANDOM-SOURCE, copied by COPY-RANDOM-SOURCE."
  (state 0 :type (unsigned-byte 64)))

(defun make-random-source (seed)
  "A fresh RANDOM-SOURCE for SEED, a non-negative integer (else a
TYPE-ERROR): its state is SEED modulo 2^64, so two sources made from one
seed give the same numbers, on every Lisp."
  (check-type seed (integer 0))
  (%make-random-source (ldb (byte 64 0) seed)))

(defun copy-random-source (source)
  "A fresh RANDOM-SOURCE in the state of SOURCE: the two give the same
numbers from here on, and drawing from one does not move the other."
  (check-type source random-source)
  (%make-random-source (random-source-state source)))

(defun next-word (source)
  "The next word of SOURCE, an integer below 2^64: one step of SplitMix64."
  (declare (type random-source source))
  (flet ((word (integer) (ldb (byte 64 0) integer)))
    (let* ((state (word (+ (random-source-state source) #x9E3779B97F4A7C15)))
           (z state))
      (setf (random-source-state source) state)
      (setf z (word (* (logxor z (ash z -30)) #xBF58476D1CE4E5B9)))
      (setf z (word (* (logxor z (ash z -27)) #x94D049BB133111EB)))
      (logxor z (ash z -31)))))

(defun random-integer (source n)
  "The next integer of SOURCE in [0, N), N a positive integer (else a
TYPE-ERROR). For N up to 2^64 it draws one word w and returns
floor(w * N / 2^64). For a larger N it draws k words, k the least with
N <= 2^(64k), reads them as one number w of 64k bits, the first word drawn
the most significant, and returns floor(w * N / 2^(64k))."
  (check-type source random-source)
  (check-type n (integer 1))
  (let ((words (max 1 (ceiling (integer-length (1- n)) 64)))
        (w 0))
    (dotimes (i words)
      (setf w (+ (ash w 64) (next-word source))))
    (ash (* w n) (* -64 words))))

(defun random-fraction (source)
  "The next rational of SOURCE in [0, 1): one word w, as w / 2^64."
  (check-type source random-source)
  (/ (next-word source) (ash 1 64)))
