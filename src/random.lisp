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
;;;
;;; Contract commit: stubs. The lambda lists and the docstrings are final.

(defstruct (random-source (:constructor %make-random-source (state))
                          (:copier nil))
  "A seeded generator of pseudo-random numbers: SplitMix64. Made by
MAKE-RANDOM-SOURCE, copied by COPY-RANDOM-SOURCE."
  (state 0 :type (unsigned-byte 64)))

(defun make-random-source (seed)
  "A fresh RANDOM-SOURCE for SEED, a non-negative integer (else a
TYPE-ERROR): its state is SEED modulo 2^64, so two sources made from one
seed give the same numbers, on every Lisp."
  (declare (ignore seed))
  (not-implemented 'make-random-source))

(defun copy-random-source (source)
  "A fresh RANDOM-SOURCE in the state of SOURCE: the two give the same
numbers from here on, and drawing from one does not move the other."
  (declare (ignore source))
  (not-implemented 'copy-random-source))

(defun random-integer (source n)
  "The next integer of SOURCE in [0, N), N a positive integer (else a
TYPE-ERROR). For N up to 2^64 it draws one word w and returns
floor(w * N / 2^64). For a larger N it draws k words, k the least with
N <= 2^(64k), reads them as one number w of 64k bits, the first word drawn
the most significant, and returns floor(w * N / 2^(64k))."
  (declare (ignore source n))
  (not-implemented 'random-integer))

(defun random-fraction (source)
  "The next rational of SOURCE in [0, 1): one word w, as w / 2^64."
  (declare (ignore source))
  (not-implemented 'random-fraction))
