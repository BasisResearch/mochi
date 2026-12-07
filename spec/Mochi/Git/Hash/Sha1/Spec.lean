module

public import Mochi.Git.Hash.Sha256.Spec

/-!
# `Hash.Sha1.Spec`: the FIPS 180-4 transcription of SHA-1

Written for Mochi in the style of lean4-hash's `Hash.Sha256.Spec`, which it
reuses for everything SHA-1 shares with SHA-256: bit strings and words
(§3.1), padding (§5.1.1, identical for both) and parsing (§5.2.1). What is
new is §4.1.1 (the functions `f_t`), §4.2.1 (the constants `K_t`), §5.3.1
(the initial hash value) and §6.1.2 (the hash computation).

As in the SHA-256 transcription, words are `BitVec 32`, loops are `Nat.fold`
and every index carries its proof. Transcription fidelity is a human trust
step, checked against the standard and against NIST's example vectors
(`Vectors.lean`, by the kernel).
-/

@[expose] public section

namespace Hash.Sha1.Spec

open Hash.Sha256.Spec (Word bitsOfWord bitsOfBytes bytesOfBits pad parse)

/-! ## §4.1.1: the SHA-1 functions -/

def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def Parity (x y z : Word) : Word := x ^^^ y ^^^ z
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 §4.1.1: `f_t` is `Ch` for `0 ≤ t ≤ 19`, `Parity` for
`20 ≤ t ≤ 39`, `Maj` for `40 ≤ t ≤ 59` and `Parity` for `60 ≤ t ≤ 79`. -/
def f (t : Nat) (x y z : Word) : Word :=
  if t ≤ 19 then Ch x y z
  else if t ≤ 39 then Parity x y z
  else if t ≤ 59 then Maj x y z
  else Parity x y z

/-! ## §4.2.1: the SHA-1 constants -/

def K (t : Nat) : Word :=
  if t ≤ 19 then 0x5a827999
  else if t ≤ 39 then 0x6ed9eba1
  else if t ≤ 59 then 0x8f1bbcdc
  else 0xca62c1d6

/-! ## §5.3.1: the SHA-1 initial hash value -/

def H0 : Vector Word 5 := #v[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-! ## §6.1.2: the SHA-1 hash computation -/

/-- Step 1, the first sixteen words: `W_t = M_t` for `0 ≤ t ≤ 15`. -/
def scheduleInit (block : Vector Word 16) : Vector Word 80 :=
  Vector.ofFn fun i : Fin 80 => if h : i.val < 16 then block[i.val] else 0

/-- Step 1, the recurrence: `W_t = ROTL¹(W_{t-3} ⊕ W_{t-8} ⊕ W_{t-14} ⊕ W_{t-16})`
for `16 ≤ t ≤ 79`. -/
def scheduleStep (i : Nat) (hi : i < 64) (acc : Vector Word 80) : Vector Word 80 :=
  have h3 : i + 16 - 3 < 80 := by omega
  have h8 : i + 16 - 8 < 80 := by omega
  have h14 : i + 16 - 14 < 80 := by omega
  have h16 : i + 16 - 16 < 80 := by omega
  acc.set (i + 16)
    ((acc[i + 16 - 3] ^^^ acc[i + 16 - 8] ^^^ acc[i + 16 - 14] ^^^ acc[i + 16 - 16]).rotateLeft 1)
    (by omega)

/-- Step 1: the eighty-word message schedule. -/
def schedule (block : Vector Word 16) : Vector Word 80 :=
  Nat.fold 64 scheduleStep (scheduleInit block)

/-- Step 3, one round on the working variables `⟨a, b, c, d, e⟩`:
`T = ROTL⁵(a) + f_t(b, c, d) + e + K_t + W_t`, `e = d`, `d = c`,
`c = ROTL³⁰(b)`, `b = a`, `a = T`. -/
def round (sched : Vector Word 80) (t : Nat) (ht : t < 80) (st : Vector Word 5) : Vector Word 5 :=
  let a := st[0]
  let b := st[1]
  let c := st[2]
  let d := st[3]
  let e := st[4]
  let T := a.rotateLeft 5 + f t b c d + e + K t + sched[t]
  #v[T, a, b.rotateLeft 30, c, d]

/-- Steps 2–4: initialise the working variables from `H`, run the eighty
rounds, add the working variables into `H`. -/
def compress (H : Vector Word 5) (block : Vector Word 16) : Vector Word 5 :=
  let final := Nat.fold 80 (round (schedule block)) H
  Vector.ofFn fun i : Fin 5 => H[i.1] + final[i.1]

/-- §6.1: the hash value after every block of the padded message. -/
def hash (M : List Bool) : Vector Word 5 := (parse (pad M)).foldl compress H0

/-- §3.1: the final hash value as a 160-bit string. -/
def bitsOfWords (H : Vector Word 5) : List Bool :=
  (List.finRange 5).flatMap fun i => bitsOfWord H[i]

/-- SHA-1 as FIPS 180-4 defines it: a bit string to a 160-bit string. -/
def sha1 (M : List Bool) : List Bool := bitsOfWords (hash M)

/-- SHA-1 on byte-aligned messages. -/
def sha1_bytes (msg : List UInt8) : List UInt8 := bytesOfBits (sha1 (bitsOfBytes msg))

end Hash.Sha1.Spec
