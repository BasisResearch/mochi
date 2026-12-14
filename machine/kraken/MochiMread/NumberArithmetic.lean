import MochiMread.ParseArithmetic
import Init.Data.Nat.ToString

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The native subtraction after the reciprocal quotient gives the exact decimal remainder. -/
theorem number_remainder_word (value : Nat) :
    BitVec.ofNat 64 value-BitVec.ofNat 64 (value/10)*10#64=BitVec.ofNat 64 (value%10) := by
  have decomposition : value=value%10+(value/10)*10 := by omega
  have words : BitVec.ofNat 64 value=
      BitVec.ofNat 64 (value%10)+BitVec.ofNat 64 (value/10)*10#64 := by
    simpa only [BitVec.ofNat_add,BitVec.ofNat_mul] using congrArg (BitVec.ofNat 64) decomposition
  rw [words,BitVec.add_sub_cancel]

/-- Every native decimal output fits the actual twenty-byte digit array. -/
theorem number_digits_bound (value : UInt64) : (Nat.toDigits 10 value.toNat).length ≤ 20 := by
  apply (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr
  have bounded : value.toNat < 2^64 := value.toBitVec.isLt
  omega

/-- Division decreases every continued native digit loop. -/
theorem number_quotient_progress (value : Nat) (continued : 10 ≤ value) :
    0 < value/10 ∧ value/10 < value := by omega

/-- Decimal characters have exactly the one-byte UTF-8 encoding stored by the machine. -/
theorem number_ascii_digit_utf8 (digit : Nat) (bounded : digit < 10) :
    (String.singleton (Nat.digitChar digit)).toUTF8=⟨#[(digit+48).toUInt8]⟩ := by
  have cases : digit=0 ∨ digit=1 ∨ digit=2 ∨ digit=3 ∨ digit=4 ∨
      digit=5 ∨ digit=6 ∨ digit=7 ∨ digit=8 ∨ digit=9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The final digit of a value below ten is the original Lean decimal representation. -/
theorem number_small_repr (value : Nat) (bounded : value < 10) :
    (toString value).toUTF8=⟨#[(value+48).toUInt8]⟩ := by
  rw [Nat.toString_eq_repr,Nat.repr_of_lt bounded]
  exact number_ascii_digit_utf8 value bounded

/-- Quotient output followed by its current digit is the unchanged Lean decimal representation. -/
theorem number_large_repr (value : Nat) (continued : 10 ≤ value) :
    (toString value).toUTF8=
      (toString (value/10)).toUTF8++⟨#[(value%10+48).toUInt8]⟩ := by
  rw [Nat.toString_eq_repr,Nat.repr_of_ge continued]
  change ((value/10).repr++String.singleton (Nat.digitChar (value%10))).toByteArray=_
  rw [String.toByteArray_append]
  have encoded := number_ascii_digit_utf8 (value%10) (by omega)
  simpa only [String.toUTF8_eq_toByteArray,Nat.toString_eq_repr] using
    congrArg (fun bytes => (value/10).repr.toByteArray++bytes) encoded

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_remainder_word
#print axioms Mochi.Machine.Mread.number_digits_bound
#print axioms Mochi.Machine.Mread.number_quotient_progress
#print axioms Mochi.Machine.Mread.number_ascii_digit_utf8
#print axioms Mochi.Machine.Mread.number_small_repr
#print axioms Mochi.Machine.Mread.number_large_repr
