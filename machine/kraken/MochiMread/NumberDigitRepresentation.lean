import MochiMread.NumberDigitWord

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The actual doubled-LEA subtraction is the decimal remainder of every native input word. -/
theorem number_remainder_nat (value : UInt64) :
    (value.toBitVec-
      ((BitVec.ofNat 64 (value.toNat/10)+BitVec.ofNat 64 (value.toNat/10)*4#64)+
       (BitVec.ofNat 64 (value.toNat/10)+BitVec.ofNat 64 (value.toNat/10)*4#64))).toNat=value.toNat%10 := by
  rw [number_double_five]
  have bits : BitVec.ofNat 64 value.toNat=value.toBitVec := by simp
  have remainder := number_remainder_word value.toNat
  rw [bits] at remainder
  rw [remainder,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have bounded := Nat.mod_lt value.toNat (by decide : 0 < 10)
  omega

/-- The emitted 32-bit ASCII addition produces the exact zero-extended 64-bit digit word. -/
theorem number_ascii_word (digit : Nat) (bounded : digit < 10) :
    UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.ofNat 32 digit+48#32))=UInt64.ofNat (digit+48) := by
  apply UInt64.toNat_inj.mp
  change ((BitVec.ofNat 32 digit+48#32).setWidth 64).toNat=(UInt64.ofNat (digit+48)).toNat
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat,UInt64.toNat_ofNat',
    show (48#32).toNat=48 by rfl]
  omega

/-- The zero-extended digit word is exactly the low byte written to the native array. -/
theorem number_ascii_byte_lift (digit : Nat) (bounded : digit < 10) :
    UInt64.ofNat (digit+48)=((digit+48).toUInt8).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [Nat.toUInt8_eq,UInt64.toNat_ofNat',UInt8.toNat_toUInt64,UInt8.toNat_ofNat']
  omega

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_remainder_nat
#print axioms Mochi.Machine.Mread.number_ascii_word
#print axioms Mochi.Machine.Mread.number_ascii_byte_lift
