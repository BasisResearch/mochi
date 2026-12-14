import MochiMread.ParseCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returnsWith

theorem decimal_magic_quotient (value : Nat) (bounded : value < 2^64) :
    (value*14757395258967641293/2^64)/8=value/10 := by
  omega

theorem decimal_next_bound (value digit : Nat) (digitBound : digit < 10)
    (guard : value ≤ (2^64-1-digit)/10) :
    value*10+digit < 2^64 := by
  omega

theorem decimal_guard_iff (value digit : Nat) (digitBound : digit < 10) :
    value ≤ (2^64-1-digit)/10 ↔ value*10+digit < 2^64 := by
  omega

/-- The exact high-half MUL result and subsequent SHR compute unsigned division by ten. -/
theorem decimal_machine_high_shift (value : UInt64) :
    ((BitVec.ofInt 64 ((value.toBitVec.unsigned*(14757395258967641293#64).unsigned) >>> 64)) >>> 3).toNat=
      value.toNat/10 := by
  have bounded : value.toNat < 2^64 := by
    simpa only [UInt64.toNat_toBitVec] using value.toBitVec.isLt
  have highBound : value.toNat*14757395258967641293/2^64 < 2^64 := by omega
  change ((BitVec.ofInt 64 (((value.toNat : Int)*(14757395258967641293 : Int)) >>> 64)) >>> 3).toNat=_
  rw [Int.shiftRight_eq_div_pow]
  have product : (value.toNat : Int)*14757395258967641293=
      ((value.toNat*14757395258967641293 : Nat) : Int) :=
    (Int.natCast_mul value.toNat 14757395258967641293).symm
  rw [product,←Int.natCast_ediv,BitVec.ofInt_natCast]
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt highBound,Nat.shiftRight_eq_div_pow]
  exact decimal_magic_quotient value.toNat bounded

theorem parser_ascii_guard (byte : UInt8) :
    ((byte.toNat+4294967248)%4294967296)%256 ≤ 9 ↔
      48 ≤ byte.toNat ∧ byte.toNat ≤ 57 := by
  have bounded := byte.toBitVec.isLt
  simp only [UInt8.toNat_toBitVec] at bounded
  omega

theorem parser_ascii_msb (byte : UInt8) (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) :
    byte.toBitVec.msb=false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt]
  simp only [UInt8.toNat_toBitVec]
  omega

theorem parser_ascii_signed_byte (byte : UInt8) (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) :
    (byte.toBitVec.signExtend 32).toNat=byte.toNat := by
  rw [BitVec.toNat_signExtend,parser_ascii_msb byte digit]
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,BitVec.toNat_setWidth,UInt8.toNat_toBitVec]
  omega

theorem parser_digit_complement (byte : UInt8) (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) :
    (~~~(BitVec.ofNat 64 (byte.toNat-48))).toNat=2^64-1-(byte.toNat-48) := by
  rw [BitVec.toNat_not,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


theorem parser_ascii_subtract (byte : UInt8) (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) :
    (byte.toBitVec.signExtend 32-48#32).toNat=byte.toNat-48 := by
  rw [BitVec.toNat_sub,parser_ascii_signed_byte byte digit]
  simp only [show (48#32).toNat=48 by rfl]
  omega

theorem parser_ascii_digit_signed (byte : UInt8) (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) :
    (byte.toBitVec.signExtend 32-48#32).signExtend 64=BitVec.ofNat 64 (byte.toNat-48) := by
  have positive : (byte.toBitVec.signExtend 32-48#32).msb=false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt,parser_ascii_subtract byte digit]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend,positive]
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,BitVec.toNat_setWidth,
    parser_ascii_subtract byte digit,BitVec.toNat_ofNat]

end Mochi.Machine.Mread
