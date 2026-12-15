import MochiMread.TextEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem text_cell_escape_bit (value : UInt64) :
    value.toBitVec.getLsbD 62=decide (value.toNat/Mochi.Disk.R2.Read.esc%2=1) := by
  simp only [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,UInt64.toNat_toBitVec,
    Mochi.Disk.R2.Read.esc]
  rfl

theorem text_cell_offset_word (value : UInt64) :
    (value.toBitVec &&& 137438953471#64).toNat=value.toNat%2^37 := by
  simp only [BitVec.toNat_and,UInt64.toNat_toBitVec]
  change value.toNat &&& (2^37-1)=value.toNat%2^37
  exact Nat.and_two_pow_sub_one_eq_mod value.toNat 37

theorem text_cell_length_word (value : UInt64) :
    (((value.toBitVec >>> 37).setWidth 32) &&& 33554431#32).toNat=
      value.toNat/2^37%2^25 := by
  simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    UInt64.toNat_toBitVec,Nat.shiftRight_eq_div_pow]
  change ((value.toNat/2^37)%2^32) &&& (2^25-1)=value.toNat/2^37%2^25
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd _ (by decide : 2^25∣2^32)

/-- The actual BT guard selects exactly the unchanged pure packed-cell span action. -/
theorem text_packed_span_spec (tables : Mochi.Disk.R2.Read.T) (value : UInt64) (output : ByteArray)
    (packed : value.toBitVec.getLsbD 62=false) :
    (Mochi.Disk.R2.Read.spanAt tables value.toNat).run output=
      (Except.ok (Mochi.Disk.R2.Read.spanOf value.toNat),output) := by
  have noEscape : ¬value.toNat/Mochi.Disk.R2.Read.esc%2=1 := by
    intro escaped
    have selected := text_cell_escape_bit value
    rw [escaped] at selected
    simp only [decide_true] at selected
    rw [packed] at selected
    contradiction
  have noEscapeValue : value.toNat/Mochi.Disk.R2.Read.esc%2=0 := by
    have bound := Nat.mod_lt (value.toNat/Mochi.Disk.R2.Read.esc) (by decide : 0<2)
    omega
  simp only [Mochi.Disk.R2.Read.spanAt,noEscapeValue,
    show ((0 : Nat)==1)=false by rfl,Bool.false_eq_true,↓reduceIte]
  rfl

end Mochi.Machine.Mread
