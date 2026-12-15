import MochiMread.TextLatin

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The stored low byte of the actual sign-extended32-bit OR is the old leading byte. -/
theorem text_latin_leading_word (byte : UInt8) :
    (((byte.toBitVec >>> 6).setWidth 32 ||| BitVec.ofInt 32 (-64)).setWidth 8)=
      ((0xC0 : UInt8) ||| (byte >>> 6)).toBitVec := by
  change (((byte.toBitVec >>> 6).setWidth 32 ||| 4294967232#32).setWidth 8)=
    192#8 ||| (byte.toBitVec >>> 6)
  simp only [BitVec.setWidth_or,BitVec.setWidth_setWidth_of_le _ (by decide : 8≤32),
    BitVec.setWidth_eq,show (4294967232#32).setWidth 8=192#8 by rfl]
  exact BitVec.or_comm _ _

/-- The actual32-bit AND/OR continuation stores exactly the unchanged old continuation byte. -/
theorem text_latin_continuation_word (byte : UInt8) :
    (((byte.toBitVec.setWidth 32 &&& 63#32) ||| BitVec.ofInt 32 (-128)).setWidth 8)=
      ((0x80 : UInt8) ||| (byte &&& 0x3F)).toBitVec := by
  change (((byte.toBitVec.setWidth 32 &&& 63#32) ||| 4294967168#32).setWidth 8)=
    128#8 ||| (byte.toBitVec &&& 63#8)
  simp only [BitVec.setWidth_or,BitVec.setWidth_and,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8≤32),BitVec.setWidth_eq,
    show (63#32).setWidth 8=63#8 by rfl,
    show (4294967168#32).setWidth 8=128#8 by rfl]
  exact BitVec.or_comm _ _

theorem text_latin_sign_bit (byte : UInt8) :
    byte.toBitVec.msb=decide (¬byte<0x80) := by
  rw [BitVec.msb_eq_decide]
  congr 1
  apply propext
  change (128≤byte.toNat) ↔ ¬byte.toNat<128
  omega

theorem text_latin_step_size (acc : ByteArray) (byte : UInt8) :
    (textLatinStep acc byte).size=acc.size+(if byte<0x80 then 1 else 2) := by
  unfold textLatinStep
  split <;> simp [ByteArray.size_push,Nat.add_assoc]

theorem text_latin_step_size_bound (acc : ByteArray) (byte : UInt8) :
    acc.size+1≤(textLatinStep acc byte).size ∧ (textLatinStep acc byte).size≤acc.size+2 := by
  rw [text_latin_step_size]
  split <;> omega

end Mochi.Machine.Mread
