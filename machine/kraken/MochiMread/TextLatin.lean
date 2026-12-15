import MochiMread.TextWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The emitted one-byte or two-byte UTF-8 contribution of a Latin-1 byte. -/
def textLatinStep (acc : ByteArray) (byte : UInt8) : ByteArray :=
  if byte<0x80 then acc.push byte
  else (acc.push ((0xC0 : UInt8) ||| (byte >>> 6))).push ((0x80 : UInt8) ||| (byte &&& 0x3F))

/-- A suffix of the unchanged decoder fold, with an explicit output accumulator. -/
def textLatinFold (bytes : ByteArray) (start : Nat) (acc : ByteArray) : ByteArray :=
  bytes.foldl textLatinStep acc start

theorem text_latin_fold_eq_old (bytes : ByteArray) :
    textLatinFold bytes 0 ByteArray.empty=Mochi.Disk.R2.Read.latin1 bytes := rfl

theorem text_latin_step_ascii (acc : ByteArray) (byte : UInt8) (ascii : byte<0x80) :
    textLatinStep acc byte=acc.push byte := by
  simp only [textLatinStep,ascii,↓reduceIte]

theorem text_latin_step_extended (acc : ByteArray) (byte : UInt8) (extended : ¬byte<0x80) :
    textLatinStep acc byte=
      (acc.push ((0xC0 : UInt8) ||| (byte >>> 6))).push ((0x80 : UInt8) ||| (byte &&& 0x3F)) := by
  simp only [textLatinStep,extended,↓reduceIte]

theorem text_latin_fold_finish (bytes acc : ByteArray) :
    textLatinFold bytes bytes.size acc=acc := by
  simp [textLatinFold,ByteArray.foldl,ByteArray.foldlM,ByteArray.foldlM.loop]

theorem text_latin_fold_next (bytes acc : ByteArray) (start : Nat) (inside : start<bytes.size) :
    textLatinFold bytes start acc=
      textLatinFold bytes (start+1) (textLatinStep acc bytes[start]) := by
  unfold textLatinFold ByteArray.foldl ByteArray.foldlM
  simp only [dif_pos (Nat.le_refl bytes.size)]
  have remaining : bytes.size-start=(bytes.size-(start+1))+1 := by omega
  rw [remaining]
  rw [ByteArray.foldlM.loop]
  simp only [inside,↓reduceDIte]
  rfl

end Mochi.Machine.Mread
