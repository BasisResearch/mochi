import MochiMread.TextLatinByteWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_latin_output_begin (output bytes pending : ByteArray) :
    output++textLatinFold bytes 0 pending=(output++pending)++Mochi.Disk.R2.Read.latin1 bytes := by
  rw [text_latin_fold_accumulator,ByteArray.append_assoc]

theorem text_latin_output_next (output bytes pending : ByteArray) (start : Nat)
    (inside : start<bytes.size) :
    output++textLatinFold bytes start pending=
      output++textLatinFold bytes (start+1) (textLatinStep pending bytes[start]) := by
  rw [text_latin_fold_next bytes pending start inside]

theorem text_latin_output_flush (output bytes pending : ByteArray) (start : Nat)
    (bounded : start≤bytes.size) :
    output++textLatinFold bytes start pending=
      (output++pending)++textLatinFold bytes start ByteArray.empty := by
  have restored := text_latin_fold_append bytes pending ByteArray.empty start bounded
  simp only [ByteArray.append_empty] at restored
  rw [restored,ByteArray.append_assoc]

theorem text_latin_output_done (output bytes pending : ByteArray) :
    output++textLatinFold bytes bytes.size pending=output++pending := by
  rw [text_latin_fold_finish]

end Mochi.Machine.Mread
