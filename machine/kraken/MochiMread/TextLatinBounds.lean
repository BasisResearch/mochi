import MochiMread.TextLatinAppend

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_latin_fold_size_bounds (bytes acc : ByteArray) (start : Nat) (bounded : start≤bytes.size) :
    acc.size+(bytes.size-start)≤(textLatinFold bytes start acc).size ∧
      (textLatinFold bytes start acc).size≤acc.size+2*(bytes.size-start) := by
  by_cases finished : start=bytes.size
  · subst start
    rw [text_latin_fold_finish]
    omega
  · have inside : start<bytes.size := by omega
    rw [text_latin_fold_next _ _ _ inside]
    have next := text_latin_fold_size_bounds bytes (textLatinStep acc bytes[start]) (start+1) (by omega)
    have stepSize := text_latin_step_size_bound acc bytes[start]
    omega
termination_by bytes.size-start

theorem text_latin_old_size_bounds (bytes : ByteArray) :
    bytes.size≤(Mochi.Disk.R2.Read.latin1 bytes).size ∧
      (Mochi.Disk.R2.Read.latin1 bytes).size≤2*bytes.size := by
  have bounds := text_latin_fold_size_bounds bytes ByteArray.empty 0 (by omega)
  simpa only [text_latin_fold_eq_old,ByteArray.size_empty,Nat.zero_add,Nat.sub_zero] using bounds

end Mochi.Machine.Mread
