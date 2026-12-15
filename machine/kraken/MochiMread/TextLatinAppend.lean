import MochiMread.TextLatinWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_latin_step_append (preceding acc : ByteArray) (byte : UInt8) :
    textLatinStep (preceding++acc) byte=preceding++textLatinStep acc byte := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [←Mochi.Impl.BA.toList_eq]
  by_cases ascii : byte<0x80
  · simp [textLatinStep,ascii,Mochi.Impl.BA.toList_append,Mochi.Impl.BA.toList_push,List.append_assoc]
  · simp [textLatinStep,ascii,Mochi.Impl.BA.toList_append,Mochi.Impl.BA.toList_push,List.append_assoc]

theorem text_latin_fold_append (bytes preceding acc : ByteArray) (start : Nat) (bounded : start≤bytes.size) :
    textLatinFold bytes start (preceding++acc)=preceding++textLatinFold bytes start acc := by
  by_cases finished : start=bytes.size
  · subst start
    rw [text_latin_fold_finish,text_latin_fold_finish]
  · have inside : start<bytes.size := by omega
    rw [text_latin_fold_next _ _ _ inside,text_latin_fold_next bytes acc start inside,
      text_latin_step_append]
    exact text_latin_fold_append bytes preceding (textLatinStep acc bytes[start]) (start+1) (by omega)
termination_by bytes.size-start

theorem text_latin_fold_accumulator (bytes acc : ByteArray) :
    textLatinFold bytes 0 acc=acc++Mochi.Disk.R2.Read.latin1 bytes := by
  have appended := text_latin_fold_append bytes acc ByteArray.empty 0 (by omega)
  simpa only [ByteArray.append_empty,text_latin_fold_eq_old] using appended

end Mochi.Machine.Mread
