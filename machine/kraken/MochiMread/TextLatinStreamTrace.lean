import MochiMread.TextLatinFullByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem text_latin_fold_from_accumulator (bytes pending : ByteArray) (start : Nat)
    (bounded : start≤bytes.size) :
    textLatinFold bytes start pending=pending++textLatinFold bytes start ByteArray.empty := by
  simpa only [ByteArray.append_empty] using text_latin_fold_append bytes pending ByteArray.empty start bounded

theorem text_latin_stream_next (before after : OutputWorld) (bytes pending nextPending : ByteArray)
    (start : Nat) (inside : start<bytes.size)
    (step : after.stdout.toList ++ nextPending.toList=
      before.stdout.toList ++ (textLatinStep pending bytes[start]).toList) :
    after.stdout.toList ++ (textLatinFold bytes (start+1) nextPending).toList=
      before.stdout.toList ++ (textLatinFold bytes start pending).toList := by
  rw [text_latin_fold_next bytes pending start inside]
  rw [text_latin_fold_from_accumulator bytes nextPending (start+1) (by omega),
    text_latin_fold_from_accumulator bytes (textLatinStep pending bytes[start]) (start+1) (by omega),
    Mochi.Impl.BA.toList_append,Mochi.Impl.BA.toList_append]
  rw [←List.append_assoc,step,List.append_assoc]

theorem text_latin_stream_failure (before after : OutputWorld) (bytes pending : ByteArray)
    (start sent : Nat) (bounded : start≤bytes.size)
    (stdout : after.stdout.toList=before.stdout.toList ++ pending.toList.take sent) :
    ∃ rest : List UInt8, after.stdout.toList ++ rest=
      before.stdout.toList ++ (textLatinFold bytes start pending).toList := by
  let tail := (textLatinFold bytes start ByteArray.empty).toList
  refine ⟨pending.toList.drop sent ++ tail,?_⟩
  rw [stdout,text_latin_fold_from_accumulator bytes pending start bounded,Mochi.Impl.BA.toList_append]
  simpa only [tail,List.append_assoc] using
    congrArg (fun values => before.stdout.toList ++ values ++ tail) (List.take_append_drop sent pending.toList)

end Mochi.Machine.Mread
