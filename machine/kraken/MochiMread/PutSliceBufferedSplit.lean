import MochiMread.PutSliceBufferedFillingOwned

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The old byte-array extraction splits into exactly the prefix flushed by the first copy and its remaining suffix. -/
theorem put_slice_split_bytes (selected : ByteArray) (cut : Nat) :
    selected.extract 0 cut++selected.extract cut selected.size=selected := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
  rw [Mochi.Impl.BA.toList_append,Mochi.Impl.BA.toList_extract,Mochi.Impl.BA.toList_extract]
  simp only [Nat.sub_zero,List.drop_zero]
  have remainingLength : (selected.toList.drop cut).length=selected.size-cut := by
    rw [List.length_drop,Mochi.Impl.BA.length_toList]
  rw [←remainingLength,List.take_length,List.take_append_drop]

/-- The first real copy fills a partial physical buffer with exactly 65536 represented bytes. -/
theorem put_slice_filled_payload_size (pending selected : ByteArray) (short : pending.size<65536)
    (overflow : 65536-pending.size<selected.size) :
    (pending++selected.extract 0 (65536-pending.size)).size=65536 := by
  have piece : (selected.extract 0 (65536-pending.size)).size=65536-pending.size := by
    simpa only [Nat.zero_add] using put_slice_extract_size selected 0 (65536-pending.size)
      (by omega) (Nat.zero_le _)
  rw [ByteArray.size_append,piece]
  omega

end Mochi.Machine.Mread
