import MochiMread.BufferedAdviceFullWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Exact flushed and remaining physical fragments give the same old action and full logical-output prefix relation. -/
theorem advised_flush_copy_bounded_result {retained data base stop bytes pending initial final} {counter : UInt64}
    (payload remaining : ByteArray) (remainingBound : remaining.size≤65536)
    (lengthBound : data.regs.rcx.toNat≤bytes.size)
    (offsetBound : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat)
    (split : payload++remaining=pending++bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat))
    (result : FlushCopySliceResult retained data base stop payload remaining
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) initial final) :
    AdvisedBoundedSliceResult retained data base stop bytes pending counter initial final := by
  rcases result with returned | failed
  · refine Or.inl ⟨remaining,remainingBound,returned.1,returned.2.1,returned.2.2.1,?_,returned.2.2.2.2⟩
    exact flush_copy_slice_refines_old bytes pending lengthBound offsetBound split (Or.inl returned) returned.2.1
  · obtain ⟨status,stderr,sent,bounded,stdout⟩ := failed
    have wholeBound : sent≤(pending++bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).size := by
      rw [←split,ByteArray.size_append]
      omega
    have take : (pending++bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList.take sent=payload.toList.take sent := by
      rw [←split,Mochi.Impl.BA.toList_append,List.take_append_of_le_length
        (by simpa only [Mochi.Impl.BA.length_toList] using bounded)]
    refine Or.inr ⟨status,stderr,sent,wholeBound,?_⟩
    rw [take]
    exact stdout

end Mochi.Machine.Mread
