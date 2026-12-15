import MochiMread.PutSliceBufferedFittingInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A complete positive bounded slice returns the old Lean action with its represented pending output, or exits with its exact logical-output prefix. -/
def BoundedSliceResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (∃ pendingBytes : ByteArray, pendingBytes.size≤65536 ∧ final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base pendingBytes (counter.toNat+data.regs.rcx.toNat) final.cpu ∧
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
      (initial.stdout++pending)=(Except.ok (),final.world.output.stdout++pendingBytes) ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤(pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size ∧
      final.world.output.stdout.toList=initial.stdout.toList++
        (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList.take sent)

/-- Exact flushed and remaining physical fragments give the same old action and full logical-output prefix relation. -/
theorem flush_copy_bounded_result {retained data base stop bytes pending initial final} {counter : UInt64}
    (payload remaining : ByteArray) (remainingBound : remaining.size≤65536)
    (lengthBound : data.regs.rcx.toNat≤bytes.size)
    (offsetBound : data.regs.rdx.toNat≤bytes.size-data.regs.rcx.toNat)
    (split : payload++remaining=pending++bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat))
    (result : FlushCopySliceResult retained data base stop payload remaining
      (counter.toNat+data.regs.rcx.toNat) initial final) :
    BoundedSliceResult retained data base stop bytes pending counter initial final := by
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
