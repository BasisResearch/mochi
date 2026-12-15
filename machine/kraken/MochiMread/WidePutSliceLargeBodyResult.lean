import MochiMread.WideOutputAgreement
import MochiMread.WidePutSliceLargeBodyResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The native body reaches its epilogue with both byte sequences fully emitted and the count word cleared. -/
structure PutSliceWideLargeBodySuccess (caller : MachineData) (initial : OutputWorld)
    (base : Int64) (pending selected : ByteArray) (final : WorldState ProcessWorld) : Prop where
  atReturn : final.cpu.pc=base+631
  live : final.world.status=none
  frame : WordFrame (putSliceWideClearedData caller base) final.cpu.data
  r10 : final.cpu.data.regs.r10=caller.regs.r10
  remaining : final.cpu.data.regs.r9=0
  cursor : final.cpu.data.regs.r8=UInt64.ofBitVec
    (caller.regs.r8.toBitVec+BitVec.ofNat 64 selected.size)
  stdout : final.world.output.stdout.toList=initial.stdout.toList++(pending++selected).toList
  stderr : final.world.output.stderr=initial.stderr

/-- Full direct-body output or exactly the emitted prefix before the native status-three exit. -/
def PutSliceWideLargeBodyResult (caller : MachineData) (initial : OutputWorld)
    (base : Int64) (pending selected : ByteArray) (final : WorldState ProcessWorld) : Prop :=
  PutSliceWideLargeBodySuccess caller initial base pending selected final ∨
    (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
      ∃ sent, sent≤(pending++selected).size ∧
        final.world.output.stdout.toList=initial.stdout.toList++(pending++selected).toList.take sent)

/-- A failing initial pending flush has emitted exactly a prefix of the whole logical output. -/
theorem put_slice_wide_large_pending_failure_result {caller initial base pending selected final}
    (failed : final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
      ∃ sent, sent≤pending.size ∧
        final.world.output.stdout.toList=initial.stdout.toList++pending.toList.take sent) :
    PutSliceWideLargeBodyResult caller initial base pending selected final := by
  obtain ⟨status,stderr,sent,bounded,stdout⟩ := failed
  refine Or.inr ⟨status,stderr,sent,?_,?_⟩
  · rw [ByteArray.size_append]
    omega
  · rw [Mochi.Impl.BA.toList_append,List.take_append_of_le_length
      (by simpa only [Mochi.Impl.BA.length_toList] using bounded)]
    exact stdout

/-- A failing direct write extends the completely flushed pending prefix by its exact selected-byte prefix. -/
theorem put_slice_wide_large_direct_failure_result {caller initial base pending selected final}
    (output : OutputWorld)
    (beforeStdout : output.stdout.toList=initial.stdout.toList++pending.toList)
    (beforeStderr : output.stderr=initial.stderr)
    (failed : final.world.status=some 3 ∧ final.world.output.stderr=output.stderr ∧
      ∃ sent, sent≤selected.size ∧
        final.world.output.stdout.toList=output.stdout.toList++selected.toList.take sent) :
    PutSliceWideLargeBodyResult caller initial base pending selected final := by
  obtain ⟨status,stderr,sent,bounded,stdout⟩ := failed
  refine Or.inr ⟨status,stderr.trans beforeStderr,pending.size+sent,?_,?_⟩
  · rw [ByteArray.size_append]
    omega
  · rw [Mochi.Impl.BA.toList_append,←Mochi.Impl.BA.length_toList pending,List.take_length_add_append]
    rw [stdout,beforeStdout,List.append_assoc]

end Mochi.Machine.Mread
