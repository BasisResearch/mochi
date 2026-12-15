import MochiMread.BufferedAdviceTail
import MochiMread.BufferedAdviceCopyResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The original full-buffer call establishes every physical premise of the shared final-copy and return theorem. -/
theorem PutSliceAdvisedFullCopyReady.tail_inputs {retained owned data entered before current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial) :
    AdvisedBufferedSliceTailInputs retained (PutSliceCopyOwned owned data base) data current base stop
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have selectedBound : selected.size≤65536 := by
    rw [selectedSize]
    have small := inputs.small
    omega
  refine
    { code := bytesAt_frame (ready.original_frame inputs) inputs.codeOwned inputs.code
      codeOwned := fun index bounded => Or.inl (Or.inl (inputs.codeOwned index bounded))
      source := ready.source_bytes inputs
      sourceOwned := ?_
      countOwned := fun index bounded => Or.inl (Or.inl (inputs.countOwned index bounded))
      stableOwned := inputs.return_owned_subset
      copySeparate := ?_
      countSeparate := inputs.return_count_separate
      original := fun address member => ready.original_frame inputs address (inputs.retainedOwned address member)
      saved := ready.saved_frame inputs
      caller := ready.pop_frame
      count := ⟨(pending.size : Int),ready.count_word inputs⟩
      counterWord := ?_
      buffer := ?_
      sizeEq := ready.selected_size inputs
      allCopied := ready.chunk.symm
      empty := ready.empty
      positive := ?_
      bounded := selectedBound
      writable := ?_
      stackOwned := inputs.stackOwned
      returnWord := inputs.returnWord
      outside := inputs.outside }
  · intro index bounded
    exact Or.inl (Or.inl (ready.source_owned inputs index
      (by simpa only [ready.selected_size inputs] using bounded)))
  · intro address member index bounded
    change index<selected.size at bounded
    exact inputs.copy_disjoint address member index (by omega)
  · exact (ready.counter_word inputs).trans (by split <;> rfl)
  · rw [ready.r10,ready.start.registers]
  · rw [selectedSize]
    exact inputs.nonempty
  · intro index bounded
    change index<selected.size at bounded
    exact ready.buffer_writable inputs index (by omega)

/-- The actual post-flush byte loop, count store, four POPs and RET realize the complete original full-buffer call. -/
theorem PutSliceAdvisedFullCopyReady.complete_exec {retained owned data entered before current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial) :
    runsWith (optionalCpuEngine errorCpu) stop
      (BufferedSliceReturn retained data base
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0))
      (12+5*(bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      ⟨current,base+304⟩ := by
  exact (ready.tail_inputs inputs).complete_exec

end Mochi.Machine.Mread
