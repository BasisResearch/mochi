import MochiMread.FittingAdviceCopied

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual four POPs and RET return the exact pending output and post-maintenance counter to the original caller. -/
theorem PutSliceSmallCopy.advised_epilogue_exec
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    runsWith (optionalCpuEngine errorCpu) stop
      (BufferedSliceReturn retained data base
        (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat))
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0))
      5 ⟨current,base+631⟩ := by
  have native := put_slice_advice_saved_return_exec retained data current base stop
    (copy.advised_original_frame completed inputs) (copy.advised_saved_frame completed inputs)
    (copy.advised_pop_frame completed) inputs.stackOwned inputs.returnWord (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega) (copy.advised_current_code completed inputs)
  have selectedSize : (bytes.extract data.regs.rdx.toNat
      (data.regs.rdx.toNat+data.regs.rcx.toNat)).size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  apply runsWith_post_mono (h := native)
  intro final returned
  refine ⟨returned.1,returned.2.2,?_,?_,?_⟩
  · rw [returned.2.1]
    simpa only [ByteArray.size_append,selectedSize,Int.natCast_add] using copy.advised_pending_count completed inputs
  · rw [returned.2.1]
    exact (copy.advised_counter_word completed inputs).trans (by split <;> rfl)
  · rw [returned.2.1]
    exact copy.advised_buffer_bytes completed inputs

end Mochi.Machine.Mread
