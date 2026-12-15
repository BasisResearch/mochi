import MochiMread.PutSliceLargeSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- Twenty actual entry instructions derive the large-body checkpoint from original RAM. -/
theorem PutSliceLargeInputs.body_entry_exec {retained owned data base stop bytes pending counter}
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter) :
    runsWith (optionalCpuEngine errorCpu) (base+664)
      (fun state => PutSliceSmallEntered data base counter state.data) 20 ⟨data,base⟩ := by
  apply put_slice_small_entry_exec (PutSlicePreOwned owned base) data base (base+664) counter 2
    (fun state => PutSliceSmallEntered data base counter state.data) inputs.code
    (fun index bounded => Or.inl (inputs.codeOwned index bounded))
    (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩)) inputs.pre_separate inputs.slots
    (by
      intro offset member
      apply relative_pc_ne base offset 664 (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega) (by decide) (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)) inputs.counterWord
    (by simpa only [←inputs.sizeEq] using inputs.lengthAdmitted)
    (by simpa only [←inputs.sizeEq] using inputs.offsetAdmitted)
    inputs.small inputs.counter_sum.2
  intro entered memory vectors registers
  have checkpoint : PutSliceSmallEntered data base counter entered := ⟨memory,vectors,registers⟩
  have code : BytesAt entered.dmem base.toBitVec readerPutSliceBytes :=
    bytesAt_frame (checkpoint.large_original_frame inputs) inputs.codeOwned inputs.code
  apply put_slice_large_length_exec (optionalCpuEngine errorCpu) error_scalar_executor
    entered base (base+664) 0 (fun state => PutSliceSmallEntered data base counter state.data) code
    ⟨relative_pc_ne base 235 664 (by decide) (by decide) (by decide),
     relative_pc_ne base 242 664 (by decide) (by decide) (by decide)⟩
    (by simpa only [registers] using inputs.large)
  intro current currentMemory currentVectors currentRegisters
  exact runsWith_stop _ _ _ 0 _ rfl
    ⟨currentMemory.trans memory,currentVectors.trans vectors,currentRegisters.trans registers⟩

end Mochi.Machine.Mread
