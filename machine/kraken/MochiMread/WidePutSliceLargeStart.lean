import MochiMread.WideOutputAgreement
import MochiMread.PutSliceLargeSource
import MochiMread.WidePutSliceLargeBodyWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Original input and separation premises discharge both actual large-body write resource bundles. -/
theorem PutSliceSmallEntered.wide_large_body_resources {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (admission : ∀ state : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨state,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    PutSliceWideLargeBodyResources current base pending
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)) := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes :=
    bytesAt_frame (entered.large_original_frame inputs) inputs.codeOwned inputs.code
  have pendingRead : BytesAt current.dmem (base+2119808).toBitVec pending.toList := by
    intro index bounded
    have small : index<65536 := by
      have count := inputs.pendingBound
      have inside : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using bounded
      omega
    exact (entered.large_buffer_frame inputs index small).trans (inputs.prefixBytes index bounded)
  have pointer : current.regs.r8=data.regs.rdi+data.regs.rdx := by rw [entered.registers]
  have length : current.regs.r9=data.regs.rcx := by rw [entered.registers]
  refine ⟨⟨code,pendingRead,inputs.pendingBound,?_⟩,?_,entered.large_source_bytes inputs,?_,?_,?_,?_,?_⟩
  · intro state output offset member
    apply admission state output offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · rw [loadInt_frame _ 8 (entered.large_original_frame inputs) inputs.countOwned]
    exact inputs.countWord
  · intro index bounded slot inside
    have oldLength := inputs.lengthAdmitted
    have oldOffset := inputs.offsetAdmitted
    have selectedBound : index<data.regs.rcx.toNat := by
      change index<selected.size at bounded
      simpa only [selectedSize] using bounded
    have originalBound : data.regs.rdx.toNat+index<bytes.size := by omega
    have separation := separate (data.regs.rdx.toNat+index) originalBound slot inside
    have offsetBits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
    simpa only [pointer,UInt64.toBitVec_add,offsetBits,BitVec.ofNat_add,BitVec.add_assoc] using separation
  · change selected.size≤262143
    rw [selectedSize]
    exact inputs.small
  · change 0<selected.size
    rw [selectedSize]
    exact inputs.nonempty
  · rw [length]
    exact selectedSize.symm
  · intro state output offset member
    apply admission state output offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega

end Mochi.Machine.Mread
