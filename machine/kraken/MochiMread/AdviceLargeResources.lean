import MochiMread.AdviceLargeInputs
import MochiMread.WidePutSliceLargeStart

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The completed maintenance path retains the exact immutable selected source at its derived pointer. -/
theorem PutSliceDispatchComplete.large_source_bytes {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter) :
    BytesAt final.cpu.data.dmem final.cpu.data.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  have original : BytesAt final.cpu.data.dmem data.regs.rdi.toBitVec bytes.toList :=
    completed.bytes_preserved owned data.regs.rdi.toBitVec bytes inputs.source inputs.sourceOwned
      inputs.separate inputs.counterDisjoint
  have selected := put_slice_source_bytes final.cpu.data.dmem data.regs.rdi.toBitVec bytes
    data.regs.rdx.toNat data.regs.rcx.toNat original inputs.lengthAdmitted inputs.offsetAdmitted
  have offset : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  simpa only [completed.source,UInt64.toBitVec_add,offset] using selected

/-- Original physical resources survive maintenance and supply the established complete direct body. -/
theorem PutSliceDispatchComplete.large_body_resources {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (admission : ∀ state : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[707,729,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨state,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    PutSliceWideLargeBodyResources final.cpu.data base pending
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)) := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  have code : BytesAt final.cpu.data.dmem base.toBitVec readerPutSliceBytes :=
    completed.code_preserved owned inputs.code inputs.codeOwned inputs.separate
  have pendingRead : BytesAt final.cpu.data.dmem (base+2119808).toBitVec pending.toList := by
    intro index inside
    have bounded : index<65536 := by
      have pendingBound := inputs.pendingBound
      have inPending : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
      omega
    exact (completed.buffer_frame inputs.bufferSeparate index bounded).trans (inputs.prefixBytes index inside)
  refine ⟨⟨code,pendingRead,inputs.pendingBound,?_⟩,?_,completed.large_source_bytes inputs,?_,?_,?_,?_,?_⟩
  · intro state output offset listed
    apply admission state output offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega
  · rw [loadInt_frame _ 8 (completed.original_frame owned inputs.separate inputs.counterDisjoint) inputs.countOwned]
    exact inputs.countWord
  · intro index inside slot within
    have oldLength := inputs.lengthAdmitted
    have oldOffset := inputs.offsetAdmitted
    have selectedBound : index<data.regs.rcx.toNat := by
      change index<selected.size at inside
      simpa only [selectedSize] using inside
    have originalBound : data.regs.rdx.toNat+index<bytes.size := by omega
    have separation := separate (data.regs.rdx.toNat+index) originalBound slot within
    have offsetBits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
    simpa only [completed.source,UInt64.toBitVec_add,offsetBits,BitVec.ofNat_add,BitVec.add_assoc] using separation
  · change selected.size≤262143
    rw [selectedSize]
    exact inputs.small
  · change 0<selected.size
    rw [selectedSize]
    exact inputs.nonempty
  · rw [completed.length]
    exact selectedSize.symm
  · intro state output offset listed
    apply admission state output offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega

end Mochi.Machine.Mread
