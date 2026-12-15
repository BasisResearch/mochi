import MochiMread.FittingAdviceInputs
import MochiMread.PutSliceSmallCopied

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Every fitting pending buffer has its exact native length word. -/
theorem PutSliceAdvisedFittingInputs.pending_word {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    (UInt64.ofNat pending.size).toNat=pending.size := by
  have bounded := inputs.pendingBound
  apply UInt64.toNat_ofNat_of_lt'
  change pending.size<2^64
  omega

/-- The original bounded counter and fitting length make the native sum nonwrapping. -/
theorem PutSliceAdvisedFittingInputs.counter_sum {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    (data.regs.rcx+counter).toNat=counter.toNat+data.regs.rcx.toNat := by
  have counterBound := inputs.counterInitialBound
  have lengthBound := inputs.small
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

/-- The actual source pointer retains ownership of every selected byte after maintenance. -/
theorem PutSliceDispatchComplete.fitting_source_owned
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    ∀ index, index<final.cpu.data.regs.r9.toNat → owned (final.cpu.data.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
  have offset : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  intro index inside
  have lengthBound := inputs.lengthAdmitted
  have offsetBound := inputs.offsetAdmitted
  have selectedBound : data.regs.rdx.toNat+index<bytes.size := by rw [completed.length] at inside; omega
  have member := inputs.sourceOwned (data.regs.rdx.toNat+index) selectedBound
  simpa only [completed.source,UInt64.toBitVec_add,offset,BitVec.ofNat_add,BitVec.add_assoc] using member

/-- Maintenance retains the exact immutable selected source used by the old slice action. -/
theorem PutSliceDispatchComplete.fitting_source_bytes
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    BytesAt final.cpu.data.dmem final.cpu.data.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  have original := completed.bytes_preserved owned data.regs.rdi.toBitVec bytes inputs.source inputs.sourceOwned
    inputs.separate inputs.counterDisjoint
  have selected := put_slice_source_bytes final.cpu.data.dmem data.regs.rdi.toBitVec bytes
    data.regs.rdx.toNat data.regs.rcx.toNat original inputs.lengthAdmitted inputs.offsetAdmitted
  have offset : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  simpa only [completed.source,UInt64.toBitVec_add,offset] using selected

/-- Every original pending byte survives the optional maintenance loop. -/
theorem PutSliceDispatchComplete.fitting_pending_bytes
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    BytesAt final.cpu.data.dmem (base+2119808).toBitVec pending.toList := by
  intro index inside
  have bounded : index<65536 := by
    have pendingBound := inputs.pendingBound
    have length : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
    omega
  exact (completed.buffer_frame inputs.bufferSeparate index bounded).trans (inputs.prefixBytes index inside)

/-- Copying the selected fitting run avoids original resources, every save slot and every touched-counter byte. -/
theorem PutSliceDispatchComplete.fitting_copy_disjoint
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceCopyOwned owned data base address → ∀ index, index<final.cpu.data.regs.r9.toNat →
      address≠(base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index := by
  intro address member index inside
  rw [completed.length] at inside
  have pendingBound := inputs.pendingBound
  have bufferBound : pending.size+index<65536 := by omega
  have position : (base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index=
      (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
    change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [position]
  rcases member with stableOrSaved | counterByte
  · rcases stableOrSaved with stable | saved
    · exact inputs.destinationDisjoint address stable index inside
    · exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ saved
        (Or.inr (Or.inl ⟨pending.size+index,bufferBound,rfl⟩))
  · obtain ⟨slot,within,rfl⟩ := counterByte
    exact (put_slice_counter_buffer_disjoint base (pending.size+index) slot bufferBound within).symm

end Mochi.Machine.Mread
