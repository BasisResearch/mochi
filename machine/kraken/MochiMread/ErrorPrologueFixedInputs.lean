import MochiMread.ErrorFixed

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Initial physical RAM with the prologue's register projection derives its actual post-save resources. -/
theorem die3_prologue_fixed_inputs (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8)
    (inputs : ErrorFixedInputs owned {data with regs := (die3PrologueData data).regs} base payload text)
    (separate : ∀ p, ErrorBufferOwned owned base p → ∀ offset : Nat, offset ∈ [8,16,24] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i)
    (countSeparate : ∀ i, i<8 → ∀ offset : Nat, offset ∈ [8,16,24] → ∀ j, j<8 →
      (base+2121056).toBitVec+BitVec.ofNat 64 i≠
        data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (memory : current.dmem=(die3PrologueData data).dmem)
    (registers : current.regs=(die3PrologueData data).regs) :
    ErrorFixedInputs owned current base payload text := by
  have frame : ∀ p, ErrorBufferOwned owned base p → current.dmem.get? p=data.dmem.get? p := by
    rw [memory]
    exact die3_prologue_memory_frame (ErrorBufferOwned owned base) data separate
  have kept : ∀ p, owned p → current.dmem.get? p=data.dmem.get? p :=
    fun p member => frame p (Or.inl member)
  have flush : ErrorFlushInputs (ErrorBufferOwned owned base) current base payload := by
    refine ⟨bytesAt_frame kept inputs.codeOwned inputs.flush.code,
      bytesAt_frame frame inputs.flush.helperOwned inputs.flush.helper,
      bytesAt_frame frame inputs.flush.payloadOwned inputs.flush.payloadRead,
      inputs.flush.limit,inputs.flush.helperOwned,inputs.flush.payloadOwned,?_,?_,?_,
      inputs.flush.countDisjoint,?_,inputs.flush.returnNonnegative,inputs.flush.outside,inputs.flush.admission⟩
    · have countFrame : ∀ p,
          (∃ i : Nat, i<8 ∧ p=(base+2121056).toBitVec+BitVec.ofNat 64 i) →
          current.dmem.get? p=data.dmem.get? p := by
        rw [memory]
        apply die3_prologue_memory_frame
        rintro p ⟨i,iBound,rfl⟩ offset member j jBound
        exact countSeparate i iBound offset member j jBound
      rw [loadInt_frame _ 8 countFrame (fun i bounded => ⟨i,bounded,rfl⟩)]
      exact inputs.flush.countWord
    · obtain ⟨old,slot⟩ := inputs.flush.slot
      change Mem.loadInt data.dmem ((die3PrologueData data).regs.rsp.toBitVec-8#64) 8=some old at slot
      rw [die3_prologue_call_address] at slot
      refine ⟨old,?_⟩
      rw [memory,registers]
      exact die3_prologue_call_slot data old slot
    · simpa only [registers] using inputs.flush.callSeparate
    · simpa only [registers] using inputs.flush.countStackDisjoint
  refine ⟨flush,inputs.codeOwned,bytesAt_frame kept inputs.stringHelperOwned inputs.stringHelper,
    inputs.stringHelperOwned,?_,?_,?_,inputs.bufferDisjoint,inputs.stringReturnNonnegative,
    inputs.stringOutside,inputs.stringAdmission,bytesAt_frame kept inputs.byteHelperOwned inputs.byteHelper,
    inputs.byteHelperOwned,inputs.nonzero,inputs.short,?_,?_,inputs.byteReturnNonnegative,
    inputs.byteOutside,inputs.writeAdmission⟩
  · rw [registers]
    exact bytesAt_frame kept inputs.sourceOwned inputs.source
  · simpa only [registers] using inputs.sourceOwned
  · intro i bounded
    obtain ⟨byte,mapped⟩ := inputs.mapped i bounded
    exact ⟨byte,(frame _ (Or.inr ⟨i,bounded,rfl⟩)).trans mapped⟩
  · simpa only [registers] using inputs.second
  · simpa only [registers] using inputs.third

end Mochi.Machine.Mread
