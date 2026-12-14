import MochiMread.ErrorCountCompleteWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The complete handler input bundle depends only on its selected original RAM and register words. -/
theorem ErrorInitialFixedInputs.argumentFrame (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8)
    (inputs : ErrorInitialFixedInputs owned data base payload text)
    (frame : ∀ p, ErrorInitialRead owned data base p → current.dmem.get? p=data.dmem.get? p)
    (stack : current.regs.rsp=data.regs.rsp)
    (argument : current.regs.rdi=data.regs.rdi)
    (second : current.regs.rsi=data.regs.rsi) (third : current.regs.rdx=data.regs.rdx) :
    ErrorInitialFixedInputs owned current base payload text := by
  have bufferFrame : ∀ p, ErrorBufferOwned owned base p → current.dmem.get? p=data.dmem.get? p :=
    fun p member => frame p (Or.inl member)
  have kept : ∀ p, owned p → current.dmem.get? p=data.dmem.get? p :=
    fun p member => bufferFrame p (Or.inl member)
  have countFrame : Mem.loadInt current.dmem (base+2121056).toBitVec 8=
      Mem.loadInt data.dmem (base+2121056).toBitVec 8 := by
    apply Mem.loadInt_congr
    intro i bounded
    exact frame _ (Or.inr (Or.inl ⟨i,bounded,rfl⟩))
  have flush : ErrorFlushInputs (ErrorBufferOwned owned base)
      {current with regs := (die3PrologueData current).regs} base payload := by
    refine ⟨bytesAt_frame kept inputs.physical.codeOwned inputs.physical.flush.code,
      bytesAt_frame bufferFrame inputs.physical.flush.helperOwned inputs.physical.flush.helper,
      bytesAt_frame bufferFrame inputs.physical.flush.payloadOwned inputs.physical.flush.payloadRead,
      inputs.physical.flush.limit,inputs.physical.flush.helperOwned,inputs.physical.flush.payloadOwned,
      ?_,?_,?_,inputs.physical.flush.countDisjoint,?_,inputs.physical.flush.returnNonnegative,
      inputs.physical.flush.outside,inputs.physical.flush.admission⟩
    · rw [countFrame]
      exact inputs.physical.flush.countWord
    · obtain ⟨old,slot⟩ := inputs.physical.flush.slot
      change Mem.loadInt data.dmem ((die3PrologueData data).regs.rsp.toBitVec-8#64) 8=some old at slot
      rw [die3_prologue_call_address] at slot
      refine ⟨old,?_⟩
      change Mem.loadInt current.dmem ((die3PrologueData current).regs.rsp.toBitVec-8#64) 8=some old
      rw [die3_prologue_call_address,stack,
        error_initial_stack_frame owned data current base 32 (by decide) frame]
      exact slot
    · simpa only [die3_prologue_registers,stack,argument,second,third] using inputs.physical.flush.callSeparate
    · simpa only [die3_prologue_registers,stack,argument,second,third] using inputs.physical.flush.countStackDisjoint
  have physical : ErrorFixedInputs owned {current with regs := (die3PrologueData current).regs}
      base payload text := by
    refine ⟨flush,inputs.physical.codeOwned,
      bytesAt_frame kept inputs.physical.stringHelperOwned inputs.physical.stringHelper,
      inputs.physical.stringHelperOwned,?_,?_,?_,inputs.physical.bufferDisjoint,
      inputs.physical.stringReturnNonnegative,inputs.physical.stringOutside,inputs.physical.stringAdmission,
      bytesAt_frame kept inputs.physical.byteHelperOwned inputs.physical.byteHelper,
      inputs.physical.byteHelperOwned,inputs.physical.nonzero,inputs.physical.short,?_,?_,
      inputs.physical.byteReturnNonnegative,inputs.physical.byteOutside,inputs.physical.writeAdmission⟩
    · simpa only [die3_prologue_registers,stack,argument,second,third] using
        bytesAt_frame kept inputs.physical.sourceOwned inputs.physical.source
    · simpa only [die3_prologue_registers,stack,argument,second,third] using inputs.physical.sourceOwned
    · intro i bounded
      obtain ⟨byte,mapped⟩ := inputs.physical.mapped i bounded
      exact ⟨byte,(bufferFrame _ (Or.inr ⟨i,bounded,rfl⟩)).trans mapped⟩
    · simpa only [die3_prologue_registers,stack,argument,second,third] using inputs.physical.second
    · simpa only [die3_prologue_registers,stack,argument,second,third] using inputs.physical.third
  refine ⟨physical,?_,?_,?_⟩
  · simpa only [stack] using inputs.separate
  · simpa only [stack] using inputs.countSeparate
  · intro offset member
    obtain ⟨old,slot⟩ := inputs.slots offset member
    refine ⟨old,?_⟩
    rw [stack,error_initial_stack_frame owned data current base offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) frame]
    exact slot

end Mochi.Machine.Mread
