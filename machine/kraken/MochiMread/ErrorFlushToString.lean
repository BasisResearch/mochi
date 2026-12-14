import MochiMread.ErrorFixedResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A native flush return and the real pointer move derive every string/newline/write input. -/
theorem die3_flush_string_inputs (owned : BitVec 64 → Prop) (data flushed ready : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8)
    (inputs : ErrorFixedInputs owned data base payload text) (value : UInt8)
    (returned : ByteReturn (ErrorFlushOwned (ErrorBufferOwned owned base) data)
      (nearCallData data (base+20)) value ⟨flushed,base+20⟩)
    (vectors : flushed.zmms=data.zmms) (pointer : flushed.regs.r8=data.regs.r8)
    (count : Mem.loadInt flushed.dmem (base+2121056).toBitVec 8=some 0)
    (memory : ready.dmem=flushed.dmem)
    (registers : ready.regs={flushed.regs with rdi := flushed.regs.r8}) :
    ErrorStringWriteInputs owned ready base text ∧ ready.regs.rbp=data.regs.rbp := by
  have saved := error_call_return_frame (ErrorBufferOwned owned base) data (base+20) value
    ⟨flushed,base+20⟩ inputs.flush.callSeparate returned vectors
  have finalStack : ready.regs.rsp=data.regs.rsp := by
    simpa only [registers] using saved.registers.stack
  have argument : ready.regs.rdi=data.regs.r8 := by simpa only [registers] using pointer
  have frame : ∀ p, ErrorBufferOwned owned base p → ready.dmem.get? p=data.dmem.get? p := by
    rw [memory]
    exact saved.memory
  have kept : ∀ p, owned p → ready.dmem.get? p=data.dmem.get? p :=
    fun p member => frame p (Or.inl member)
  have slot := error_call_return_slot (ErrorBufferOwned owned base) data (base+20) value
    ⟨flushed,base+20⟩ returned
  have stringInputs : ErrorStringInputs owned ready base text := by
    refine ⟨bytesAt_frame kept inputs.codeOwned inputs.flush.code,
      bytesAt_frame kept inputs.stringHelperOwned inputs.stringHelper,?_,inputs.stringHelperOwned,?_,
      ?_,?_,?_,?_,?_,inputs.bufferDisjoint,?_,?_,inputs.stringReturnNonnegative,
      inputs.stringOutside,inputs.stringAdmission⟩
    · rw [argument]
      exact bytesAt_frame kept inputs.sourceOwned inputs.source
    · simpa only [argument] using inputs.sourceOwned
    · rw [memory]
      exact count
    · intro i bounded
      obtain ⟨byte,mapped⟩ := inputs.mapped i bounded
      exact ⟨byte,(frame _ (Or.inr ⟨i,bounded,rfl⟩)).trans mapped⟩
    · simpa only [memory,registers] using slot
    · intro p member i bounded
      rw [finalStack]
      exact inputs.flush.callSeparate p (Or.inl member) i bounded
    · intro p member i bounded
      exact inputs.flush.countDisjoint p (Or.inl member) i bounded
    · simpa only [finalStack] using inputs.flush.countStackDisjoint
    · intro i iBound j jBound
      rw [finalStack]
      exact Ne.symm (inputs.flush.callSeparate _ (Or.inr ⟨j,jBound,rfl⟩) i iBound)
  constructor
  · refine ⟨stringInputs,inputs.codeOwned,bytesAt_frame kept inputs.byteHelperOwned inputs.byteHelper,
      inputs.byteHelperOwned,inputs.nonzero,inputs.short,?_,?_,inputs.byteReturnNonnegative,
      inputs.byteOutside,inputs.writeAdmission⟩
    · have second : flushed.regs.r12=data.regs.r12 := saved.registers.r12
      simpa only [registers,second] using inputs.second
    · have third : flushed.regs.rbx=data.regs.rbx := saved.registers.rbx
      simpa only [registers,third] using inputs.third
  · have status : flushed.regs.rbp=data.regs.rbp := saved.registers.rbp
    simpa only [registers] using status

end Mochi.Machine.Mread
