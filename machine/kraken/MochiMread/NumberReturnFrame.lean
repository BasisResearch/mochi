import MochiMread.NumberReturnResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The physical saved word and actual POP/RET register update restore the complete original caller frame. -/
theorem put_number_return_frame
    {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
    {caller entered before outputCaller current after : MachineData} {base stop : Int64}
    {initialPayload payload : ByteArray} {text : List UInt8}
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (input : NumberBufferInput outputOwned outputCaller base [] payload current)
    (saved : Int) (savedBits : BitVec.ofInt 64 saved=caller.regs.rbx.toBitVec)
    (memory : after.dmem=current.dmem) (vectors : after.zmms=current.zmms)
    (registers : after.regs=
      {current.regs with rsp := current.regs.rsp+16,rbx := UInt64.ofBitVec (BitVec.ofInt 64 saved)}) :
    (∃ value, ByteReturn callerOwned caller value ⟨after,stop⟩) ∧ after.zmms=caller.zmms := by
  refine ⟨⟨after.regs.rax.toUInt8,⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,?_⟩
  · intro address member
    rw [memory]
    exact input.callerMemory resources entry generated started address member
  · simp only [registers]
    rw [input.originalStack resources entry generated started]
    have stack : (caller.regs.rsp-8)+16=caller.regs.rsp+8 := by
      rw [show (16 : UInt64)=8+8 by decide,←UInt64.add_assoc,UInt64.sub_add_cancel]
    rw [stack]
    simp only [UInt64.toBitVec_add,show (8 : UInt64).toBitVec=8#64 by rfl]
    exact congrArg (fun value : BitVec 64 => caller.regs.rsp.toBitVec+value) (by decide)
  · simp only [registers,savedBits]
  · simp only [registers]
    have retained := input.frame.registers.rbp
    simp only [started.registers] at retained
    exact retained.trans (generated.frame.registers.rbp.trans (by simp only [entry.registers]))
  · simp only [registers]
    have retained := input.frame.registers.r12
    simp only [started.registers] at retained
    exact retained.trans (generated.frame.registers.r12.trans (by simp only [entry.registers]))
  · simp only [registers]
    have retained := input.frame.registers.r13
    simp only [started.registers] at retained
    exact retained.trans (generated.frame.registers.r13.trans (by simp only [entry.registers]))
  · simp only [registers]
    have retained := input.frame.registers.r14
    simp only [started.registers] at retained
    exact retained.trans (generated.frame.registers.r14.trans (by simp only [entry.registers]))
  · simp only [registers]
    have retained := input.frame.registers.r15
    simp only [started.registers] at retained
    exact retained.trans (generated.frame.registers.r15.trans (by simp only [entry.registers]))
  · exact vectors.trans (input.frame.registers.vectors.trans
      (started.vectors.trans (generated.frame.registers.vectors.trans entry.vectors)))

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_return_frame
