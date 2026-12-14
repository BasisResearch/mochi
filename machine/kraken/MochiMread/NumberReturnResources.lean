import MochiMread.NumberOutputEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
  {caller entered before outputCaller current : MachineData} {base stop : Int64}
  {initialPayload payload : ByteArray} {text : List UInt8}

/-- Numeric output retains the precise native stack pointer established by its real entry PUSH. -/
theorem NumberBufferInput.originalStack
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (input : NumberBufferInput outputOwned outputCaller base [] payload current) :
    current.regs.rsp=caller.regs.rsp-8 := by
  rw [input.frame.registers.stack,started.registers]
  exact generated.frame.registers.stack.trans (by simp only [entry.registers])

/-- All selected original caller RAM survives entry, generation, output setup and every buffered write. -/
theorem NumberBufferInput.callerMemory
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (input : NumberBufferInput outputOwned outputCaller base [] payload current) :
    ∀ address, callerOwned address → current.dmem.get? address=caller.dmem.get? address := by
  intro address member
  rw [input.frame.memory address (resources.protectedOutput address member),started.memory]
  exact generated.callerMemory resources entry address member

/-- The real POP reads exactly the original caller RBX word after every possible output retry. -/
theorem NumberBufferInput.savedWord
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (input : NumberBufferInput outputOwned outputCaller base [] payload current) :
    ∃ saved : Int, Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some saved ∧
      BitVec.ofInt 64 saved=caller.regs.rbx.toBitVec := by
  rw [input.originalStack resources entry generated started]
  have address : (caller.regs.rsp-8).toBitVec=numberSavedSlot caller := by
    simp only [numberSavedSlot,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
  rw [address,loadInt_frame (numberSavedSlot caller) 8 input.frame.memory resources.savedOutput,started.memory]
  exact generated.savedWord resources entry

/-- The actual RET loads the unchanged original return address from the next native stack word. -/
theorem NumberBufferInput.returnWord
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (input : NumberBufferInput outputOwned outputCaller base [] payload current) :
    Mem.loadInt current.dmem (current.regs.rsp+8).toBitVec 8=some stop.toInt := by
  rw [input.originalStack resources entry generated started,UInt64.sub_add_cancel]
  rw [loadInt_frame caller.regs.rsp.toBitVec 8 (input.callerMemory resources entry generated started) resources.returnOwned]
  exact resources.returnWord

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberBufferInput.originalStack
#print axioms Mochi.Machine.Mread.NumberBufferInput.callerMemory
#print axioms Mochi.Machine.Mread.NumberBufferInput.savedWord
#print axioms Mochi.Machine.Mread.NumberBufferInput.returnWord
