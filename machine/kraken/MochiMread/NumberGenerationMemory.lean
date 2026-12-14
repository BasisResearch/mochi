import MochiMread.NumberGenerationEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
  {caller entered data : MachineData} {base stop : Int64} {payload : ByteArray} {digits : List UInt8}

/-- Every selected original caller byte survives the complete native digit-generation loop. -/
theorem NumberGenerated.callerMemory
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    ∀ address, callerOwned address → data.dmem.get? address=caller.dmem.get? address := by
  intro address member
  exact (generated.frame.memory address (resources.protectedGeneration address member)).trans
    (entry.callerMemory resources address member)

/-- Digit generation retains every byte of the pending output buffer. -/
theorem NumberGenerated.bufferByte
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data)
    (index : Nat) (bounded : index < 65536) :
    data.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=
      caller.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index) := by
  exact (generated.frame.memory _ (resources.bufferGeneration index bounded)).trans
    (entry.bufferByte resources index bounded)

/-- The full writable output mapping survives the complete scratch loop. -/
theorem NumberGenerated.bufferMapped
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    ∀ index, index < 65536 → ∃ byte,
      data.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some byte := by
  intro index bounded
  rw [generated.bufferByte resources entry index bounded]
  exact resources.bufferMapped index bounded

/-- The same pending ByteArray is represented before and after digit generation. -/
theorem NumberGenerated.bufferBytes
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    BytesAt data.dmem (base+2121488).toBitVec payload.toList := by
  intro index bounded
  have small : index < 65536 := by
    have capacity := resources.capacity
    simp only [Mochi.Impl.BA.length_toList] at bounded
    omega
  rw [generated.bufferByte resources entry index small]
  exact resources.bufferBytes index bounded

/-- Selected count-word ownership retains the exact native pending length. -/
theorem NumberGenerated.countWord
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    Mem.loadInt data.dmem (base+2121456).toBitVec 8=some (payload.size : Int) := by
  rw [loadInt_frame (base+2121456).toBitVec 8 generated.frame.memory resources.countGeneration]
  exact entry.countWord resources

/-- All eight saved RBX bytes survive every generated decimal digit. -/
theorem NumberGenerated.savedWord
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    ∃ saved : Int, Mem.loadInt data.dmem (numberSavedSlot caller) 8=some saved ∧
      BitVec.ofInt 64 saved=caller.regs.rbx.toBitVec := by
  rw [loadInt_frame (numberSavedSlot caller) 8 generated.frame.memory resources.savedGeneration]
  exact entry.savedWord

/-- Generation retains the complete original return address. -/
theorem NumberGenerated.returnWord
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    Mem.loadInt data.dmem caller.regs.rsp.toBitVec 8=some stop.toInt := by
  rw [loadInt_frame caller.regs.rsp.toBitVec 8 (generated.callerMemory resources entry) resources.returnOwned]
  exact resources.returnWord

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberGenerated.callerMemory
#print axioms Mochi.Machine.Mread.NumberGenerated.bufferByte
#print axioms Mochi.Machine.Mread.NumberGenerated.bufferMapped
#print axioms Mochi.Machine.Mread.NumberGenerated.bufferBytes
#print axioms Mochi.Machine.Mread.NumberGenerated.countWord
#print axioms Mochi.Machine.Mread.NumberGenerated.savedWord
#print axioms Mochi.Machine.Mread.NumberGenerated.returnWord
