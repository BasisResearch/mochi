import MochiMread.NumberOutputPointers

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
  {caller entered before after : MachineData} {base stop : Int64} {payload : ByteArray} {text : List UInt8}

/-- Initial native permissions derive the complete output-loop code, separation and kernel resources. -/
theorem NumberOutputStarted.outputResources
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before after base payload.size.toUInt64) :
    NumberOutputResources outputOwned after base := by
  refine ⟨?_,?_,resources.outputByteDisjoint,resources.outputCountDisjoint,resources.admission⟩
  · rw [started.memory]
    exact bytesAt_frame (generated.callerMemory resources entry) resources.codeOwned resources.code
  · intro index bounded
    exact resources.protectedOutput _ (resources.codeOwned index bounded)

/-- The real entry, complete scratch loop and output setup derive every native buffered-output invariant. -/
theorem NumberOutputStarted.outputInput
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before after base payload.size.toUInt64) :
    NumberBufferInput outputOwned after base text payload after := by
  have bounded : text.length ≤ 20 := by simpa only [List.length_reverse] using generated.bounded
  refine {
    toNumberBufferCore := {
      frame := StringFrame.refl outputOwned after
      mapped := ?_
      bufferRegister := ?_
      source := ?_
      sourceOwned := started.sourceOwned resources entry generated
      position := started.sourcePosition resources entry generated
      sentinel := rfl
      bounded := bounded
    }
    bufferBytes := ?_
    countWord := ?_
    countRegister := ?_
    capacity := resources.capacity
  }
  · rw [started.memory]
    exact generated.bufferMapped resources entry
  · simp only [started.registers]
  · rw [started.sourcePointer resources entry generated,started.memory]
    exact number_reverse_source before.dmem (numberScratch caller) text bounded generated.bytes
  · rw [started.memory]
    exact generated.bufferBytes resources entry
  · rw [started.memory]
    exact generated.countWord resources entry
  · simpa only [started.registers] using number_pending_word payload resources.capacity

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberOutputStarted.outputResources
#print axioms Mochi.Machine.Mread.NumberOutputStarted.outputInput
