import MochiMread.NumberEntryMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
  {caller data : MachineData} {base stop : Int64} {payload : ByteArray}

/-- Initial native separation derives every stable code resource for the actual digit loop. -/
theorem NumberEntered.generationResources
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) :
    NumberGenResources generationOwned data base (numberScratch caller) := by
  refine ⟨bytesAt_frame (entered.callerMemory resources) resources.codeOwned resources.code,?_,resources.generationSeparate⟩
  intro index bounded
  exact resources.protectedGeneration _ (resources.codeOwned index bounded)

/-- The actual entry state satisfies the complete digit-generation invariant for the caller's native value. -/
theorem NumberEntered.generationInput
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) :
    NumberGenInput generationOwned data (numberScratch caller) [] caller.regs.rdi.toNat data := by
  refine ⟨StringFrame.refl generationOwned data,entered.scratchMapped resources,?_,?_,?_,?_,?_,?_⟩
  · intro index impossible
    simp at impossible
  · simp only [entered.registers]
  · simp only [entered.registers,List.length_nil]
    decide
  · simp only [entered.registers,List.length_nil,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero,
      numberScratch,numberSavedSlot,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl,
      show (32 : UInt64).toBitVec=32#64 by rfl]
  · simp only [entered.registers]
  · simpa only [List.length_nil,Nat.zero_add] using number_native_repr_size caller.regs.rdi

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberEntered.generationResources
#print axioms Mochi.Machine.Mread.NumberEntered.generationInput
