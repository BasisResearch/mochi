import MochiMread.NumberEntryWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
  {caller data : MachineData} {base stop : Int64} {payload : ByteArray}

/-- The real saved-word store retains each selected original caller byte. -/
theorem NumberEntered.callerMemory
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) :
    ∀ address, callerOwned address → data.dmem.get? address=caller.dmem.get? address := by
  intro address member
  rw [entered.memory]
  exact Mem.get?_storeInt_of_ne _ _ address 8 _ (resources.protectedSaveDisjoint address member)

/-- The save slot is separated from every future digit slot by the generation permissions. -/
theorem NumberEntered.scratchMapped
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) :
    ∀ index, index < 20 → ∃ byte, data.dmem.get? (numberScratch caller+BitVec.ofNat 64 index)=some byte := by
  intro index bounded
  rw [entered.memory,Mem.get?_storeInt_of_ne _ _ _ 8 _ (by
    intro slot small
    exact (resources.generationSeparate _ (resources.savedGeneration slot small) index bounded).symm)]
  exact resources.scratchMapped index bounded

/-- Every pending-buffer byte retains its initial value across the actual stack save. -/
theorem NumberEntered.bufferByte
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) (index : Nat) (bounded : index < 65536) :
    data.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=
      caller.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index) := by
  rw [entered.memory]
  apply Mem.get?_storeInt_of_ne
  intro slot small
  exact (resources.outputByteDisjoint _ (resources.savedOutput slot small) index bounded).symm

/-- The native entry leaves the complete output mapping available to the later write loops. -/
theorem NumberEntered.bufferMapped
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) :
    ∀ index, index < 65536 → ∃ byte,
      data.dmem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some byte := by
  intro index bounded
  rw [entered.bufferByte resources index bounded]
  exact resources.bufferMapped index bounded

/-- The exact initial pending ByteArray remains represented after the native entry. -/
theorem NumberEntered.bufferBytes
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) : BytesAt data.dmem (base+2121488).toBitVec payload.toList := by
  intro index bounded
  have small : index < 65536 := by
    have capacity := resources.capacity
    simp only [Mochi.Impl.BA.length_toList] at bounded
    omega
  rw [entered.bufferByte resources index small]
  exact resources.bufferBytes index bounded

/-- All eight count bytes retain their complete original pending-length word. -/
theorem NumberEntered.countWord
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entered : NumberEntered caller data) :
    Mem.loadInt data.dmem (base+2121456).toBitVec 8=some (payload.size : Int) := by
  have same : Mem.loadInt data.dmem (base+2121456).toBitVec 8=
      Mem.loadInt caller.dmem (base+2121456).toBitVec 8 := by
    apply Mem.loadInt_congr
    intro index bounded
    rw [entered.memory]
    apply Mem.get?_storeInt_of_ne
    intro slot small
    exact (resources.outputCountDisjoint _ (resources.savedOutput slot small) index bounded).symm
  rw [same]
  exact resources.countWord

/-- The exact saved native word reconstructs the caller's original RBX bits. -/
theorem NumberEntered.savedWord (entered : NumberEntered caller data) :
    ∃ saved : Int, Mem.loadInt data.dmem (numberSavedSlot caller) 8=some saved ∧
      BitVec.ofInt 64 saved=caller.regs.rbx.toBitVec := by
  rw [entered.memory]
  exact stored_word caller.dmem (numberSavedSlot caller) caller.regs.rbx.toBitVec

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberEntered.callerMemory
#print axioms Mochi.Machine.Mread.NumberEntered.scratchMapped
#print axioms Mochi.Machine.Mread.NumberEntered.bufferByte
#print axioms Mochi.Machine.Mread.NumberEntered.bufferMapped
#print axioms Mochi.Machine.Mread.NumberEntered.bufferBytes
#print axioms Mochi.Machine.Mread.NumberEntered.countWord
#print axioms Mochi.Machine.Mread.NumberEntered.savedWord
