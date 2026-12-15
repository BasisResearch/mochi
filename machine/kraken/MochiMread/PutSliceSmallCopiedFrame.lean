import MochiMread.PutSliceSmallBodyCheckpoint

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The entire buffered native path retains every declared original caller byte. -/
theorem PutSliceSmallCopy.original_frame {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
  intro address member
  rw [copy.memory]
  have retained := Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8
    (enteredData.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt (inputs.countDisjoint address member)
  exact retained.trans ((copy.frame address (Or.inl (Or.inl (inputs.retainedOwned address member)))).trans
    (entered.original_frame inputs address (inputs.retainedOwned address member)))

/-- The real byte loop and final count store retain all four actual saved-register words. -/
theorem PutSliceSmallCopy.saved_frame {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address member
  rw [copy.memory]
  have retained := Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8
    (enteredData.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt (by
      intro index bounded
      exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ member
        (Or.inl (inputs.countOwned index bounded)))
  exact retained.trans ((copy.frame address (Or.inl (Or.inr member))).trans
    (entered.saved_frame inputs address member))

/-- Every native buffered instruction preserves the full saved caller-register and vector frame. -/
theorem PutSliceSmallCopy.caller_frame {owned data base bytes pending counter enteredData copied current}
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    WordFrame {putSlicePrologueData data with dmem := current.dmem} current := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (copy.vectors.trans entered.vectors).trans (put_slice_prologue_vectors data).symm
  all_goals rw [copy.finalRegisters,copy.registers,entered.registers]

/-- The native byte-loop index supplies the exact returned length value. -/
theorem PutSliceSmallCopy.return_value {owned data base bytes pending counter enteredData copied current}
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    current.regs.rax=data.regs.rcx := by
  rw [copy.finalRegisters,copy.registers,entered.registers]

end Mochi.Machine.Mread
