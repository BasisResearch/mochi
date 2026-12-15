import MochiMread.PutSliceBufferedFirstFilled

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual first count store retains caller bytes, saved words, touched-counter bytes and the complete code quote. -/
theorem PutSliceFirstFilled.stable_frame {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    ∀ address, PutSliceReturnOwned retained data base address →
      current.dmem.get? address=before.dmem.get? address := by
  intro address member
  rw [filled.memory]
  exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8 (65536#64).toInt
    (inputs.return_count_separate address member)).trans
      (filled.frame address (Or.inl (inputs.return_owned_subset address member)))

/-- Selected original caller RAM survives the actual first copy and count store. -/
theorem PutSliceFirstFilled.original_frame {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
  intro address member
  exact (filled.stable_frame inputs address (Or.inl (Or.inl (Or.inl member)))).trans
    (filled.start.original_frame inputs address (inputs.retainedOwned address member))

/-- All four original PUSH words survive the first native copy and pending-count store. -/
theorem PutSliceFirstFilled.saved_frame {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address member
  rw [filled.stable_frame inputs address (Or.inl (Or.inl (Or.inr member))),filled.start.memory]
  exact filled.start.entered.buffered_saved_frame inputs address member

/-- The complete slice code quote remains loaded at the actual inline-flush entry. -/
theorem PutSliceFirstFilled.code {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
  apply bytesAt_frame (filled.stable_frame inputs)
    (fun index bounded => Or.inr ⟨index,?_,rfl⟩)
    (bytesAt_frame (filled.start.original_frame inputs) inputs.codeOwned inputs.code)
  simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded

/-- The first native count store represents the full physical buffer exactly. -/
theorem PutSliceFirstFilled.count_word {owned data entered before copied current base counter bytes pending}
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some 65536 := by
  rw [filled.memory]
  have loaded := load_stored_u64 copied.dmem (base+2119776).toBitVec (65536#64)
  change Mem.loadInt (Mem.storeInt copied.dmem (base+2119776).toBitVec 8 (65536#64).toInt)
    (base+2119776).toBitVec 8=some ((65536#64).toNat : Int) at loaded
  simpa only [show (65536#64).toNat=65536 by rfl,show ((65536 : Nat) : Int)=65536 by rfl] using loaded

/-- The original nonwrapping touched-counter invariant survives every first-copy byte and count store. -/
theorem PutSliceFirstFilled.counter_word {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some (counter.toNat+data.regs.rcx.toNat : Int) := by
  rw [loadInt_frame _ 8 (filled.stable_frame inputs)
    (fun index bounded => Or.inl (Or.inr ⟨index,bounded,rfl⟩)),filled.start.memory,filled.start.entered.memory]
  have loaded := load_stored_u64 (putSlicePrologueData data).dmem (base+2119552).toBitVec
    (data.regs.rcx+counter).toBitVec
  change Mem.loadInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
    (data.regs.rcx+counter).toBitVec.toInt) (base+2119552).toBitVec 8=
      some ((data.regs.rcx+counter).toNat : Int) at loaded
  simpa only [inputs.counter_sum.1,Int.natCast_add] using loaded

/-- The actual first copy and source advance retain the complete native saved-caller register frame. -/
theorem PutSliceFirstFilled.caller_frame {owned data entered before copied current base counter bytes pending}
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending) :
    WordFrame {putSlicePrologueData data with dmem := current.dmem} current := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (filled.vectors.trans (filled.start.vectors.trans filled.start.entered.vectors)).trans
      (put_slice_prologue_vectors data).symm
  all_goals rw [filled.finalRegisters,filled.registers,filled.start.registers,filled.start.entered.registers]

/-- The first native remaining-length subtraction leaves exactly the positive old uncopied suffix. -/
theorem PutSliceFirstFilled.remaining_length {retained owned data entered before copied current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceFirstFilled owned data entered before copied current base counter bytes pending)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    current.regs.r9.toNat=data.regs.rcx.toNat-(65536-pending.size) ∧ 0<current.regs.r9.toNat := by
  have remainder := put_slice_filling_remainder (UInt64.ofNat pending.size) data.regs.rcx
    (by rw [inputs.pending_word.1]; exact short)
    (by rw [inputs.pending_word.1]; exact overflow)
  simp only [inputs.pending_word.1] at remainder
  simpa only [filled.finalRegisters,filled.start.registers,filled.start.entered.registers] using remainder

end Mochi.Machine.Mread
