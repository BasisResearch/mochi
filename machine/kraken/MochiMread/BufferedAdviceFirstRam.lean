import MochiMread.BufferedAdviceFirstFilled

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual first count store retains caller bytes, saved words, touched-counter bytes and the complete code quote. -/
theorem PutSliceAdvisedFirstFilled.stable_frame {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    ∀ address, PutSliceReturnOwned retained data base address →
      current.dmem.get? address=before.dmem.get? address := by
  intro address member
  rw [filled.memory]
  exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8 (65536#64).toInt
    (inputs.return_count_separate address member)).trans
      (filled.frame address (Or.inl (inputs.return_owned_subset address member)))

/-- Selected original caller RAM survives the actual first copy and count store. -/
theorem PutSliceAdvisedFirstFilled.original_frame {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
  intro address member
  exact (filled.stable_frame inputs address (Or.inl (Or.inl (Or.inl member)))).trans
    (filled.start.original_frame inputs address (inputs.retainedOwned address member))

/-- All four original PUSH words survive the first native copy and pending-count store. -/
theorem PutSliceAdvisedFirstFilled.saved_frame {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address member
  rw [filled.stable_frame inputs address (Or.inl (Or.inl (Or.inr member))),filled.start.memory]
  exact filled.start.entered.saved_frame inputs.counterSeparate address member

/-- The complete slice code quote remains loaded at the actual inline-flush entry. -/
theorem PutSliceAdvisedFirstFilled.code {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
  apply bytesAt_frame (filled.stable_frame inputs)
    (fun index bounded => Or.inr ⟨index,?_,rfl⟩)
    (bytesAt_frame (filled.start.original_frame inputs) inputs.codeOwned inputs.code)
  simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded

/-- The first native count store represents the full physical buffer exactly. -/
theorem PutSliceAdvisedFirstFilled.count_word {owned data entered before copied current base counter bytes pending}
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some 65536 := by
  rw [filled.memory]
  have loaded := load_stored_u64 copied.dmem (base+2119776).toBitVec (65536#64)
  change Mem.loadInt (Mem.storeInt copied.dmem (base+2119776).toBitVec 8 (65536#64).toInt)
    (base+2119776).toBitVec 8=some ((65536#64).toNat : Int) at loaded
  simpa only [show (65536#64).toNat=65536 by rfl,show ((65536 : Nat) : Int)=65536 by rfl] using loaded

/-- The actual first copy retains the counter selected by the completed maintenance path. -/
theorem PutSliceAdvisedFirstFilled.counter_word {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some (if (data.regs.rcx+counter).toNat≤262143 then ((data.regs.rcx+counter).toNat : Int) else 0) := by
  rw [loadInt_frame _ 8 (filled.stable_frame inputs)
    (fun index bounded => Or.inl (Or.inr ⟨index,bounded,rfl⟩)),filled.start.memory]
  exact filled.start.entered.counter

/-- The first native copy preserves the live caller fields required by the actual POP sequence. -/
theorem PutSliceAdvisedFirstFilled.caller_frame {owned data entered before copied current base counter bytes pending initial}
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial) :
    PutSlicePopFrame data current := by
  refine ⟨?_,?_,?_,?_⟩
  · exact filled.vectors.trans (filled.start.vectors.trans filled.start.entered.frame.vectors)
  · change current.regs.rsp=(putSlicePrologueData data).regs.rsp
    rw [filled.finalRegisters,filled.registers,filled.start.registers]
    exact filled.start.entered.frame.stack
  · change current.regs.r14=data.regs.r14
    rw [filled.finalRegisters,filled.registers,filled.start.registers]
    exact filled.start.entered.frame.r14
  · change current.regs.r15=data.regs.r15
    rw [filled.finalRegisters,filled.registers,filled.start.registers]
    exact filled.start.entered.frame.r15

/-- The first native remaining-length subtraction leaves exactly the positive old uncopied suffix. -/
theorem PutSliceAdvisedFirstFilled.remaining_length {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    current.regs.r9.toNat=data.regs.rcx.toNat-(65536-pending.size) ∧ 0<current.regs.r9.toNat := by
  have remainder := put_slice_filling_remainder (UInt64.ofNat pending.size) data.regs.rcx
    (by rw [inputs.pending_word]; exact short)
    (by rw [inputs.pending_word]; exact overflow)
  simp only [inputs.pending_word] at remainder
  rw [filled.finalRegisters,filled.registers,filled.start.registers]
  change (entered.regs.r9-UInt64.ofNat (65536-pending.size)).toNat=data.regs.rcx.toNat-(65536-pending.size) ∧
    0<(entered.regs.r9-UInt64.ofNat (65536-pending.size)).toNat
  have length := filled.start.entered.length
  change entered.regs.r9=data.regs.rcx at length
  rw [length]
  exact remainder

end Mochi.Machine.Mread
