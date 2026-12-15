import MochiMread.FittingAdviceBody

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The completed fitting copy retains every selected original caller byte. -/
theorem PutSliceSmallCopy.advised_original_frame
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
  intro address member
  rw [copy.memory]
  exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8 _
    (inputs.countDisjoint address member)).trans
    ((copy.frame address (Or.inl (Or.inl (inputs.retainedOwned address member)))).trans
      (completed.original_frame owned inputs.separate inputs.counterDisjoint address (inputs.retainedOwned address member)))

/-- All four original save words survive the fitting copy and final count store. -/
theorem PutSliceSmallCopy.advised_saved_frame
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceSavedBytes data address → current.dmem.get? address=
      (putSlicePrologueData data).dmem.get? address := by
  intro address saved
  rw [copy.memory]
  exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8 _
    (fun slot within => put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate
      address ((base+2119776).toBitVec+BitVec.ofNat 64 slot) saved
      (Or.inl (inputs.countOwned slot within)))).trans
    ((copy.frame address (Or.inl (Or.inr saved))).trans
      (completed.saved_frame inputs.counterSeparate address saved))

/-- The fitting copy preserves the sufficient original pre-POP caller frame after maintenance. -/
theorem PutSliceSmallCopy.advised_pop_frame {owned data base bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered) :
    PutSlicePopFrame data current := by
  refine ⟨copy.vectors.trans completed.frame.vectors,?_,?_,?_⟩
  · calc
      current.regs.rsp=entered.cpu.data.regs.rsp := by rw [copy.finalRegisters,copy.registers]
      _=(putSlicePrologueData data).regs.rsp := completed.frame.stack
  · calc
      current.regs.r14=entered.cpu.data.regs.r14 := by rw [copy.finalRegisters,copy.registers]
      _=data.regs.r14 := completed.frame.r14
  · calc
      current.regs.r15=entered.cpu.data.regs.r15 := by rw [copy.finalRegisters,copy.registers]
      _=data.regs.r15 := completed.frame.r15

/-- The final native count word equals the old pending length plus the selected fitting length. -/
theorem PutSliceSmallCopy.advised_pending_count
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size+data.regs.rcx.toNat : Int) := by
  rw [copy.memory]
  have stored := load_stored_u64 copied.dmem (base+2119776).toBitVec
    (entered.cpu.data.regs.r9+UInt64.ofNat pending.size).toBitVec
  change Mem.loadInt (Mem.storeInt copied.dmem (base+2119776).toBitVec 8
    (entered.cpu.data.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt) (base+2119776).toBitVec 8=
      some ((entered.cpu.data.regs.r9+UInt64.ofNat pending.size).toNat : Int) at stored
  have sum : (entered.cpu.data.regs.r9+UInt64.ofNat pending.size).toNat=pending.size+data.regs.rcx.toNat := by
    rw [UInt64.toNat_add,completed.length,inputs.pending_word,Nat.mod_eq_of_lt (by
      have capacity := inputs.pendingBound
      omega)]
    omega
  simpa only [sum,Int.natCast_add] using stored

/-- Copy stores and the pending-count store retain the exact touched word chosen by maintenance. -/
theorem PutSliceSmallCopy.advised_counter_word
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some (if (data.regs.rcx+counter).toNat≤262143 then ((data.regs.rcx+counter).toNat : Int) else 0) := by
  have afterCount : Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      Mem.loadInt copied.dmem (base+2119552).toBitVec 8 := by
    rw [copy.memory]
    apply Mem.loadInt_congr
    intro index within
    apply Mem.get?_storeInt_of_ne
    intro slot inside
    exact (inputs.counterDisjoint ((base+2119776).toBitVec+BitVec.ofNat 64 slot)
      (inputs.countOwned slot inside) index within).symm
  rw [afterCount,loadInt_frame _ 8 copy.frame (fun index within => Or.inr ⟨index,within,rfl⟩)]
  exact completed.counter

/-- The physical pending bytes equal the original pending bytes followed by the unchanged selected slice. -/
theorem PutSliceSmallCopy.advised_buffer_bytes
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    BytesAt current.dmem (base+2119808).toBitVec
      (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size bytes data.regs.rdx.toNat data.regs.rcx.toNat inputs.lengthAdmitted inputs.offsetAdmitted
  have selectedBytes : BytesAt copied.dmem
      ((base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec) selected.toList := by
    apply put_slice_bytes_of_loads
    intro index inside
    apply copy.selected index
    simpa only [completed.length,Mochi.Impl.BA.length_toList,selectedSize] using inside
  have prefixFrame : ∀ address, owned address → copied.dmem.get? address=entered.cpu.data.dmem.get? address :=
    fun address member => copy.frame address (Or.inl (Or.inl member))
  have prefixBytes : BytesAt copied.dmem (base+2119808).toBitVec pending.toList :=
    bytesAt_frame prefixFrame
      (by simpa only [Mochi.Impl.BA.length_toList] using inputs.prefixOwned)
      (completed.fitting_pending_bytes inputs)
  have joined : BytesAt copied.dmem (base+2119808).toBitVec (pending.toList++selected.toList) := by
    apply put_slice_buffer_append copied.dmem (base+2119808).toBitVec pending.toList selected.toList prefixBytes
    simpa only [Mochi.Impl.BA.length_toList,
      show (UInt64.ofNat pending.size).toBitVec=BitVec.ofNat 64 pending.size by rfl] using selectedBytes
  have joinedBound : (pending.toList++selected.toList).length≤65536 := by
    simp only [List.length_append,Mochi.Impl.BA.length_toList,selectedSize]
    exact inputs.pendingBound
  rw [copy.memory]
  have stored := put_slice_count_store_buffer copied.dmem base
    (entered.cpu.data.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt
    (pending.toList++selected.toList) joinedBound joined
  simpa only [Mochi.Impl.BA.toList_append,selected] using stored

/-- Every exact code byte survives the fitting body and its pending-count store. -/
theorem PutSliceSmallCopy.advised_current_code
    {retained owned data base stop bytes pending counter world entered copied current}
    (copy : PutSliceSmallCopy owned data entered.cpu.data base bytes pending copied current)
    (completed : PutSliceDispatchComplete data base counter world entered)
    (inputs : PutSliceAdvisedFittingInputs retained owned data base stop bytes pending counter) :
    BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
  have before : BytesAt copied.dmem base.toBitVec readerPutSliceBytes :=
    bytesAt_frame (fun address member => copy.frame address (Or.inl (Or.inl member))) inputs.codeOwned
      (completed.code_preserved owned inputs.code inputs.codeOwned inputs.separate)
  rw [copy.memory]
  intro index inside
  exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec
    (base.toBitVec+BitVec.ofNat 64 index) 8 _
    (fun slot within => put_slice_count_code_disjoint base index slot
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using inside) within)).trans
    (before index inside)

end Mochi.Machine.Mread
