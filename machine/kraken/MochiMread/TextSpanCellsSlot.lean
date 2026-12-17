import MochiMread.SpanReads

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The two actual word calls retain a readable helper return slot alongside the existing selected-memory frame. -/
theorem text_span_cells_slot_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size firstOffset lastOffset firstValue lastValue : UInt64)
    (oldSlot oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (codeOwned : ∀ index, index<readerSpanBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → owned ((base+2115816).toBitVec+BitVec.ofNat 64 index))
    (firstReadOwned : ∀ index, index<8 → owned (data.regs.rdi.toBitVec+firstOffset.toBitVec+BitVec.ofNat 64 index))
    (lastReadOwned : ∀ index, index<8 → owned (data.regs.rdi.toBitVec+lastOffset.toBitVec+BitVec.ofNat 64 index))
    (slotDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (offsetDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.r9.toBitVec+BitVec.ofNat 64 index)
    (outputDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.r9.toBitVec+BitVec.ofNat 64 first≠data.regs.r8.toBitVec+BitVec.ofNat 64 last)
    (offsetSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.r9.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)
    (lengthSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.r8.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)
    (outside : ∀ pc : Nat, pc<189 → base+Int64.ofNat pc≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (long : 16≤size.toNat) (firstFits : firstOffset.toNat≤data.regs.r10.toNat)
    (lastFits : lastOffset.toNat+8≤size.toNat)
    (firstComputed : firstOffset=UInt64.ofBitVec
      ((data.regs.rdx.toBitVec+data.regs.rdx.toBitVec)*8#64+16#64))
    (lastComputed : lastOffset=UInt64.ofBitVec
      ((data.regs.rdx.toBitVec+data.regs.rdx.toBitVec)*8#64+24#64))
    (firstReadable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+firstOffset.toBitVec) 8=some (firstValue.toNat : Int))
    (lastReadable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+lastOffset.toBitVec) 8=some (lastValue.toNat : Int))
    (offsetWritable : Mem.loadInt data.dmem data.regs.r9.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some oldLength)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms →
      current.regs={data.regs with rdx := data.regs.rdx+data.regs.rdx,rsi := lastOffset,rax := lastValue} →
      Mem.loadInt current.dmem data.regs.r9.toBitVec 8=some (firstValue.toNat : Int) →
      Mem.loadInt current.dmem data.regs.r8.toBitVec 8=some oldLength →
      (∃ old, Mem.loadInt current.dmem (data.regs.rsp.toBitVec-8#64) 8=some old) →
      runsWith execute stop post fuel ⟨current,base+152⟩) :
    runsWith execute stop post (fuel+19) ⟨data,base+91⟩ := by
  let callOwned := fun address => owned address ∨
    (∃ index, index<8 ∧ address=data.regs.r9.toBitVec+BitVec.ofNat 64 index) ∨
    (∃ index, index<8 ∧ address=data.regs.r8.toBitVec+BitVec.ofNat 64 index)
  have callDisjoint : ∀ address, callOwned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index := by
    intro address member index bounded
    rcases member with kept | ⟨other,small,rfl⟩ | ⟨other,small,rfl⟩
    · exact slotDisjoint address kept index bounded
    · exact offsetSlotDisjoint other small index bounded
    · exact lengthSlotDisjoint other small index bounded
  refine span_first_read_exec execute executor callOwned data base stop firstOffset oldSlot (firstValue.toNat : Int)
    (fuel+11) post code helper (fun index bounded => Or.inl (helperOwned index bounded))
    (fun index bounded => Or.inl (firstReadOwned index bounded)) callDisjoint
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
    helperOutside firstComputed firstFits firstReadable slot ?_
  intro readData readMemory readVectors readRegisters
  have firstNative : UInt64.ofBitVec (BitVec.ofInt 64 (firstValue.toNat : Int))=firstValue := by simp
  simp only [firstNative] at readRegisters
  have firstFrame : ∀ address, callOwned address → readData.dmem.get? address=data.dmem.get? address := by
    rw [readMemory]
    exact nearCallData_memory callOwned data (base+114) callDisjoint
  have readCode := bytesAt_frame firstFrame (fun index bounded => Or.inl (codeOwned index bounded)) code
  have writable : Mem.loadInt readData.dmem readData.regs.r9.toBitVec 8=some oldOffset := by
    rw [readRegisters,loadInt_frame _ 8 firstFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact offsetWritable
  let written := Mem.storeInt readData.dmem data.regs.r9.toBitVec 8 firstValue.toBitVec.toInt
  let storeOwned := fun address => owned address ∨
    (∃ index, index<8 ∧ address=data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index) ∨
    (∃ index, index<8 ∧ address=data.regs.r8.toBitVec+BitVec.ofNat 64 index)
  have storeFrame : ∀ address, storeOwned address → written.get? address=readData.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index bounded
    rcases member with kept | ⟨other,small,rfl⟩ | ⟨other,small,rfl⟩
    · exact offsetDisjoint address kept index bounded
    · exact Ne.symm (offsetSlotDisjoint index bounded other small)
    · exact Ne.symm (outputDisjoint index bounded other small)
  have afterFrame : ∀ address, owned address → written.get? address=data.dmem.get? address := by
    intro address member
    exact (storeFrame address (Or.inl member)).trans (firstFrame address (Or.inl member))
  have offsetAfter : Mem.loadInt written data.regs.r9.toBitVec 8=some (firstValue.toNat : Int) :=
    load_stored_u64 readData.dmem data.regs.r9.toBitVec firstValue.toBitVec
  have lengthAfter : Mem.loadInt written data.regs.r8.toBitVec 8=some oldLength := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩)),
      loadInt_frame _ 8 firstFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
    exact lengthWritable
  obtain ⟨slotValue,slotLoaded,encoded⟩ := nearCallData_returnPC data (base+114)
  have slotAddress : (nearCallData data (base+114)).regs.rsp.toBitVec=data.regs.rsp.toBitVec-8#64 := by
    simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
  rw [slotAddress] at slotLoaded
  have slotAfter : Mem.loadInt written (data.regs.rsp.toBitVec-8#64) 8=some slotValue := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩)),readMemory]
    exact slotLoaded
  refine span_store_114_exec execute executor readData base stop oldOffset (fuel+10) post readCode
    (outside 114 (by decide)) writable ?_
  intro stored storeMemory storeVectors storeRegisters
  have storedRAM : stored.dmem=written := by simpa only [readRegisters,written] using storeMemory
  have storedCode : BytesAt stored.dmem base.toBitVec readerSpanBytes := by
    simpa only [storedRAM] using bytesAt_frame afterFrame codeOwned code
  have storedHelper : BytesAt stored.dmem (base-1504).toBitVec readWordBytes := by
    simpa only [storedRAM] using bytesAt_frame afterFrame helperOwned helper
  refine span_second_read_exec execute executor callOwned stored base stop size lastOffset slotValue
    (lastValue.toNat : Int) fuel post storedCode storedHelper
    (fun index bounded => Or.inl (helperOwned index bounded))
    (by simpa only [storeRegisters,readRegisters] using (fun index bounded => Or.inl (lastReadOwned index bounded)))
    (by simpa only [storeRegisters,readRegisters] using callDisjoint)
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
    helperOutside ?_ long lastFits ?_ ?_ ?_ ?_
  · rw [storedRAM,loadInt_frame _ 8 afterFrame sizeOwned]
    exact sizeWord
  · simpa only [storeRegisters,readRegisters,UInt64.toBitVec_add] using lastComputed
  · rw [storedRAM]
    have physical : Mem.loadInt written (data.regs.rdi.toBitVec+lastOffset.toBitVec) 8=some (lastValue.toNat : Int) := by
      rw [loadInt_frame _ 8 afterFrame lastReadOwned]
      exact lastReadable
    simpa only [storeRegisters,readRegisters] using physical
  · simpa only [storedRAM,storeRegisters,readRegisters] using slotAfter
  · intro loaded memory vectors registers
    have finalFrame : ∀ address, callOwned address → loaded.dmem.get? address=stored.dmem.get? address := by
      rw [memory]
      exact nearCallData_memory callOwned stored (base+152)
        (by simpa only [storeRegisters,readRegisters] using callDisjoint)
    have lastNative : UInt64.ofBitVec (BitVec.ofInt 64 (lastValue.toNat : Int))=lastValue := by simp
    simp only [lastNative] at registers
    apply resume loaded
    · intro address member
      rw [finalFrame address (Or.inl member),storedRAM]
      exact afterFrame address member
    · exact vectors.trans (storeVectors.trans readVectors)
    · rw [registers,storeRegisters,readRegisters]
    · rw [loadInt_frame _ 8 finalFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩)),storedRAM]
      exact offsetAfter
    · rw [loadInt_frame _ 8 finalFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩)),storedRAM]
      exact lengthAfter
    · obtain ⟨lastSlot,lastLoaded,_⟩ := nearCallData_returnPC stored (base+152)
      have lastAddress : (nearCallData stored (base+152)).regs.rsp.toBitVec=
          stored.regs.rsp.toBitVec-8#64 := by
        simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,
          show (8 : UInt64).toBitVec=8#64 by rfl]
      rw [lastAddress,←memory] at lastLoaded
      exact ⟨lastSlot,by simpa only [storeRegisters,readRegisters] using lastLoaded⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_cells_slot_exec
