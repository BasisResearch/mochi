import MochiMread.SpanErrorFinish
import MochiMread.TextSpanCellsSlot
import MochiMread.SpanReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- All47 actual escaped-span instructions return both decoded words and a readable helper CALL slot. -/
theorem text_span_valid_slot_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (size payload count row half firstOffset lastOffset firstValue lastValue : UInt64)
    (oldSlot oldOffset oldLength : Int)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (codeOwned : ∀ index, index<readerSpanBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index<8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index<8 → owned ((base+2115816).toBitVec+BitVec.ofNat 64 index))
    (headerOwned : ∀ index, index<8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 index))
    (firstReadOwned : ∀ index, index<8 → owned (payload.toBitVec+firstOffset.toBitVec+BitVec.ofNat 64 index))
    (lastReadOwned : ∀ index, index<8 → owned (payload.toBitVec+lastOffset.toBitVec+BitVec.ofNat 64 index))
    (slotDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (offsetDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsi.toBitVec+BitVec.ofNat 64 index)
    (lengthDisjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outputDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first≠data.regs.rdx.toBitVec+BitVec.ofNat 64 last)
    (offsetSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)
    (lengthSlotDisjoint : ∀ first, first<8 → ∀ last, last<8 →
      data.regs.rdx.toBitVec+BitVec.ofNat 64 first≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 last)
    (outside : ∀ pc : Nat, pc<189 → base+Int64.ofNat pc≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115808).toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (firstReadable : Mem.loadInt data.dmem (payload.toBitVec+firstOffset.toBitVec) 8=some (firstValue.toNat : Int))
    (lastReadable : Mem.loadInt data.dmem (payload.toBitVec+lastOffset.toBitVec) 8=some (lastValue.toNat : Int))
    (offsetWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldLength)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (long : 16≤size.toNat) (countValid : count.toNat≤(size.toNat-16)/8)
    (rowValid : data.regs.rdi.toNat%2^62<count.toNat/2)
    (computedRow : row=UInt64.ofBitVec (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec))
    (computedHalf : half=UInt64.ofBitVec (count.toBitVec >>> 1))
    (firstComputed : firstOffset=UInt64.ofBitVec ((row.toBitVec+row.toBitVec)*8#64+16#64))
    (lastComputed : lastOffset=UInt64.ofBitVec ((row.toBitVec+row.toBitVec)*8#64+24#64))
    (firstFits : firstOffset.toNat+8≤size.toNat) (lastFits : lastOffset.toNat+8≤size.toNat) :
    runsWith (optionalCpuEngine spanErrorCpu) stop
      (fun final => SpanReturn owned data firstValue.toNat (lastValue.toNat%2^63)
        (UInt64.ofBitVec (lastValue.toBitVec >>> 63)) final ∧
        ∃ old, Mem.loadInt final.data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
      47 ⟨data,base⟩ := by
  let callOwned := fun address => owned address ∨
    (∃ index, index<8 ∧ address=data.regs.rsi.toBitVec+BitVec.ofNat 64 index) ∨
    (∃ index, index<8 ∧ address=data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
  have callDisjoint : ∀ address, callOwned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index := by
    intro address member index bounded
    rcases member with kept | ⟨other,small,rfl⟩ | ⟨other,small,rfl⟩
    · exact slotDisjoint address kept index bounded
    · exact offsetSlotDisjoint other small index bounded
    · exact lengthSlotDisjoint other small index bounded
  refine span_header_exec _ span_error_scalar_executor callOwned data base stop size payload count row half
    oldSlot 24 _ code helper (fun index bounded => Or.inl (codeOwned index bounded))
    (fun index bounded => Or.inl (helperOwned index bounded))
    (fun index bounded => Or.inl (headerOwned index bounded)) callDisjoint outside helperOutside
    sizeWord pointerWord headerWord slot long countValid rowValid computedRow computedHalf ?_
  intro header headerMemory headerVectors headerRegisters
  have headerFrame : ∀ address, callOwned address → header.dmem.get? address=data.dmem.get? address := by
    rw [headerMemory]
    exact nearCallData_memory callOwned data (base+65) callDisjoint
  have headerCode := bytesAt_frame headerFrame (fun index bounded => Or.inl (codeOwned index bounded)) code
  have headerHelper := bytesAt_frame headerFrame (fun index bounded => Or.inl (helperOwned index bounded)) helper
  obtain ⟨slotValue,slotLoaded,_⟩ := nearCallData_returnPC data (base+65)
  have slotAddress : (nearCallData data (base+65)).regs.rsp.toBitVec=data.regs.rsp.toBitVec-8#64 := by
    simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
  rw [slotAddress] at slotLoaded
  have headerSlot : Mem.loadInt header.dmem (header.regs.rsp.toBitVec-8#64) 8=some slotValue := by
    simpa only [headerMemory,headerRegisters] using slotLoaded
  have sizeAfter : Mem.loadInt header.dmem (base+2115816).toBitVec 8=some (size.toNat : Int) := by
    rw [loadInt_frame _ 8 headerFrame (fun index bounded => Or.inl (sizeOwned index bounded))]
    exact sizeWord
  have firstAfter : Mem.loadInt header.dmem (payload.toBitVec+firstOffset.toBitVec) 8=some (firstValue.toNat : Int) := by
    rw [loadInt_frame _ 8 headerFrame (fun index bounded => Or.inl (firstReadOwned index bounded))]
    exact firstReadable
  have lastAfter : Mem.loadInt header.dmem (payload.toBitVec+lastOffset.toBitVec) 8=some (lastValue.toNat : Int) := by
    rw [loadInt_frame _ 8 headerFrame (fun index bounded => Or.inl (lastReadOwned index bounded))]
    exact lastReadable
  have offsetAfter : Mem.loadInt header.dmem data.regs.rsi.toBitVec 8=some oldOffset := by
    rw [loadInt_frame _ 8 headerFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact offsetWritable
  have lengthAfter : Mem.loadInt header.dmem data.regs.rdx.toBitVec 8=some oldLength := by
    rw [loadInt_frame _ 8 headerFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
    exact lengthWritable
  have remainingNat : (size-8).toNat=size.toNat-8 := by
    rw [UInt64.toNat_sub]
    change (18446744073709551608+size.toNat)%18446744073709551616=size.toNat-8
    have bounded := size.toNat_lt
    omega
  refine text_span_cells_slot_exec _ span_error_scalar_executor owned header base stop size firstOffset lastOffset firstValue lastValue
    slotValue oldOffset oldLength 5 _ headerCode headerHelper codeOwned helperOwned sizeOwned
    (by simpa only [headerRegisters] using firstReadOwned) (by simpa only [headerRegisters] using lastReadOwned)
    (by simpa only [headerRegisters] using slotDisjoint) (by simpa only [headerRegisters] using offsetDisjoint)
    (by simpa only [headerRegisters] using outputDisjoint) (by simpa only [headerRegisters] using offsetSlotDisjoint)
    (by simpa only [headerRegisters] using lengthSlotDisjoint) outside helperOutside sizeAfter long ?_ lastFits
    (by simpa only [headerRegisters] using firstComputed) (by simpa only [headerRegisters] using lastComputed)
    (by simpa only [headerRegisters] using firstAfter) (by simpa only [headerRegisters] using lastAfter)
    (by simpa only [headerRegisters] using offsetAfter) (by simpa only [headerRegisters] using lengthAfter) headerSlot ?_
  · rw [headerRegisters]
    change firstOffset.toNat≤(size-8).toNat
    rw [remainingNat]
    omega
  · intro loaded loadFrame loadVectors loadRegisters offsetWord lengthWord helperSlot
    let finishOwned := fun address => owned address ∨
      (∃ index, index<8 ∧ address=data.regs.rsi.toBitVec+BitVec.ofNat 64 index) ∨
      (∃ index, index<8 ∧ address=data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    have finishDisjoint : ∀ address, finishOwned address → ∀ index, index<8 →
        address≠loaded.regs.r8.toBitVec+BitVec.ofNat 64 index := by
      intro address member index bounded
      rw [loadRegisters,headerRegisters]
      rcases member with kept | ⟨other,small,rfl⟩ | ⟨other,small,rfl⟩
      · exact lengthDisjoint address kept index bounded
      · exact outputDisjoint other small index bounded
      · exact Ne.symm (lengthSlotDisjoint index bounded other small)
    have totalFrame : ∀ address, owned address → loaded.dmem.get? address=data.dmem.get? address := by
      intro address member
      exact (loadFrame address member).trans (headerFrame address (Or.inl member))
    have loadedCode := bytesAt_frame totalFrame codeOwned code
    have loadedReturn : Mem.loadInt loaded.dmem loaded.regs.rsp.toBitVec 8=some stop.toInt := by
      rw [loadRegisters,headerRegisters,loadInt_frame _ 8 totalFrame stackOwned]
      exact returnWord
    have complete := span_error_finish_exec finishOwned loaded base stop oldLength loadedCode
      (fun index bounded => Or.inl (codeOwned index bounded))
      (by simpa only [loadRegisters,headerRegisters] using (fun index bounded => Or.inl (stackOwned index bounded)))
      finishDisjoint
      (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
      (by simpa only [loadRegisters] using lengthWord) loadedReturn
    apply runsWith_post_mono (h := complete)
    intro final result
    let finalMemory := Mem.storeInt loaded.dmem loaded.regs.r8.toBitVec 8
      (loaded.regs.rax.toBitVec &&& 0x7fffffffffffffff#64).toInt
    have callerFrame : WordFrame {data with dmem := finalMemory} {loaded with dmem := finalMemory} := by
      constructor
      · rfl
      · exact loadVectors.trans headerVectors
      all_goals rw [loadRegisters,headerRegisters]
    refine ⟨?_,?_⟩
    · refine span_return_of_word owned data loaded finalMemory firstValue.toNat (lastValue.toNat%2^63)
        (UInt64.ofBitVec (lastValue.toBitVec >>> 63)) final callerFrame ?_ ?_ ?_ ?_
      · simpa only [loadRegisters,finalMemory] using result.1
      · intro address member
        exact (result.2.2 address (Or.inl member)).trans (totalFrame address member)
      · rw [loadInt_frame _ 8 result.2.2 (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
        simpa only [headerRegisters] using offsetWord
      · simpa only [loadRegisters,headerRegisters,Int.natCast_emod,Int.natCast_pow,
          show ((2 : Nat) : Int)=2 by rfl] using result.2.1
    · obtain ⟨old,readable⟩ := helperSlot
      refine ⟨old,?_⟩
      rw [loadInt_frame _ 8 result.2.2
        (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
      simpa only [headerRegisters] using readable

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_valid_slot_exec
