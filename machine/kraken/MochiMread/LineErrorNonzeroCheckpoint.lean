import MochiMread.LineErrorEndRead

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every bounded nonzero-row path executes both reads and stores to the actual interval guard. -/
theorem line_error_nonzero_checkpoint_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload startIndex endIndex startOffset endOffset start finish : UInt64)
    (oldStart oldEnd oldSlot startValue endValue : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index < 8 → owned ((base+2115592).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index < 8 → owned ((base+2115584).toBitVec+BitVec.ofNat 64 index))
    (startReadOwned : startOffset.toNat+8 ≤ size.toNat → ∀ index, index < 8 →
      owned (payload.toBitVec+startOffset.toBitVec+BitVec.ofNat 64 index))
    (endReadOwned : endOffset.toNat+8 ≤ size.toNat → ∀ index, index < 8 →
      owned (payload.toBitVec+endOffset.toBitVec+BitVec.ofNat 64 index))
    (startDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsi.toBitVec+BitVec.ofNat 64 index)
    (endDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (slotDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outputDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rdx.toBitVec+BitVec.ofNat 64 second)
    (startSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      data.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)
    (endSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      data.regs.rdx.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)
    (outside : ∀ pc : Nat, pc < 194 → base+.ofNat pc ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (nonzero : data.regs.rdi ≠ 0)
    (computedStartIndex : startIndex=UInt64.ofBitVec
      (data.regs.rdi.toBitVec+data.regs.rdi.toBitVec*4#64+18446744073709551611#64))
    (startBounded : startIndex.toNat ≤ (2^64-1-16)/8)
    (computedEndIndex : endIndex=UInt64.ofBitVec (data.regs.rdi.toBitVec+data.regs.rdi.toBitVec*4#64))
    (endBounded : endIndex.toNat ≤ (2^64-1-16)/8)
    (computedStartOffset : startOffset=UInt64.ofBitVec (startIndex.toBitVec*8#64+16#64))
    (computedEndOffset : endOffset=UInt64.ofBitVec (endIndex.toBitVec*8#64+16#64))
    (sizeWord : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int))
    (startReadable : startOffset.toNat+8 ≤ size.toNat →
      Mem.loadInt data.dmem (payload.toBitVec+startOffset.toBitVec) 8=some startValue)
    (endReadable : endOffset.toNat+8 ≤ size.toNat →
      Mem.loadInt data.dmem (payload.toBitVec+endOffset.toBitVec) 8=some endValue)
    (startWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldStart)
    (endWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldEnd)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (startResult : start=(if startOffset.toNat+8 ≤ size.toNat then UInt64.ofBitVec (BitVec.ofInt 64 startValue) else 0))
    (endResult : finish=(if endOffset.toNat+8 ≤ size.toNat then UInt64.ofBitVec (BitVec.ofInt 64 endValue) else 0))
    (resume : ∀ current : MachineData,
      (∀ p, owned p → current.dmem.get? p=data.dmem.get? p) →
      current.zmms=data.zmms → current.regs.rsp=data.regs.rsp →
      current.regs.rax=finish → current.regs.r8=data.regs.rsi →
      Mem.loadInt current.dmem data.regs.rsi.toBitVec 8=some (start.toNat : Int) →
      Mem.loadInt current.dmem data.regs.rdx.toBitVec 8=some (finish.toNat : Int) →
      (∃ nextSlot, Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some nextSlot) →
      runsWith execute stop post fuel ⟨current,base+113⟩) :
    runsWith execute stop post (fuel+41) ⟨data,base⟩ := by
  let callOwned := fun address => owned address ∨
    (∃ index, index < 8 ∧ address=data.regs.rsi.toBitVec+BitVec.ofNat 64 index) ∨
    (∃ index, index < 8 ∧ address=data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
  have callDisjoint : ∀ address, callOwned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index := by
    intro address member index bounded
    rcases member with kept | ⟨first,small,rfl⟩ | ⟨first,small,rfl⟩
    · exact slotDisjoint address kept index bounded
    · exact startSlotDisjoint first small index bounded
    · exact endSlotDisjoint first small index bounded
  refine reader_line_start_entry_exec execute executor callOwned data base stop size payload startIndex startOffset
    oldSlot startValue (fuel+19) post code helper
    (fun index bounded => Or.inl (codeOwned index bounded))
    (fun index bounded => Or.inl (helperOwned index bounded))
    (fun valid index bounded => Or.inl (startReadOwned valid index bounded))
    callDisjoint outside helperOutside nonzero computedStartIndex startBounded computedStartOffset
    sizeWord pointerWord startReadable slot ?_
  intro readData readMemory readVectors changed
  obtain ⟨pointer,position,readRegisters⟩ := changed
  have readFrame := reader_line_read_memory_frame callOwned data (base+173)
    (startOffset.toNat+8 ≤ size.toNat) readData.dmem readMemory callDisjoint
  have readValue : readData.regs.rax=start := by rw [readRegisters]; exact startResult.symm
  have startPointer : readData.regs.r8=data.regs.rsi := by rw [readRegisters]
  have readCode : BytesAt readData.dmem base.toBitVec readerLineBytes :=
    bytesAt_frame readFrame (fun index bounded => Or.inl (codeOwned index bounded)) code
  have writableBefore : Mem.loadInt readData.dmem readData.regs.r8.toBitVec 8=some oldStart := by
    rw [startPointer,loadInt_frame _ 8 readFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact startWritable
  let startRAM := Mem.storeInt readData.dmem data.regs.rsi.toBitVec 8 start.toBitVec.toInt
  let storeOwned := fun address => owned address ∨
    (∃ index, index < 8 ∧ address=data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index) ∨
    (∃ index, index < 8 ∧ address=data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
  have storeDisjoint : ∀ address, storeOwned address → ∀ index, index < 8 →
      address ≠ data.regs.rsi.toBitVec+BitVec.ofNat 64 index := by
    intro address member index bounded
    rcases member with kept | ⟨other,small,rfl⟩ | ⟨other,small,rfl⟩
    · exact startDisjoint address kept index bounded
    · exact Ne.symm (startSlotDisjoint index bounded other small)
    · exact Ne.symm (outputDisjoint index bounded other small)
  have storeFrame : ∀ address, storeOwned address → startRAM.get? address=readData.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    exact storeDisjoint address member
  have memoryFrame : ∀ address, owned address → startRAM.get? address=data.dmem.get? address := by
    intro address member
    exact (storeFrame address (Or.inl member)).trans (readFrame address (Or.inl member))
  have codeAfter : BytesAt startRAM base.toBitVec readerLineBytes := bytesAt_frame memoryFrame codeOwned code
  have helperAfter : BytesAt startRAM (base-1696).toBitVec readWordBytes := bytesAt_frame memoryFrame helperOwned helper
  have sizeAfter : Mem.loadInt startRAM (base+2115592).toBitVec 8=some (size.toNat : Int) := by
    rw [loadInt_frame _ 8 memoryFrame sizeOwned]
    exact sizeWord
  have pointerAfter : Mem.loadInt startRAM (base+2115584).toBitVec 8=some (payload.toNat : Int) := by
    rw [loadInt_frame _ 8 memoryFrame pointerOwned]
    exact pointerWord
  have startAfter : Mem.loadInt startRAM data.regs.rsi.toBitVec 8=some (start.toNat : Int) := by
    have loaded := load_stored_u64 readData.dmem data.regs.rsi.toBitVec start.toBitVec
    change Mem.loadInt (Mem.storeInt readData.dmem data.regs.rsi.toBitVec 8 start.toBitVec.toInt)
      data.regs.rsi.toBitVec 8=some (start.toNat : Int) at loaded
    exact loaded
  have endAfter : Mem.loadInt startRAM data.regs.rdx.toBitVec 8=some oldEnd := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩)),
      loadInt_frame _ 8 readFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
    exact endWritable
  obtain ⟨nextSlot,slotBeforeStore⟩ := reader_line_spill_readable data (base+173)
    (startOffset.toNat+8 ≤ size.toNat) readData.dmem oldSlot readMemory slot
  have slotAfter : Mem.loadInt startRAM (data.regs.rsp.toBitVec-8#64) 8=some nextSlot := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact slotBeforeStore
  have readableAfter : endOffset.toNat+8 ≤ size.toNat →
      Mem.loadInt startRAM (payload.toBitVec+endOffset.toBitVec) 8=some endValue := by
    intro valid
    rw [loadInt_frame _ 8 memoryFrame (endReadOwned valid)]
    exact endReadable valid
  refine reader_line_store_start_exec execute executor readData base stop oldStart (fuel+18) post readCode (outside 86 (by decide)) writableBefore ?_
  intro stored storeMemory storeVectors storeRegisters
  have storedMemory : stored.dmem=startRAM := by simpa only [startRAM,startPointer,readValue] using storeMemory
  refine reader_line_end_prepare_exec execute executor stored base stop endIndex endOffset (fuel+12) post (by simpa only [storedMemory] using codeAfter) ?_
    (by simpa only [storeRegisters,readRegisters] using computedEndIndex) endBounded computedEndOffset ?_
  · intro pc member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro ready prepareMemory prepareVectors prepareRegisters
    have readyMemory : ready.dmem=startRAM := prepareMemory.trans storedMemory
    have readyOffset : ready.regs.rsi=endOffset := by rw [prepareRegisters]
    have callerFrame : WordFrame {data with dmem := ready.dmem} ready := by
      constructor
      · rfl
      · exact prepareVectors.trans (storeVectors.trans readVectors)
      all_goals rw [prepareRegisters,storeRegisters,readRegisters]
    refine line_error_end_read_exec execute executor owned data ready base stop size payload start finish
      nextSlot oldEnd endValue fuel post (by simpa only [readyMemory] using codeAfter)
      (by simpa only [readyMemory] using helperAfter) codeOwned helperOwned ?_ ?_ endDisjoint
      outputDisjoint ?_ ?_ outside helperOutside callerFrame ?_ ?_ ?_
      (by simpa only [readyMemory] using sizeAfter) (by simpa only [readyMemory] using pointerAfter)
      ?_ ?_ (by simpa only [readyMemory] using startAfter) (by simpa only [readyMemory] using endAfter)
      (by simpa only [readyOffset] using endResult) ?_
    · intro valid index bounded
      have fits : endOffset.toNat+8 ≤ size.toNat := by simpa only [readyOffset] using valid
      simpa only [readyOffset] using endReadOwned fits index bounded
    · simpa only [prepareRegisters,storeRegisters,readRegisters] using slotDisjoint
    · simpa only [prepareRegisters,storeRegisters,readRegisters] using startSlotDisjoint
    · simpa only [prepareRegisters,storeRegisters,readRegisters] using endSlotDisjoint
    · intro address member
      rw [readyMemory]
      exact memoryFrame address member
    · rw [prepareRegisters,storeRegisters,readRegisters]
    · rw [prepareRegisters,storeRegisters,readRegisters]
    · intro valid
      have fits : endOffset.toNat+8 ≤ size.toNat := by simpa only [readyOffset] using valid
      simpa only [readyMemory,readyOffset] using readableAfter fits
    · simpa only [readyMemory,prepareRegisters,storeRegisters,readRegisters] using slotAfter
    · intro current frame vectors stack value startPointer startWord endWord nextSlot
      exact resume current frame vectors stack value startPointer startWord endWord nextSlot

end Mochi.Machine.Mread
