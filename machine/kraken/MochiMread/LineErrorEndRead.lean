import MochiMread.LineNonzero
import MochiMread.ErrorDamageStackFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual end read and store retain resources at the native interval comparison. -/
theorem line_error_end_read_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (caller data : MachineData) (base stop : Int64) (size payload start finish : UInt64)
    (oldSlot oldEnd value : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (readOwned : data.regs.rsi.toNat+8 ≤ size.toNat → ∀ index, index < 8 →
      owned (payload.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 index))
    (slotDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (endDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ caller.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outputDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      caller.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ caller.regs.rdx.toBitVec+BitVec.ofNat 64 second)
    (startSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      caller.regs.rsi.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)
    (endSlotDisjoint : ∀ first, first < 8 → ∀ second, second < 8 →
      caller.regs.rdx.toBitVec+BitVec.ofNat 64 first ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 second)
    (outside : ∀ pc : Nat, pc < 194 → base+.ofNat pc ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (callerFrame : WordFrame {caller with dmem := data.dmem} data)
    (memoryFrame : ∀ address, owned address → data.dmem.get? address=caller.dmem.get? address)
    (startPointer : data.regs.r8=caller.regs.rsi) (endPointer : data.regs.rdx=caller.regs.rdx)
    (sizeWord : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int))
    (readable : data.regs.rsi.toNat+8 ≤ size.toNat →
      Mem.loadInt data.dmem (payload.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (startWord : Mem.loadInt data.dmem caller.regs.rsi.toBitVec 8=some (start.toNat : Int))
    (endWritable : Mem.loadInt data.dmem caller.regs.rdx.toBitVec 8=some oldEnd)
    (finishValue : finish=(if data.regs.rsi.toNat+8 ≤ size.toNat then
      UInt64.ofBitVec (BitVec.ofInt 64 value) else 0))
    (resume : ∀ current : MachineData,
      (∀ p, owned p → current.dmem.get? p=caller.dmem.get? p) →
      current.zmms=caller.zmms → current.regs.rsp=caller.regs.rsp →
      current.regs.rax=finish → current.regs.r8=caller.regs.rsi →
      Mem.loadInt current.dmem caller.regs.rsi.toBitVec 8=some (start.toNat : Int) →
      Mem.loadInt current.dmem caller.regs.rdx.toBitVec 8=some (finish.toNat : Int) →
      (∃ nextSlot, Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some nextSlot) →
      runsWith execute stop post fuel ⟨current,base+113⟩) :
    runsWith execute stop post (fuel+12) ⟨data,base+23⟩ := by
  let callOwned := fun address => owned address ∨
    (∃ index, index < 8 ∧ address=caller.regs.rsi.toBitVec+BitVec.ofNat 64 index) ∨
    (∃ index, index < 8 ∧ address=caller.regs.rdx.toBitVec+BitVec.ofNat 64 index)
  have callDisjoint : ∀ address, callOwned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index := by
    intro address member index bounded
    rcases member with kept | ⟨first,small,rfl⟩ | ⟨first,small,rfl⟩
    · exact slotDisjoint address kept index bounded
    · exact startSlotDisjoint first small index bounded
    · exact endSlotDisjoint first small index bounded
  refine reader_line_end_read_exec execute executor callOwned data base stop size payload oldSlot value (fuel+1) post code helper
    (fun index bounded => Or.inl (codeOwned index bounded))
    (fun index bounded => Or.inl (helperOwned index bounded))
    (fun valid index bounded => Or.inl (readOwned valid index bounded))
    callDisjoint outside helperOutside sizeWord pointerWord readable slot ?_
  intro readData readMemory readVectors readRegisters
  have readFrame := reader_line_read_memory_frame callOwned data (base+57)
    (data.regs.rsi.toNat+8 ≤ size.toNat) readData.dmem readMemory callDisjoint
  have readValue : readData.regs.rax=finish := by rw [readRegisters]; exact finishValue.symm
  have readStart : readData.regs.r8=caller.regs.rsi := by rw [readRegisters]; exact startPointer
  have readEnd : readData.regs.rdx=caller.regs.rdx := by rw [readRegisters]; exact endPointer
  have readStack : readData.regs.rsp=data.regs.rsp := by rw [readRegisters]
  have codeAfter : BytesAt readData.dmem base.toBitVec readerLineBytes :=
    bytesAt_frame readFrame (fun index bounded => Or.inl (codeOwned index bounded)) code
  have startAfterRead : Mem.loadInt readData.dmem caller.regs.rsi.toBitVec 8=some (start.toNat : Int) := by
    rw [loadInt_frame _ 8 readFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact startWord
  have endAfterRead : Mem.loadInt readData.dmem caller.regs.rdx.toBitVec 8=some oldEnd := by
    rw [loadInt_frame _ 8 readFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
    exact endWritable
  let finishOwned := fun address => owned address ∨
    (∃ index, index < 8 ∧ address=caller.regs.rsi.toBitVec+BitVec.ofNat 64 index) ∨
    (∃ index, index < 8 ∧ address=data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
  have finishDisjoint : ∀ address, finishOwned address → ∀ index, index < 8 →
      address ≠ readData.regs.rdx.toBitVec+BitVec.ofNat 64 index := by
    intro address member index bounded
    rw [readEnd]
    rcases member with kept | ⟨first,small,rfl⟩ | ⟨first,small,rfl⟩
    · exact endDisjoint address kept index bounded
    · exact outputDisjoint first small index bounded
    · exact Ne.symm (endSlotDisjoint index bounded first small)
  let endRAM := Mem.storeInt readData.dmem readData.regs.rdx.toBitVec 8 readData.regs.rax.toBitVec.toInt
  have endFrame : ∀ address, finishOwned address → endRAM.get? address=readData.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    exact finishDisjoint address member
  have finalFrame : ∀ address, owned address → endRAM.get? address=caller.dmem.get? address := by
    intro address member
    exact (endFrame address (Or.inl member)).trans
      ((readFrame address (Or.inl member)).trans (memoryFrame address member))
  have startAfter : Mem.loadInt endRAM caller.regs.rsi.toBitVec 8=some (start.toNat : Int) := by
    rw [loadInt_frame _ 8 endFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact startAfterRead
  have endAfter : Mem.loadInt endRAM caller.regs.rdx.toBitVec 8=some (finish.toNat : Int) := by
    have loaded := load_stored_u64 readData.dmem readData.regs.rdx.toBitVec readData.regs.rax.toBitVec
    change Mem.loadInt (Mem.storeInt readData.dmem readData.regs.rdx.toBitVec 8
      readData.regs.rax.toBitVec.toInt) readData.regs.rdx.toBitVec 8=some (readData.regs.rax.toNat : Int) at loaded
    simpa only [endRAM,readEnd,readValue] using loaded
  obtain ⟨nextSlot,slotAfterRead⟩ := reader_line_spill_readable data (base+57)
    (data.regs.rsi.toNat+8≤size.toNat) readData.dmem oldSlot readMemory slot
  have slotAfter : Mem.loadInt endRAM (data.regs.rsp.toBitVec-8#64) 8=some nextSlot := by
    rw [loadInt_frame _ 8 endFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
    exact slotAfterRead
  refine reader_line_store_end_exec execute executor readData base stop oldEnd fuel post codeAfter
    (outside 110 (by decide)) (by simpa only [readEnd] using endAfterRead) ?_
  intro stored memory vectors registers
  have storedMemory : stored.dmem=endRAM := memory
  apply resume stored
  · rw [storedMemory]
    exact finalFrame
  · exact vectors.trans (readVectors.trans callerFrame.vectors)
  · rw [registers,readStack]
    exact callerFrame.stack
  · rw [registers,readValue]
  · rw [registers,readStart]
  · simpa only [storedMemory] using startAfter
  · simpa only [storedMemory] using endAfter
  · refine ⟨nextSlot,?_⟩
    simpa only [storedMemory,registers,readStack] using slotAfter

end Mochi.Machine.Mread
