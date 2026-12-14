import MochiMread.LineReads

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The void helper's two output words, protected memory and System V caller frame. -/
structure LineReturn (owned : BitVec 64 → Prop) (data : MachineData)
    (start finish : Nat) (state : MachineState) : Prop where
  caller : ∃ value : UInt8, ByteReturn owned data value state
  vectors : state.data.zmms=data.zmms
  startWord : Mem.loadInt state.data.dmem data.regs.rsi.toBitVec 8=some (start : Int)
  endWord : Mem.loadInt state.data.dmem data.regs.rdx.toBitVec 8=some (finish : Int)

/-- A native word return and exact output RAM imply the line helper's observable contract. -/
theorem reader_line_return_of_word (owned : BitVec 64 → Prop) (data : MachineData)
    (mem : DataMem) (start : Nat) (finish : UInt64) (state : MachineState)
    (returned : U8Result {data with dmem := mem} finish state)
    (memoryFrame : ∀ address, owned address → mem.get? address=data.dmem.get? address)
    (startWord : Mem.loadInt mem data.regs.rsi.toBitVec 8=some (start : Int))
    (endWord : Mem.loadInt mem data.regs.rdx.toBitVec 8=some (finish.toNat : Int)) :
    LineReturn owned data start finish.toNat state := by
  rcases returned with ⟨value,memory,vectors,stack,rbx,rbp,r12,r13,r14,r15⟩
  refine ⟨⟨finish.toUInt8,?_⟩,vectors,?_,?_⟩
  · refine ⟨?_,?_,stack,rbx,rbp,r12,r13,r14,r15⟩
    · rw [value]
    · intro address member
      rw [memory]
      exact memoryFrame address member
  · rw [memory]
    exact startWord
  · rw [memory]
    exact endWord

/-- Either read path retains every selected byte outside its optional pushed return word. -/
theorem reader_line_read_memory_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (returnPC : Int64) (condition : Prop) [Decidable condition] (after : DataMem)
    (memory : after=(if condition then (nearCallData data returnPC).dmem else data.dmem))
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index) :
    ∀ address, owned address → after.get? address=data.dmem.get? address := by
  by_cases called : condition
  · simp only [called,↓reduceIte] at memory
    rw [memory]
    exact nearCallData_memory owned data returnPC disjoint
  · simp only [called,↓reduceIte] at memory
    rw [memory]
    intro address member
    rfl

/-- The complete end read, output store, interval guard and return retain the caller's resources. -/
theorem reader_line_end_finish_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (caller data : MachineData) (base stop : Int64) (size payload start finish : UInt64)
    (oldSlot oldEnd value : Int)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index))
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
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (finishValue : finish=(if data.regs.rsi.toNat+8 ≤ size.toNat then
      UInt64.ofBitVec (BitVec.ofInt 64 value) else 0))
    (ordered : start.toNat ≤ finish.toNat) :
    runsWith execute stop (LineReturn owned caller start.toNat finish.toNat) 15 ⟨data,base+23⟩ := by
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
  refine reader_line_end_read_exec execute executor callOwned data base stop size payload oldSlot value 4
    (LineReturn owned caller start.toNat finish.toNat) code helper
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
  have returnAfterRead : Mem.loadInt readData.dmem readData.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [readStack,loadInt_frame _ 8 readFrame (by
      intro index bounded
      rw [callerFrame.stack]
      exact Or.inl (stackOwned index bounded))]
    exact returnWord
  let finishOwned := fun address => owned address ∨
    (∃ index, index < 8 ∧ address=caller.regs.rsi.toBitVec+BitVec.ofNat 64 index)
  have finishDisjoint : ∀ address, finishOwned address → ∀ index, index < 8 →
      address ≠ readData.regs.rdx.toBitVec+BitVec.ofNat 64 index := by
    intro address member index bounded
    rw [readEnd]
    rcases member with kept | ⟨first,small,rfl⟩
    · exact endDisjoint address kept index bounded
    · exact outputDisjoint first small index bounded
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
    rw [loadInt_frame _ 8 endFrame (fun index bounded => Or.inr ⟨index,bounded,rfl⟩)]
    exact startAfterRead
  have endAfter : Mem.loadInt endRAM caller.regs.rdx.toBitVec 8=some (finish.toNat : Int) := by
    have loaded := load_stored_u64 readData.dmem readData.regs.rdx.toBitVec readData.regs.rax.toBitVec
    change Mem.loadInt (Mem.storeInt readData.dmem readData.regs.rdx.toBitVec 8
      readData.regs.rax.toBitVec.toInt) readData.regs.rdx.toBitVec 8=some (readData.regs.rax.toNat : Int) at loaded
    simpa only [endRAM,readEnd,readValue] using loaded
  have referenceFrame : WordFrame {caller with dmem := endRAM} {readData with dmem := endRAM} := by
    constructor
    · rfl
    · exact readVectors.trans callerFrame.vectors
    · rw [readRegisters]; exact callerFrame.stack
    · rw [readRegisters]; exact callerFrame.rbx
    · rw [readRegisters]; exact callerFrame.rbp
    · rw [readRegisters]; exact callerFrame.r12
    · rw [readRegisters]; exact callerFrame.r13
    · rw [readRegisters]; exact callerFrame.r14
    · rw [readRegisters]; exact callerFrame.r15
  have run := reader_line_finish_exec execute executor finishOwned readData base stop start oldEnd codeAfter
    (fun index bounded => Or.inl (codeOwned index bounded))
    (by intro index bounded; rw [readStart]; exact Or.inr ⟨index,bounded,rfl⟩)
    (by intro index bounded; rw [readStack,callerFrame.stack]; exact Or.inl (stackOwned index bounded))
    finishDisjoint (by
      intro pc member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega)
    (by simpa only [readEnd] using endAfterRead)
    (by simpa only [readStart] using startAfterRead)
    (by simpa only [readValue] using ordered) returnAfterRead
  apply runsWith_post_mono (fun final returned => ?_) run
  have returned := referenceFrame.result returned
  exact reader_line_return_of_word owned caller endRAM start.toNat finish final
    (by simpa only [readValue] using returned) finalFrame startAfter endAfter

end Mochi.Machine.Mread
