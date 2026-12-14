import MochiMread.LineReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Every guarded reference cell is a machine-word natural number. -/
theorem reader_line_cell_bound (bytes : ByteArray) (index : Nat) :
    Mochi.Disk.R2.Read.cell bytes index < 2^64 := by
  unfold Mochi.Disk.R2.Read.cell
  split
  · decide
  · exact rdU64_bound bytes (16+8*index)

/-- The guarded machine read is exactly the existing reference cell value. -/
theorem reader_line_cell_read_value (bytes : ByteArray) (index : UInt64)
    (bounded : index.toNat ≤ (2^64-1-16)/8) :
    (if (UInt64.ofBitVec (index.toBitVec*8#64+16#64)).toNat+8 ≤ bytes.size then
      UInt64.ofBitVec (BitVec.ofInt 64
        (Mochi.Disk.rdU64 bytes (UInt64.ofBitVec (index.toBitVec*8#64+16#64)).toNat : Int))
     else 0)=(Mochi.Disk.R2.Read.cell bytes index.toNat).toUInt64 := by
  have offset := cell_position_no_wrap index bounded
  simp only [UInt64.toNat_ofBitVec]
  rw [offset]
  have validIndex : ¬index.toNat > (2^64-1-16)/8 := by omega
  rw [Mochi.Disk.R2.Read.cell,ite_eq_right validIndex]
  by_cases readable : 16+8*index.toNat+8 ≤ bytes.size
  · simp only [readable,↓reduceIte]
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes (16+8*index.toNat) : Int)=
      BitVec.ofNat 64 (Mochi.Disk.rdU64 bytes (16+8*index.toNat))
    rw [BitVec.ofInt_natCast]
  · simp only [readable,↓reduceIte]
    simp [Mochi.Disk.rdU64,readable]

/-- A bounded end-row index reaches the common read through all six emitted preparation instructions. -/
theorem reader_line_end_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (index offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ pc : Nat, pc ∈ [89,93,103,106,176,184] → base+.ofNat pc ≠ stop)
    (computedIndex : index=UInt64.ofBitVec (data.regs.rcx.toBitVec+data.regs.rcx.toBitVec*4#64))
    (bounded : index.toNat ≤ (2^64-1-16)/8)
    (computedOffset : offset=UInt64.ofBitVec (index.toBitVec*8#64+16#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := index,rcx := 2305843009213693949,rsi := offset} →
      runsWith execute stop post fuel ⟨current,base+23⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+89⟩ := by
  have inside : ¬2305843009213693949 < index.toNat := by omega
  apply runsWith_fuel_mono (n := ((fuel+1)+1)+4) (by omega)
  refine reader_line_end_index_exec execute executor data base stop index ((fuel+1)+1) post code ?_
    computedIndex ?_
  · intro pc member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro indexed indexMemory indexVectors indexRegisters
    simp only [inside,↓reduceIte]
    refine reader_line_end_offset_exec execute executor indexed base stop offset (fuel+1) post
      (by simpa only [indexMemory] using code) (outside 176 (by decide))
      (by simpa only [indexRegisters] using computedOffset) ?_
    intro advanced offsetMemory offsetVectors offsetRegisters
    refine reader_line_jump_184_exec execute executor advanced base stop fuel post
      (by simpa only [offsetMemory,indexMemory] using code) (outside 184 (by decide)) ?_
    apply resume advanced
    · exact offsetMemory.trans indexMemory
    · exact offsetVectors.trans indexVectors
    · rw [offsetRegisters,indexRegisters]

/-- The complete zero-row entry executes every file-size case and returns its exact interval. -/
theorem reader_line_zero_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload finish : UInt64)
    (oldStart oldEnd oldSlot value : Int)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (sizeOwned : ∀ index, index < 8 → owned ((base+2115592).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index < 8 → owned ((base+2115584).toBitVec+BitVec.ofNat 64 index))
    (wordOwned : 24 ≤ size.toNat → ∀ index, index < 8 →
      owned (payload.toBitVec+16#64+BitVec.ofNat 64 index))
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
    (zeroIndex : data.regs.rdi=0)
    (sizeWord : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int))
    (readable : 24 ≤ size.toNat → Mem.loadInt data.dmem (payload.toBitVec+16#64) 8=some value)
    (startWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldStart)
    (endWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldEnd)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (finishValue : finish=(if 24 ≤ size.toNat then UInt64.ofBitVec (BitVec.ofInt 64 value) else 0)) :
    runsWith execute stop (LineReturn owned data 0 finish.toNat) 21 ⟨data,base⟩ := by
  let startRAM := Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 0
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
  have storeFrame : ∀ address, storeOwned address → startRAM.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    exact storeDisjoint address member
  have codeAfter : BytesAt startRAM base.toBitVec readerLineBytes :=
    bytesAt_frame storeFrame (fun index bounded => Or.inl (codeOwned index bounded)) code
  have helperAfter : BytesAt startRAM (base-1696).toBitVec readWordBytes :=
    bytesAt_frame storeFrame (fun index bounded => Or.inl (helperOwned index bounded)) helper
  have sizeAfter : Mem.loadInt startRAM (base+2115592).toBitVec 8=some (size.toNat : Int) := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inl (sizeOwned index bounded))]
    exact sizeWord
  have pointerAfter : Mem.loadInt startRAM (base+2115584).toBitVec 8=some (payload.toNat : Int) := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inl (pointerOwned index bounded))]
    exact pointerWord
  have startAfter : Mem.loadInt startRAM data.regs.rsi.toBitVec 8=some (0 : Int) := by
    have loaded := load_stored_u64 data.dmem data.regs.rsi.toBitVec (0#64)
    change Mem.loadInt (Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 0)
      data.regs.rsi.toBitVec 8=some (0 : Int) at loaded
    exact loaded
  have endAfter : Mem.loadInt startRAM data.regs.rdx.toBitVec 8=some oldEnd := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inr (Or.inr ⟨index,bounded,rfl⟩))]
    exact endWritable
  have slotAfter : Mem.loadInt startRAM (data.regs.rsp.toBitVec-8#64) 8=some oldSlot := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inr (Or.inl ⟨index,bounded,rfl⟩))]
    exact slot
  have returnAfter : Mem.loadInt startRAM data.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inl (stackOwned index bounded))]
    exact returnWord
  have readAfter : 24 ≤ size.toNat → Mem.loadInt startRAM (payload.toBitVec+16#64) 8=some value := by
    intro valid
    rw [loadInt_frame _ 8 storeFrame (fun index bounded => Or.inl (wordOwned valid index bounded))]
    exact readable valid
  refine reader_line_entry_exec execute executor data base stop 17 (LineReturn owned data 0 finish.toNat) code ?_ ?_
  · intro pc member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro entered entryMemory entryVectors entryRegisters
    have zeroBits : data.regs.rdi.toBitVec=0#64 := by rw [zeroIndex]; rfl
    simp only [zeroBits,↓reduceIte]
    refine reader_line_store_zero_exec execute executor entered base stop oldStart 16
      (LineReturn owned data 0 finish.toNat) (by simpa only [entryMemory] using code)
      (outside 11 (by decide)) (by simpa only [entryMemory,entryRegisters] using startWritable) ?_
    intro stored storeMemory storeVectors storeRegisters
    have storedMemory : stored.dmem=startRAM := by
      simpa only [startRAM,entryMemory,entryRegisters] using storeMemory
    refine reader_line_zero_offset_exec execute executor stored base stop 15 (LineReturn owned data 0 finish.toNat)
      (by simpa only [storedMemory] using codeAfter) (outside 18 (by decide)) ?_
    intro current offsetMemory offsetVectors offsetRegisters
    have currentMemory : current.dmem=startRAM := offsetMemory.trans storedMemory
    have currentOffset : current.regs.rsi=16 := by rw [offsetRegisters]
    have currentFrame : WordFrame {data with dmem := current.dmem} current := by
      constructor
      · rfl
      · exact offsetVectors.trans (storeVectors.trans entryVectors)
      all_goals rw [offsetRegisters,storeRegisters,entryRegisters]
    refine reader_line_end_finish_exec execute executor owned data current base stop size payload 0 finish
      oldSlot oldEnd value (by simpa only [currentMemory] using codeAfter)
      (by simpa only [currentMemory] using helperAfter) codeOwned helperOwned stackOwned ?_ ?_ endDisjoint
      outputDisjoint ?_ ?_ outside helperOutside currentFrame ?_ ?_ ?_
      (by simpa only [currentMemory] using sizeAfter) (by simpa only [currentMemory] using pointerAfter)
      ?_ ?_ (by simpa only [currentMemory,show ((0 : UInt64).toNat : Int)=0 by rfl] using startAfter)
      (by simpa only [currentMemory] using endAfter) ?_ ?_ (by simp)
    · intro valid index bounded
      have fits : 24 ≤ size.toNat := by simpa only [currentOffset,show (16 : UInt64).toNat=16 by rfl] using valid
      simpa only [currentOffset,show (16 : UInt64).toBitVec=16#64 by rfl] using wordOwned fits index bounded
    · simpa only [offsetRegisters,storeRegisters,entryRegisters] using slotDisjoint
    · simpa only [offsetRegisters,storeRegisters,entryRegisters] using startSlotDisjoint
    · simpa only [offsetRegisters,storeRegisters,entryRegisters] using endSlotDisjoint
    · intro address member
      rw [currentMemory]
      exact storeFrame address (Or.inl member)
    · rw [offsetRegisters,storeRegisters,entryRegisters]
    · rw [offsetRegisters,storeRegisters,entryRegisters]
    · intro valid
      have fits : 24 ≤ size.toNat := by simpa only [currentOffset,show (16 : UInt64).toNat=16 by rfl] using valid
      simpa only [currentMemory,currentOffset,show (16 : UInt64).toBitVec=16#64 by rfl] using readAfter fits
    · simpa only [currentMemory,offsetRegisters,storeRegisters,entryRegisters] using slotAfter
    · simpa only [currentMemory,offsetRegisters,storeRegisters,entryRegisters] using returnAfter
    · simpa only [currentOffset,show (16 : UInt64).toNat=16 by rfl] using finishValue

/-- The entire zero-row machine call returns the existing lineOf interval for every mapped table. -/
theorem reader_line_zero_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (tables : Mochi.Disk.R2.Read.T) (output : ByteArray) (payload : UInt64)
    (data : MachineData) (base stop : Int64) (oldStart oldEnd oldSlot : Int)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115584).toBitVec) payload tables.chg)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ index, index < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (structureOwned : ∀ index, index < 16 → owned ((base+2115584).toBitVec+BitVec.ofNat 64 index))
    (payloadOwned : ∀ index, index < tables.chg.size → owned (payload.toBitVec+BitVec.ofNat 64 index))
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
    (zeroIndex : data.regs.rdi=0)
    (startWritable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some oldStart)
    (endWritable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some oldEnd)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some oldSlot)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (fun final =>
      LineReturn owned data 0 (Mochi.Disk.R2.Read.cell tables.chg 0) final ∧
      (Mochi.Disk.R2.Read.lineOf tables 0).run output=
        (Except.ok (0,Mochi.Disk.R2.Read.cell tables.chg 0),output)) 21 ⟨data,base⟩ := by
  have sizeBound : tables.chg.size < 2^64 := by have bound := mapped.lengthBound; omega
  have sizeExact : tables.chg.size.toUInt64.toNat=tables.chg.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt sizeBound]
  have finishExact : (Mochi.Disk.R2.Read.cell tables.chg 0).toUInt64.toNat=
      Mochi.Disk.R2.Read.cell tables.chg 0 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (reader_line_cell_bound tables.chg 0)]
  have sizeAddress : (base+2115592).toBitVec=(base+2115584).toBitVec+8#64 := by
    simp only [Int64.toBitVec_add,show (2115592 : Int64).toBitVec=2115592#64 by rfl,
      show (2115584 : Int64).toBitVec=2115584#64 by rfl,BitVec.add_assoc]
    rfl
  have sizeWord := mapped.sizeWord
  change Mem.loadInt data.dmem ((base+2115584).toBitVec+8#64) 8=some (tables.chg.size : Int) at sizeWord
  rw [←sizeAddress] at sizeWord
  have pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int) := mapped.pointerWord
  have finishValue := reader_line_cell_read_value tables.chg (0 : UInt64) (by decide)
  have zeroOffset : UInt64.ofBitVec ((0 : UInt64).toBitVec*8#64+16#64)=(16 : UInt64) := by rfl
  have expectedValue : (Mochi.Disk.R2.Read.cell tables.chg 0).toUInt64=
      (if 24 ≤ tables.chg.size.toUInt64.toNat then
        UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 tables.chg 16 : Int)) else 0) := by
    simpa only [zeroOffset,show (0 : UInt64).toNat=0 by rfl,
      show (16 : UInt64).toNat=16 by rfl,sizeExact] using finishValue.symm
  have run := reader_line_zero_exec execute executor owned data base stop tables.chg.size.toUInt64 payload
    (Mochi.Disk.R2.Read.cell tables.chg 0).toUInt64 oldStart oldEnd oldSlot (Mochi.Disk.rdU64 tables.chg 16 : Int)
    code helper codeOwned helperOwned stackOwned (by
      intro index bounded
      have address : (base+2115592).toBitVec+BitVec.ofNat 64 index=
          (base+2115584).toBitVec+BitVec.ofNat 64 (8+index) := by
        rw [sizeAddress]
        simp only [BitVec.ofNat_add,show BitVec.ofNat 64 8=8#64 by rfl,BitVec.add_assoc]
      rw [address]
      exact structureOwned (8+index) (by omega))
    (by intro index bounded; exact structureOwned index (by omega)) (by
      intro valid index bounded
      have fits : 24 ≤ tables.chg.size := by simpa only [sizeExact] using valid
      have address : payload.toBitVec+16#64+BitVec.ofNat 64 index=
          payload.toBitVec+BitVec.ofNat 64 (16+index) := by
        simp only [BitVec.ofNat_add,show BitVec.ofNat 64 16=16#64 by rfl,BitVec.add_assoc]
      rw [address]
      exact payloadOwned (16+index) (by omega))
    startDisjoint endDisjoint slotDisjoint outputDisjoint startSlotDisjoint endSlotDisjoint outside helperOutside
    zeroIndex (by simpa only [sizeExact] using sizeWord) pointerWord (by
      intro valid
      have fits : 16+8 ≤ tables.chg.size := by simpa only [sizeExact] using valid
      simpa only [show BitVec.ofNat 64 16=16#64 by rfl] using mapped.load_word 16 fits)
    startWritable endWritable slot returnWord expectedValue
  have native : runsWith execute stop (LineReturn owned data 0 (Mochi.Disk.R2.Read.cell tables.chg 0))
      21 ⟨data,base⟩ := by simpa only [finishExact] using run
  apply runsWith_post_mono (fun final returned => ?_) native
  refine ⟨returned,?_⟩
  simpa using reader_line_valid_spec tables 0 output (by simp)

end Mochi.Machine.Mread
