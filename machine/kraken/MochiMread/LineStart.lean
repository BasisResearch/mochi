import MochiMread.LineZero

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The complete nonzero-row prefix reaches the start-output store through the actual read paths. -/
theorem reader_line_start_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload index offset : UInt64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes)
    (codeOwned : ∀ position, position < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 position))
    (helperOwned : ∀ position, position < readWordBytes.length → owned ((base-1696).toBitVec+BitVec.ofNat 64 position))
    (readOwned : offset.toNat+8 ≤ size.toNat → ∀ position, position < 8 →
      owned (payload.toBitVec+offset.toBitVec+BitVec.ofNat 64 position))
    (disjoint : ∀ address, owned address → ∀ position, position < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 position)
    (outside : ∀ pc : Nat, pc < 194 → base+.ofNat pc ≠ stop)
    (helperOutside : base-1696 ≠ stop ∧ (base-1696)+4 ≠ stop)
    (nonzero : data.regs.rdi ≠ 0)
    (computedIndex : index=UInt64.ofBitVec
      (data.regs.rdi.toBitVec+data.regs.rdi.toBitVec*4#64+18446744073709551611#64))
    (bounded : index.toNat ≤ (2^64-1-16)/8)
    (computedOffset : offset=UInt64.ofBitVec (index.toBitVec*8#64+16#64))
    (sizeWord : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (payload.toNat : Int))
    (readable : offset.toNat+8 ≤ size.toNat →
      Mem.loadInt data.dmem (payload.toBitVec+offset.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(if offset.toNat+8 ≤ size.toNat then (nearCallData data (base+173)).dmem else data.dmem) →
      current.zmms=data.zmms →
      (∃ pointer position : UInt64, current.regs={data.regs with
        rcx := data.regs.rdi,r8 := data.regs.rsi,
        rax := if offset.toNat+8 ≤ size.toNat then UInt64.ofBitVec (BitVec.ofInt 64 value) else 0,
        rdi := pointer,rsi := position}) →
      runsWith execute stop post fuel ⟨current,base+86⟩) :
    runsWith execute stop post (fuel+22) ⟨data,base⟩ := by
  have nonzeroBits : ¬data.regs.rdi.toBitVec=0#64 := by
    intro bits
    apply nonzero
    apply UInt64.toBitVec_inj.mp
    exact bits
  have inside : ¬2305843009213693949 < index.toNat := by omega
  apply runsWith_fuel_mono (n := ((fuel+13)+5)+4) (by omega)
  refine reader_line_entry_exec execute executor data base stop ((fuel+13)+5) post code ?_ ?_
  · intro pc member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro entered entryMemory entryVectors entryRegisters
    simp only [nonzeroBits,↓reduceIte]
    refine reader_line_start_index_exec execute executor entered base stop index (fuel+13) post
      (by simpa only [entryMemory] using code) ?_
      (by simpa only [entryRegisters] using computedIndex) ?_
    · intro pc member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · intro indexed indexMemory indexVectors indexRegisters
      simp only [inside,↓reduceIte]
      have initialMemory : indexed.dmem=data.dmem := indexMemory.trans entryMemory
      refine reader_line_start_read_exec execute executor owned indexed base stop size payload offset old value fuel post
        (by simpa only [initialMemory] using code) (by simpa only [initialMemory] using helper)
        codeOwned helperOwned readOwned (by simpa only [indexRegisters,entryRegisters] using disjoint)
        outside helperOutside (by simp only [indexRegisters])
        (by simpa only [indexRegisters] using computedOffset)
        (by simpa only [initialMemory] using sizeWord) (by simpa only [initialMemory] using pointerWord)
        (by simpa only [initialMemory] using readable)
        (by simpa only [initialMemory,indexRegisters,entryRegisters] using slot) ?_
      intro current memory vectors changed
      obtain ⟨pointer,position,registers⟩ := changed
      apply resume current
      · simpa only [nearCallData,eqCallData,initialMemory,indexRegisters,entryRegisters] using memory
      · exact vectors.trans (indexVectors.trans entryVectors)
      · refine ⟨pointer,position,?_⟩
        rw [registers,indexRegisters,entryRegisters]

/-- A skipped or completed word call leaves a readable spill word for the next real CALL. -/
theorem reader_line_spill_readable (data : MachineData) (returnPC : Int64)
    (condition : Prop) [Decidable condition] (after : DataMem) (old : Int)
    (memory : after=(if condition then (nearCallData data returnPC).dmem else data.dmem))
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old) :
    ∃ value : Int, Mem.loadInt after (data.regs.rsp.toBitVec-8#64) 8=some value := by
  by_cases called : condition
  · simp only [called,↓reduceIte] at memory
    obtain ⟨value,loaded,encoded⟩ := nearCallData_returnPC data returnPC
    have stack : (nearCallData data returnPC).regs.rsp.toBitVec=data.regs.rsp.toBitVec-8#64 := by
      simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
    rw [stack] at loaded
    exact ⟨value,by simpa only [memory] using loaded⟩
  · simp only [called,↓reduceIte] at memory
    exact ⟨old,by simpa only [memory] using slot⟩

end Mochi.Machine.Mread
