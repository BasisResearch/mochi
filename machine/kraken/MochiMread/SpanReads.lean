import MochiMread.SpanFinish

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The admitted offset cell follows its actual LEA, guard, CALL, word load and RET. -/
theorem span_first_read_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (offset : UInt64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (readOwned : ∀ index, index<8 → owned (data.regs.rdi.toBitVec+offset.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : ∀ pc : Nat, pc ∈ [91,94,96,104,107,109] → base+Int64.ofNat pc≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (computed : offset=UInt64.ofBitVec
      ((data.regs.rdx.toBitVec+data.regs.rdx.toBitVec)*8#64+16#64))
    (fits : offset.toNat≤data.regs.r10.toNat)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+offset.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+114)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := data.regs.rdx+data.regs.rdx,
        rsi := offset,
        rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+114⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base+91⟩ := by
  refine span_first_offset_exec execute executor data base stop offset (fuel+5) post code
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega))
    computed ?_
  intro indexed indexMemory indexVectors indexRegisters
  have indexCode : BytesAt indexed.dmem base.toBitVec readerSpanBytes := by simpa only [indexMemory] using code
  refine span_first_guard_exec execute executor indexed base stop (fuel+3) post indexCode
    ⟨outside 104 (by decide),outside 107 (by decide)⟩ ?_
  intro guarded guardMemory guardVectors guardRegisters
  have admitted : ¬indexed.regs.r10.toNat<indexed.regs.rsi.toNat := by
    rw [indexRegisters]
    change ¬data.regs.r10.toNat<offset.toNat
    omega
  simp only [admitted,↓reduceIte]
  have guardRAM : guarded.dmem=data.dmem := guardMemory.trans indexMemory
  refine span_word_109_exec execute executor owned guarded base stop old value fuel post
    (by simpa only [guardRAM] using code) (by simpa only [guardRAM] using helper)
    helperOwned (by simpa only [guardRegisters,indexRegisters] using readOwned)
    (by simpa only [guardRegisters,indexRegisters] using disjoint)
    (outside 109 (by decide)) helperOutside
    (by simpa only [guardRAM,guardRegisters,indexRegisters] using readable)
    (by simpa only [guardRAM,guardRegisters,indexRegisters] using slot) ?_
  intro loaded memory vectors registers
  apply resume loaded
  · simpa only [nearCallData,eqCallData,guardRAM,guardRegisters,indexRegisters] using memory
  · exact vectors.trans (guardVectors.trans indexVectors)
  · rw [registers,guardRegisters,indexRegisters]

/-- The admitted length cell follows the reloaded descriptor and the second real word call. -/
theorem span_second_read_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size offset : UInt64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (readOwned : ∀ index, index<8 → owned (data.regs.rdi.toBitVec+offset.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : ∀ pc : Nat, pc ∈ [117,124,128,130,138,142,145,147] → base+Int64.ofNat pc≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (long : 16≤size.toNat) (fits : offset.toNat+8≤size.toNat)
    (computed : offset=UInt64.ofBitVec (data.regs.rdx.toBitVec*8#64+24#64))
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+offset.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+152)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with rsi := offset,rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+152⟩) :
    runsWith execute stop post (fuel+10) ⟨data,base+117⟩ := by
  refine span_global_117_exec execute executor data base stop size (fuel+9) post code
    (outside 117 (by decide)) sizeWord ?_
  intro sized sizeMemory sizeVectors sizeRegisters
  have sizedCode : BytesAt sized.dmem base.toBitVec readerSpanBytes := by simpa only [sizeMemory] using code
  refine span_small_124_exec execute executor sized base stop (fuel+7) post sizedCode
    ⟨outside 124 (by decide),outside 128 (by decide)⟩ ?_
  intro guarded guardMemory guardVectors guardRegisters
  have admitted : ¬sized.regs.rax.toNat≤7 := by
    rw [sizeRegisters]
    change ¬size.toNat≤7
    omega
  simp only [admitted,↓reduceIte]
  have guardRAM : guarded.dmem=data.dmem := guardMemory.trans sizeMemory
  refine span_last_offset_exec execute executor guarded base stop offset (fuel+3) post
    (by simpa only [guardRAM] using code)
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega))
    (by simpa only [guardRegisters,sizeRegisters] using (show 8≤size.toNat by omega))
    (by simpa only [guardRegisters,sizeRegisters] using computed) ?_
  intro indexed indexMemory indexVectors indexRegisters
  have fitsGuard : ¬guarded.regs.rax.toNat-8<offset.toNat := by
    rw [guardRegisters,sizeRegisters]
    change ¬size.toNat-8<offset.toNat
    omega
  simp only [fitsGuard,↓reduceIte]
  have indexRAM : indexed.dmem=data.dmem := indexMemory.trans guardRAM
  refine span_word_147_exec execute executor owned indexed base stop old value fuel post
    (by simpa only [indexRAM] using code) (by simpa only [indexRAM] using helper)
    helperOwned (by simpa only [indexRegisters,guardRegisters,sizeRegisters] using readOwned)
    (by simpa only [indexRegisters,guardRegisters,sizeRegisters] using disjoint)
    (outside 147 (by decide)) helperOutside
    (by simpa only [indexRAM,indexRegisters,guardRegisters,sizeRegisters] using readable)
    (by simpa only [indexRAM,indexRegisters,guardRegisters,sizeRegisters] using slot) ?_
  intro loaded memory vectors registers
  apply resume loaded
  · simpa only [nearCallData,eqCallData,indexRAM,indexRegisters,guardRegisters,sizeRegisters] using memory
  · exact vectors.trans (indexVectors.trans (guardVectors.trans sizeVectors))
  · rw [registers,indexRegisters,guardRegisters,sizeRegisters]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_first_read_exec
#print axioms Mochi.Machine.Mread.span_second_read_exec
