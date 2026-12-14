import MochiMread.SpanErrorShortWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual span prefix loads its count through the real word CALL and RET. -/
theorem span_error_header_read_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload count : UInt64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (codeOwned : ∀ index, index<readerSpanBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (headerOwned : ∀ index, index<8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : ∀ pc : Nat, pc<189 → base+Int64.ofNat pc≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2115808).toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (long : 16≤size.toNat)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+65)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,
        rax := count,
        r8 := data.regs.rdx,
        r9 := data.regs.rsi,
        rcx := data.regs.rdi,
        rdi := payload,
        rsi := 8,
        r10 := size-8} →
      runsWith execute stop post fuel ⟨current,base+65⟩) :
    runsWith execute stop post (fuel+16) ⟨data,base⟩ := by
  let capacity := UInt64.ofBitVec (size.toBitVec >>> 3)-2
  have remainingNat : (size-8).toNat=size.toNat-8 := by
    rw [UInt64.toNat_sub]
    change (18446744073709551608+size.toNat)%18446744073709551616=size.toNat-8
    have bounded := size.toNat_lt
    omega
  refine span_entry_exec execute executor data base stop size (fuel+12) post code
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
    sizeWord ?_
  intro entered entryMemory entryVectors entryRegisters
  refine span_small_16_exec execute executor entered base stop (fuel+10) post
    (by simpa only [entryMemory] using code) ⟨outside 16 (by decide),outside 20 (by decide)⟩ ?_
  intro first firstMemory firstVectors firstRegisters
  have firstLong : ¬entered.regs.rdx.toNat≤7 := by
    rw [entryRegisters]
    change ¬size.toNat≤7
    omega
  simp only [firstLong,↓reduceIte]
  have firstRAM : first.dmem=data.dmem := firstMemory.trans entryMemory
  refine span_remaining_26_exec execute executor first base stop (fuel+9) post
    (by simpa only [firstRAM] using code) (outside 26 (by decide)) ?_
  intro left leftMemory leftVectors leftRegisters
  have leftRAM : left.dmem=data.dmem := leftMemory.trans firstRAM
  refine span_small_30_exec execute executor left base stop (fuel+7) post
    (by simpa only [leftRAM] using code) ⟨outside 30 (by decide),outside 34 (by decide)⟩ ?_
  intro second secondMemory secondVectors secondRegisters
  have secondLong : ¬left.regs.r10.toNat≤7 := by
    rw [leftRegisters,firstRegisters,entryRegisters]
    simp only [remainingNat]
    omega
  simp only [secondLong,↓reduceIte]
  have secondRAM : second.dmem=data.dmem := secondMemory.trans leftRAM
  refine span_header_args_exec execute executor second base stop payload capacity (fuel+3) post
    (by simpa only [secondRAM] using code)
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
    (by simpa only [secondRAM] using pointerWord) ?_ ?_
  · simp only [secondRegisters,leftRegisters,firstRegisters,entryRegisters,capacity]
  · intro args argsMemory argsVectors argsRegisters
    have argsRAM : args.dmem=data.dmem := argsMemory.trans secondRAM
    have argsRegs : args.regs={data.regs with
        rdx := capacity,
        r8 := data.regs.rdx,
        r9 := data.regs.rsi,
        rcx := data.regs.rdi,
        rdi := payload,
        rsi := 8,
        r10 := size-8} := by
      rw [argsRegisters,secondRegisters,leftRegisters,firstRegisters,entryRegisters]
    refine span_word_60_exec execute executor owned args base stop old (count.toNat : Int)
      fuel post (by simpa only [argsRAM] using code) (by simpa only [argsRAM] using helper)
      helperOwned ?_ ?_ (outside 60 (by decide)) helperOutside ?_ ?_ ?_
    · simpa only [argsRegs,show (8 : UInt64).toBitVec=8#64 by rfl] using headerOwned
    · simpa only [argsRegs] using disjoint
    · simpa only [argsRAM,argsRegs,show (8 : UInt64).toBitVec=8#64 by rfl] using headerWord
    · simpa only [argsRAM,argsRegs] using slot
    · intro readData readMemory readVectors readRegisters
      have native : UInt64.ofBitVec (BitVec.ofInt 64 (count.toNat : Int))=count := by simp
      simp only [native] at readRegisters
      have readRAM : readData.dmem=(nearCallData data (base+65)).dmem := by
        simpa only [nearCallData,eqCallData,argsRAM,argsRegs] using readMemory
      apply resume readData readRAM
      · exact readVectors.trans (argsVectors.trans (secondVectors.trans
          (leftVectors.trans (firstVectors.trans entryVectors))))
      · rw [readRegisters,argsRegs]

end Mochi.Machine.Mread
