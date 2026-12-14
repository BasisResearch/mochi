import MochiMread.SpanLast

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The complete admitted header prefix executes its real helper call and both count guards. -/
theorem span_header_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (size payload count row half : UInt64)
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
    (long : 16≤size.toNat) (countValid : count.toNat≤(size.toNat-16)/8)
    (rowValid : data.regs.rdi.toNat%2^62<count.toNat/2)
    (computedRow : row=UInt64.ofBitVec (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec))
    (computedHalf : half=UInt64.ofBitVec (count.toBitVec >>> 1))
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+65)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := row,
        rax := half,
        r8 := data.regs.rdx,
        r9 := data.regs.rsi,
        rcx := data.regs.rdi,
        rdi := payload,
        rsi := 8,
        r10 := size-8} →
      runsWith execute stop post fuel ⟨current,base+91⟩) :
    runsWith execute stop post (fuel+23) ⟨data,base⟩ := by
  let capacity := UInt64.ofBitVec (size.toBitVec >>> 3)-2
  have capacityNat : capacity.toNat=(size.toNat-16)/8 := rows_capacity_value size long
  have remainingNat : (size-8).toNat=size.toNat-8 := by
    rw [UInt64.toNat_sub]
    change (18446744073709551608+size.toNat)%18446744073709551616=size.toNat-8
    have bounded := size.toNat_lt
    omega
  have rowNat : row.toNat=data.regs.rdi.toNat%2^62 := by
    rw [computedRow]
    change (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec).toNat=_
    rw [BitVec.and_comm]
    exact span_row_word_value _
  have halfNat : half.toNat=count.toNat/2 := by
    rw [computedHalf]
    simp only [UInt64.toNat_ofBitVec,BitVec.toNat_ushiftRight,
      UInt64.toNat_toBitVec,Nat.shiftRight_eq_div_pow]
  refine span_entry_exec execute executor data base stop size (fuel+19) post code
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
    sizeWord ?_
  intro entered entryMemory entryVectors entryRegisters
  refine span_small_16_exec execute executor entered base stop (fuel+17) post
    (by simpa only [entryMemory] using code) ⟨outside 16 (by decide),outside 20 (by decide)⟩ ?_
  intro first firstMemory firstVectors firstRegisters
  have firstLong : ¬entered.regs.rdx.toNat≤7 := by
    rw [entryRegisters]
    change ¬size.toNat≤7
    omega
  simp only [firstLong,↓reduceIte]
  have firstRAM : first.dmem=data.dmem := firstMemory.trans entryMemory
  refine span_remaining_26_exec execute executor first base stop (fuel+16) post
    (by simpa only [firstRAM] using code) (outside 26 (by decide)) ?_
  intro left leftMemory leftVectors leftRegisters
  have leftRAM : left.dmem=data.dmem := leftMemory.trans firstRAM
  refine span_small_30_exec execute executor left base stop (fuel+14) post
    (by simpa only [leftRAM] using code) ⟨outside 30 (by decide),outside 34 (by decide)⟩ ?_
  intro second secondMemory secondVectors secondRegisters
  have secondLong : ¬left.regs.r10.toNat≤7 := by
    rw [leftRegisters,firstRegisters,entryRegisters]
    simp only [remainingNat]
    omega
  simp only [secondLong,↓reduceIte]
  have secondRAM : second.dmem=data.dmem := secondMemory.trans leftRAM
  refine span_header_args_exec execute executor second base stop payload capacity (fuel+10) post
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
      (fuel+7) post (by simpa only [argsRAM] using code) (by simpa only [argsRAM] using helper)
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
      have frame : ∀ address, owned address → readData.dmem.get? address=data.dmem.get? address := by
        rw [readRAM]
        exact nearCallData_memory owned data (base+65) disjoint
      have readCode := bytesAt_frame frame codeOwned code
      refine span_count_65_exec execute executor readData base stop (fuel+5) post readCode
        ⟨outside 65 (by decide),outside 68 (by decide)⟩ ?_
      intro counted countMemory countVectors countRegisters
      have countGuard : ¬readData.regs.rdx.toNat<readData.regs.rax.toNat := by
        rw [readRegisters,argsRegs]
        simp only [capacityNat]
        omega
      simp only [countGuard,↓reduceIte]
      have countedCode : BytesAt counted.dmem base.toBitVec readerSpanBytes := by
        simpa only [countMemory] using readCode
      refine span_row_args_exec execute executor counted base stop row half (fuel+2) post countedCode
        (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega))
        ?_ ?_ ?_
      · simpa only [countRegisters,readRegisters,argsRegs] using computedRow
      · simpa only [countRegisters,readRegisters,argsRegs] using computedHalf
      · intro rowed rowMemory rowVectors rowRegisters
        refine span_count_86_exec execute executor rowed base stop fuel post
          (by simpa only [rowMemory] using countedCode) ⟨outside 86 (by decide),outside 89 (by decide)⟩ ?_
        intro checked checkedMemory checkedVectors checkedRegisters
        have rowGuard : ¬rowed.regs.rax.toNat≤rowed.regs.rdx.toNat := by
          rw [rowRegisters]
          simp only [rowNat,halfNat]
          omega
        simp only [rowGuard,↓reduceIte]
        apply resume checked
        · exact checkedMemory.trans (rowMemory.trans (countMemory.trans readRAM))
        · exact checkedVectors.trans (rowVectors.trans (countVectors.trans
            (readVectors.trans (argsVectors.trans (secondVectors.trans
              (leftVectors.trans (firstVectors.trans entryVectors)))))))
        · rw [checkedRegisters,rowRegisters,countRegisters,readRegisters,argsRegs]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_header_exec
