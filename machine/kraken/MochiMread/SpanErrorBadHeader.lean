import MochiMread.SpanErrorHeaderRead

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Both malformed long-table guards execute the real header read and reach the diagnostic block. -/
theorem span_error_bad_header_exec (execute : MachineState → Effects)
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
    (invalid : (size.toNat-16)/8<count.toNat ∨ count.toNat/2≤data.regs.rdi.toNat%2^62)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+65)).dmem →
      current.zmms=data.zmms → current.regs.rsp=data.regs.rsp →
      runsWith execute stop post fuel ⟨current,base+184⟩) :
    runsWith execute stop post (fuel+23) ⟨data,base⟩ := by
  let capacity := UInt64.ofBitVec (size.toBitVec >>> 3)-2
  let row := UInt64.ofBitVec (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec)
  let half := UInt64.ofBitVec (count.toBitVec >>> 1)
  have capacityNat : capacity.toNat=(size.toNat-16)/8 := rows_capacity_value size long
  have rowNat : row.toNat=data.regs.rdi.toNat%2^62 := by
    change (0x3fffffffffffffff#64 &&& data.regs.rdi.toBitVec).toNat=_
    rw [BitVec.and_comm]
    exact span_row_word_value _
  have halfNat : half.toNat=count.toNat/2 := by
    simp only [half,UInt64.toNat_ofBitVec,BitVec.toNat_ushiftRight,
      UInt64.toNat_toBitVec,Nat.shiftRight_eq_div_pow]
  refine span_error_header_read_exec execute executor owned data base stop size payload count old
    (fuel+7) post code helper codeOwned helperOwned headerOwned disjoint outside helperOutside
    sizeWord pointerWord headerWord slot long ?_
  intro loaded memory vectors registers
  have frame : ∀ p, owned p → loaded.dmem.get? p=data.dmem.get? p := by
    rw [memory]
    exact nearCallData_memory owned data (base+65) disjoint
  have loadedCode := bytesAt_frame frame codeOwned code
  refine span_count_65_exec execute executor loaded base stop (fuel+5) post loadedCode
    ⟨outside 65 (by decide),outside 68 (by decide)⟩ ?_
  intro checked checkMemory checkVectors checkRegisters
  by_cases countBad : capacity.toNat<count.toNat
  · have guard : loaded.regs.rdx.toNat<loaded.regs.rax.toNat := by
      simpa only [registers,capacity] using countBad
    simp only [guard,↓reduceIte]
    apply runsWith_fuel_mono (n := fuel) (by omega)
    apply resume checked (checkMemory.trans memory) (checkVectors.trans vectors)
    rw [checkRegisters,registers]
  · have guard : ¬loaded.regs.rdx.toNat<loaded.regs.rax.toNat := by
      simpa only [registers,capacity] using countBad
    simp only [guard,↓reduceIte]
    have checkedCode : BytesAt checked.dmem base.toBitVec readerSpanBytes := by
      simpa only [checkMemory] using loadedCode
    refine span_row_args_exec execute executor checked base stop row half (fuel+2) post checkedCode
      (fun offset member => outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)) ?_ ?_ ?_
    · simp only [checkRegisters,registers,row]
    · simp only [checkRegisters,registers,half]
    · intro rowed rowMemory rowVectors rowRegisters
      refine span_count_86_exec execute executor rowed base stop fuel post
        (by simpa only [rowMemory] using checkedCode)
        ⟨outside 86 (by decide),outside 89 (by decide)⟩ ?_
      intro final finalMemory finalVectors finalRegisters
      have rowBad : count.toNat/2≤data.regs.rdi.toNat%2^62 := by
        rcases invalid with impossible | bad
        · exact False.elim (countBad (by simpa only [capacityNat] using impossible))
        · exact bad
      have rowGuard : rowed.regs.rax.toNat≤rowed.regs.rdx.toNat := by
        rw [rowRegisters]
        simpa only [rowNat,halfNat] using rowBad
      simp only [rowGuard,↓reduceIte]
      apply resume final (finalMemory.trans (rowMemory.trans (checkMemory.trans memory)))
        (finalVectors.trans (rowVectors.trans (checkVectors.trans vectors)))
      rw [finalRegisters,rowRegisters,checkRegisters,registers]

end Mochi.Machine.Mread
