import MochiMread.SpanErrorSafety
import MochiMread.ErrorDamageStackFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The first native size guard reaches the diagnostic block for files of at most seven bytes. -/
theorem span_error_small_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (small : size.toNat≤7)
    (outside : ∀ offset : Nat, offset ∈ [0,3,10,13,16,20] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs.rsp=data.regs.rsp → runsWith execute stop post fuel ⟨current,base+184⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base⟩ := by
  apply span_entry_exec execute executor data base stop size (fuel+2) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega) word
  intro entered memory vectors registers
  apply span_small_16_exec execute executor entered base stop fuel post
    (by simpa only [memory] using code) ⟨outside 16 (by decide),outside 20 (by decide)⟩
  intro checked checkMemory checkVectors checkRegisters
  have guarded : entered.regs.rdx.toNat≤7 := by simpa only [registers] using small
  simp only [guarded,↓reduceIte]
  apply resume checked (checkMemory.trans memory) (checkVectors.trans vectors)
  rw [checkRegisters,registers]

/-- The second actual size guard reaches the diagnostic block for files of eight through fifteen bytes. -/
theorem span_error_middle_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (lower : 8≤size.toNat) (upper : size.toNat≤15)
    (outside : ∀ offset : Nat, offset ∈ [0,3,10,13,16,20,26,30,34] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs.rsp=data.regs.rsp → runsWith execute stop post fuel ⟨current,base+184⟩) :
    runsWith execute stop post (fuel+9) ⟨data,base⟩ := by
  have remaining : (size-8).toNat=size.toNat-8 := by
    rw [UInt64.toNat_sub]
    change (18446744073709551608+size.toNat)%18446744073709551616=size.toNat-8
    have bounded := size.toNat_lt
    omega
  apply span_entry_exec execute executor data base stop size (fuel+5) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega) word
  intro entered memory vectors registers
  apply span_small_16_exec execute executor entered base stop (fuel+3) post
    (by simpa only [memory] using code) ⟨outside 16 (by decide),outside 20 (by decide)⟩
  intro first firstMemory firstVectors firstRegisters
  have large : ¬entered.regs.rdx.toNat≤7 := by rw [registers]; change ¬size.toNat≤7; omega
  simp only [large,↓reduceIte]
  have firstRAM : first.dmem=data.dmem := firstMemory.trans memory
  apply span_remaining_26_exec execute executor first base stop (fuel+2) post
    (by simpa only [firstRAM] using code) (outside 26 (by decide))
  intro left leftMemory leftVectors leftRegisters
  have leftRAM : left.dmem=data.dmem := leftMemory.trans firstRAM
  apply span_small_30_exec execute executor left base stop fuel post
    (by simpa only [leftRAM] using code) ⟨outside 30 (by decide),outside 34 (by decide)⟩
  intro checked checkMemory checkVectors checkRegisters
  have guarded : left.regs.r10.toNat≤7 := by
    rw [leftRegisters,firstRegisters,registers]
    change (size-8).toNat≤7
    rw [remaining]
    omega
  simp only [guarded,↓reduceIte]
  apply resume checked (checkMemory.trans leftRAM)
    (checkVectors.trans (leftVectors.trans (firstVectors.trans vectors)))
  rw [checkRegisters,leftRegisters,firstRegisters,registers]

/-- Every short mapped table follows its actual native size guard into the same diagnostic block. -/
theorem span_error_short_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (short : size.toNat≤15)
    (outside : ∀ offset : Nat, offset ∈ [0,3,10,13,16,20,26,30,34] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs.rsp=data.regs.rsp → runsWith execute stop post fuel ⟨current,base+184⟩) :
    runsWith execute stop post (fuel+9) ⟨data,base⟩ := by
  by_cases small : size.toNat≤7
  · apply runsWith_fuel_mono (n := fuel+6) (by omega)
    exact span_error_small_exec execute executor data base stop size fuel post code word small
      (fun offset member => outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
        omega)) resume
  · exact span_error_middle_exec execute executor data base stop size fuel post code word (by omega) short
      outside resume

end Mochi.Machine.Mread
