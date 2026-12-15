import MochiMread.TextLatinFlushTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- A positive partial write executes all six actual inline retry instructions. -/
theorem text_latin_flush_partial_response_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset ∈ [341,344,346,349,352,336] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (shortWrite : data.regs.rax.toNat < data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := data.regs.rdi
          rsi := data.regs.rsi+data.regs.rax
          rdx := data.regs.rdx-data.regs.rax} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+339⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+6) ⟨data,base+341⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have remains : data.regs.rdx.toBitVec-data.regs.rax.toBitVec ≠ 0#64 := by
    intro equal
    have words := congrArg (fun value : BitVec 64 => value+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at words
    have numbers := congrArg BitVec.toNat words
    change data.regs.rdx.toNat=data.regs.rax.toNat at numbers
    omega
  apply text_latin_flush_response_exec (optionalCpuEngine textCpu) text_scalar_executor data base stop (fuel+4) post code
    ⟨outside 341 (by decide),outside 344 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec readerPutTextBytes := by simpa only [testMemory] using code
  apply text_latin_flush_retry_exec (optionalCpuEngine textCpu) text_scalar_executor tested base stop (fuel+1) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,remains,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutTextBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply text_latin_flush_number_exec advanced base stop fuel post advancedCode (outside 336 (by decide))
  intro numbered numberMemory numberVectors numberRegisters
  apply resume
  · exact numberMemory.trans (advanceMemory.trans testMemory)
  · exact numberVectors.trans (advanceVectors.trans testVectors)
  · rw [numberRegisters,advanceRegisters,testRegisters]


/-- A final positive write reaches the inline continuation with its exact pointer and zero remainder. -/
theorem text_latin_flush_final_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset∈[341,344,346,349,352] → base+Int64.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+354⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+341⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat) := by omega
  have zero : data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 := by
    simp only [allWritten,BitVec.sub_self]
  apply text_latin_flush_response_exec execute executor data base stop (fuel+3) post code
    ⟨outside 341 (by decide),outside 344 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec readerPutTextBytes := by
    simpa only [testMemory] using code
  apply text_latin_flush_retry_exec execute executor tested base stop fuel post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,zero,↓reduceIte]
  apply resume
  · exact advanceMemory.trans testMemory
  · exact advanceVectors.trans testVectors
  · simpa only [testRegisters,allWritten,UInt64.sub_self] using advanceRegisters


theorem text_latin_flush_finished_response_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset∈[341,344,346,349,352,354,359] → base+Int64.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := 0,rcx := 1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+239⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+7) ⟨data,base+341⟩ := by
  refine text_latin_flush_final_response_exec (optionalCpuEngine textCpu) text_scalar_executor
    data base stop (fuel+2) post code (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide)) positive signed allWritten ?_
  intro advanced memory vectors registers
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  refine text_latin_flush_finish_exec advanced base stop fuel post advancedCode
    ⟨by simpa using outside 354 (by decide),by simpa using outside 359 (by decide)⟩ ?_
  intro current currentMemory currentVectors currentRegisters
  apply resume current (currentMemory.trans memory) (currentVectors.trans vectors)
  simp only [currentRegisters,registers]

end Mochi.Machine.Mread
