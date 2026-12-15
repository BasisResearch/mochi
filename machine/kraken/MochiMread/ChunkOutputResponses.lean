import MochiMread.ChunkOutputResponse
import MochiMread.ChunkOutputRetry
import MochiMread.ChunkSelect

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A positive partial write executes all six actual inline retry instructions. -/
theorem put_slice_chunk_output_partial_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [511,514,516,519,522,496,501,506] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (shortWrite : data.regs.rax.toNat < data.regs.r10.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := 1
          rdi := 1
          rsi := data.regs.rsi+data.regs.rax
          r10 := data.regs.r10-data.regs.rax
          rdx := data.regs.r10-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+509⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base+511⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have remains : data.regs.r10.toBitVec-data.regs.rax.toBitVec ≠ 0#64 := by
    intro equal
    have words := congrArg (fun value : BitVec 64 => value+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at words
    have numbers := congrArg BitVec.toNat words
    change data.regs.r10.toNat=data.regs.rax.toNat at numbers
    omega
  apply put_slice_chunk_output_response_exec execute executor data base stop (fuel+6) post code
    ⟨outside 511 (by decide),outside 514 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec readerPutSliceBytes := by simpa only [testMemory] using code
  apply put_slice_chunk_output_retry_exec execute executor tested base stop (fuel+3) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,remains,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply put_slice_chunk_write_prepare_exec execute executor advanced base stop fuel post advancedCode (by
    intro offset listed
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega)
  intro numbered numberMemory numberVectors numberRegisters
  apply resume
  · exact numberMemory.trans (advanceMemory.trans testMemory)
  · exact numberVectors.trans (advanceVectors.trans testVectors)
  · rw [numberRegisters,advanceRegisters,testRegisters]


/-- A final positive write reaches the inline continuation with its exact pointer and zero remainder. -/
theorem put_slice_chunk_output_final_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[511,514,516,519,522] → base+Int64.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.r10)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,r10 := 0} →
      runsWith execute stop post fuel ⟨current,base+524⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+511⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat) := by omega
  have zero : data.regs.r10.toBitVec-data.regs.rax.toBitVec=0#64 := by
    simp only [allWritten,BitVec.sub_self]
  apply put_slice_chunk_output_response_exec execute executor data base stop (fuel+3) post code
    ⟨outside 511 (by decide),outside 514 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [testMemory] using code
  apply put_slice_chunk_output_retry_exec execute executor tested base stop fuel post testedCode (by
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

end Mochi.Machine.Mread
