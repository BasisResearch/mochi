import MochiMread.PutSliceLargeResponse
import MochiMread.PutSliceLargeDirectPrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A positive partial write follows the actual retry and all three syscall-argument moves. -/
theorem put_slice_large_direct_partial_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[795,798,800,803,806,784,787,790] → base+.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (shortWrite : data.regs.rax.toNat<data.regs.r9.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := data.regs.rdi,
        r8 := data.regs.r8+data.regs.rax,
        r9 := data.regs.r9-data.regs.rax,
        rsi := data.regs.r8+data.regs.rax,
        rdx := data.regs.r9-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+793⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base+795⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat) := by omega
  have remains : data.regs.r9.toBitVec-data.regs.rax.toBitVec≠0#64 := by
    intro equal
    have words := congrArg (fun value : BitVec 64 => value+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at words
    have numbers := congrArg BitVec.toNat words
    change data.regs.r9.toNat=data.regs.rax.toNat at numbers
    omega
  apply put_slice_large_direct_response_exec execute executor data base stop (fuel+6) post code
    ⟨outside 795 (by decide),outside 798 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec readerPutSliceBytes := by simpa only [testMemory] using code
  apply put_slice_large_direct_retry_exec execute executor tested base stop (fuel+3) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,remains,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply put_slice_large_direct_prepare_exec execute executor advanced base stop fuel post advancedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro prepared prepareMemory prepareVectors prepareRegisters
  apply resume
  · exact prepareMemory.trans (advanceMemory.trans testMemory)
  · exact prepareVectors.trans (advanceVectors.trans testVectors)
  · rw [prepareRegisters,advanceRegisters,testRegisters]

/-- The final positive direct write reaches the shared native epilogue with zero remaining bytes. -/
theorem put_slice_large_direct_final_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[795,798,800,803,806,808] → base+.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (allWritten : data.regs.rax=data.regs.r9)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+data.regs.rax,r9 := 0} →
      runsWith execute stop post fuel ⟨current,base+631⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+795⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat) := by omega
  have zero : data.regs.r9.toBitVec-data.regs.rax.toBitVec=0#64 := by
    simp only [allWritten,BitVec.sub_self]
  apply put_slice_large_direct_response_exec execute executor data base stop (fuel+4) post code
    ⟨outside 795 (by decide),outside 798 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec readerPutSliceBytes := by simpa only [testMemory] using code
  apply put_slice_large_direct_retry_exec execute executor tested base stop (fuel+1) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,zero,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply put_slice_large_return_jump_exec execute executor advanced base stop fuel post advancedCode
    (outside 808 (by decide))
  apply resume
  · exact advanceMemory.trans testMemory
  · exact advanceVectors.trans testVectors
  · simpa only [testRegisters,allWritten,UInt64.sub_self] using advanceRegisters

end Mochi.Machine.Mread
