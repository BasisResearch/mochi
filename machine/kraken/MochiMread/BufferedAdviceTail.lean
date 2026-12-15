import MochiMread.PutSliceBufferedTail
import MochiMread.BufferedAdviceOwned

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Physical resources for the final native copy after an inline flush, including the original caller's actual saved words. -/
structure AdvisedBufferedSliceTailInputs (retained owned : BitVec 64 → Prop) (data current : MachineData)
    (base stop : Int64) (selected : ByteArray) (touched : Nat) : Prop where
  code : BytesAt current.dmem base.toBitVec readerPutSliceBytes
  codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  source : BytesAt current.dmem current.regs.r8.toBitVec selected.toList
  sourceOwned : ∀ index, index<selected.size → owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index)
  countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index)
  stableOwned : ∀ address, PutSliceReturnOwned retained data base address → owned address
  copySeparate : ∀ address, owned address → ∀ index, index<selected.size →
    address≠(base+2119808).toBitVec+BitVec.ofNat 64 index
  countSeparate : ∀ address, PutSliceReturnOwned retained data base address → ∀ index, index<8 →
    address≠(base+2119776).toBitVec+BitVec.ofNat 64 index
  original : ∀ address, retained address → current.dmem.get? address=data.dmem.get? address
  saved : ∀ address, PutSliceSavedBytes data address →
    current.dmem.get? address=(putSlicePrologueData data).dmem.get? address
  caller : PutSlicePopFrame data current
  count : ∃ old : Int, Mem.loadInt current.dmem (base+2119776).toBitVec 8=some old
  counterWord : Mem.loadInt current.dmem (base+2119552).toBitVec 8=some (touched : Int)
  buffer : current.regs.r10=UInt64.ofBitVec (base+2119808).toBitVec
  sizeEq : current.regs.rcx.toNat=selected.size
  allCopied : current.regs.r9=current.regs.rcx
  empty : current.regs.rdx=0
  positive : 0<selected.size
  bounded : selected.size≤65536
  writable : ∀ index, index<selected.size → ∃ previous : Int,
    Mem.loadInt current.dmem ((base+2119808).toBitVec+BitVec.ofNat 64 index) 1=some previous
  stackOwned : ∀ index, index<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset<837 → base+Int64.ofNat offset≠stop

/-- The final native copy, count store and complete epilogue realize the represented suffix and original caller. -/
theorem AdvisedBufferedSliceTailInputs.complete_exec {retained owned data current base stop selected touched}
    (inputs : AdvisedBufferedSliceTailInputs retained owned data current base stop selected touched) :
    runsWith (optionalCpuEngine errorCpu) stop
      (BufferedSliceReturn retained data base selected touched) (12+5*selected.size) ⟨current,base+304⟩ := by
  obtain ⟨old,count⟩ := inputs.count
  apply put_slice_flushed_copy_exec (optionalCpuEngine errorCpu) error_scalar_executor
    (PutSliceReturnOwned retained data base) owned current base stop selected old 5 _
    inputs.code inputs.codeOwned inputs.source inputs.sourceOwned inputs.countOwned inputs.stableOwned
    inputs.copySeparate inputs.countSeparate (by
      intro offset member
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) count inputs.buffer inputs.sizeEq inputs.allCopied inputs.empty inputs.positive inputs.bounded inputs.writable
  intro copied stable vectors frame value count buffer
  have originalMemory : ∀ address, retained address → copied.dmem.get? address=data.dmem.get? address := by
    intro address member
    exact (stable address (Or.inl (Or.inl (Or.inl member)))).trans (inputs.original address member)
  have savedMemory : ∀ address, PutSliceSavedBytes data address →
      copied.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
    intro address member
    exact (stable address (Or.inl (Or.inl (Or.inr member)))).trans (inputs.saved address member)
  have copiedFrame : PutSlicePopFrame data copied :=
    ⟨vectors.trans inputs.caller.vectors,frame.stack.trans inputs.caller.stack,
      frame.r14.trans inputs.caller.r14,frame.r15.trans inputs.caller.r15⟩
  have counterWord : Mem.loadInt copied.dmem (base+2119552).toBitVec 8=some (touched : Int) := by
    rw [loadInt_frame _ 8 stable (fun index bounded => Or.inl (Or.inr ⟨index,bounded,rfl⟩))]
    exact inputs.counterWord
  have copiedCode : BytesAt copied.dmem base.toBitVec readerPutSliceBytes := by
    apply bytesAt_frame stable (fun index bounded => Or.inr ⟨index,?_,rfl⟩) inputs.code
    simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded
  have native := put_slice_advice_saved_return_exec retained data copied base stop originalMemory savedMemory
    copiedFrame inputs.stackOwned inputs.returnWord (by
      intro offset member
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) copiedCode
  apply runsWith_post_mono (h := native)
  intro final result
  exact ⟨result.1,result.2.2,by simpa only [result.2.1] using count,
    by simpa only [result.2.1] using counterWord,
    by simpa only [result.2.1] using buffer⟩


/-- Every preceding full-frame tail input supplies the sufficient saved-slot POP interface. -/
theorem AdvisedBufferedSliceTailInputs.of_old {retained owned data current base stop selected touched}
    (inputs : BufferedSliceTailInputs retained owned data current base stop selected touched) :
    AdvisedBufferedSliceTailInputs retained owned data current base stop selected touched where
  code := inputs.code
  codeOwned := inputs.codeOwned
  source := inputs.source
  sourceOwned := inputs.sourceOwned
  countOwned := inputs.countOwned
  stableOwned := inputs.stableOwned
  copySeparate := inputs.copySeparate
  countSeparate := inputs.countSeparate
  original := inputs.original
  saved := inputs.saved
  caller := PutSlicePopFrame.of_word data current inputs.caller
  count := inputs.count
  counterWord := inputs.counterWord
  buffer := inputs.buffer
  sizeEq := inputs.sizeEq
  allCopied := inputs.allCopied
  empty := inputs.empty
  positive := inputs.positive
  bounded := inputs.bounded
  writable := inputs.writable
  stackOwned := inputs.stackOwned
  returnWord := inputs.returnWord
  outside := inputs.outside

end Mochi.Machine.Mread
