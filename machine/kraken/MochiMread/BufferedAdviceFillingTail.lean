import MochiMread.BufferedAdviceFirstWorld
import MochiMread.BufferedAdviceTail
import MochiMread.PutSliceBufferedFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The original first-copy checkpoint supplies every physical final-copy premise across the real inline-flush clobbers. -/
theorem PutSliceAdvisedFirstFilled.tail_inputs {retained owned data entered before copied current base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (filled : PutSliceAdvisedFirstFilled owned data entered before copied current base counter bytes pending initial)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    AdvisedBufferedSliceTailInputs retained (PutSliceCopyOwned owned data base) data (putSliceFlushedCopyData current) base stop
      ((bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).extract
        (65536-pending.size)
        (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size)
      (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) := by
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  let remaining := selected.extract (65536-pending.size) selected.size
  let payload := pending++selected.extract 0 (65536-pending.size)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have remainingSize : remaining.size=current.regs.r9.toNat := filled.remaining_size inputs short overflow
  have remainingPositive := (filled.remaining_length inputs short overflow).2
  have nativeBound : current.regs.r9.toNat≤65536 := by
    rw [(filled.remaining_length inputs short overflow).1]
    have small := inputs.small
    omega
  have remainingBound : remaining.size≤65536 := by rw [remainingSize]; exact nativeBound
  have payloadRead : BytesAt current.dmem (base+2119808).toBitVec payload.toList :=
    filled.buffer_bytes inputs short overflow
  have payloadSize : payload.size=65536 :=
    put_slice_filled_payload_size pending selected short (by rw [selectedSize]; exact overflow)
  have caller := filled.caller_frame
  refine
    { code := by simpa only [putSliceFlushedCopyData] using filled.code inputs
      codeOwned := fun index bounded => Or.inl (Or.inl (inputs.codeOwned index bounded))
      source := ?_
      sourceOwned := ?_
      countOwned := fun index bounded => Or.inl (Or.inl (inputs.countOwned index bounded))
      stableOwned := inputs.return_owned_subset
      copySeparate := ?_
      countSeparate := inputs.return_count_separate
      original := by simpa only [putSliceFlushedCopyData] using filled.original_frame inputs
      saved := by simpa only [putSliceFlushedCopyData] using filled.saved_frame inputs
      caller := ⟨caller.vectors,caller.stack,caller.r14,caller.r15⟩
      count := by
        refine ⟨65536,?_⟩
        simpa only [putSliceFlushedCopyData] using filled.count_word
      counterWord := ?_
      buffer := ?_
      sizeEq := ?_
      allCopied := rfl
      empty := rfl
      positive := ?_
      bounded := remainingBound
      writable := ?_
      stackOwned := inputs.stackOwned
      returnWord := inputs.returnWord
      outside := inputs.outside }
  · simpa only [putSliceFlushedCopyData] using filled.remaining_source_bytes inputs separate overflow
  · intro index bounded
    change index<remaining.size at bounded
    rw [remainingSize] at bounded
    exact Or.inl (Or.inl (filled.remaining_source_owned inputs short overflow index bounded))
  · intro address member index bounded
    change index<remaining.size at bounded
    rw [remainingSize] at bounded
    exact inputs.copy_disjoint address member index (by omega)
  · simpa only [putSliceFlushedCopyData] using
      (filled.counter_word inputs).trans (by split <;> rfl)
  · change current.regs.r10=UInt64.ofBitVec (base+2119808).toBitVec
    rw [filled.finalRegisters,filled.registers]
  · change current.regs.r9.toNat=remaining.size
    exact remainingSize.symm
  · change 0<remaining.size
    rw [remainingSize]
    exact remainingPositive
  · intro index bounded
    change index<remaining.size at bounded
    rw [remainingSize] at bounded
    have inside : index<payload.toList.length := by
      rw [Mochi.Impl.BA.length_toList,payloadSize]
      omega
    change ∃ previous : Int,
      Mem.loadInt current.dmem ((base+2119808).toBitVec+BitVec.ofNat 64 index) 1=some previous
    refine ⟨(payload.toList[index]!.toNat : Int),?_⟩
    exact put_slice_source_load current.dmem (base+2119808).toBitVec payload.toList payloadRead index inside

end Mochi.Machine.Mread
