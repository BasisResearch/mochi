import MochiMread.PutSliceLargeReturnMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The successful body frame supplies all original-prologue callee registers for the real epilogue. -/
theorem put_slice_large_return_frame (data entered current : MachineData) (base : Int64) (counter : UInt64)
    (entry : PutSliceSmallEntered data base counter entered)
    (frame : WordFrame (putSliceClearedData entered base) current) :
    WordFrame {putSlicePrologueData data with dmem := current.dmem} current := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact frame.vectors.trans (entry.vectors.trans (put_slice_prologue_vectors data).symm)
  · simpa only [putSliceClearedData,entry.registers] using frame.stack
  · simpa only [putSliceClearedData,entry.registers] using frame.rbx
  · simpa only [putSliceClearedData,entry.registers] using frame.rbp
  · simpa only [putSliceClearedData,entry.registers] using frame.r12
  · simpa only [putSliceClearedData,entry.registers] using frame.r13
  · simpa only [putSliceClearedData,entry.registers] using frame.r14
  · simpa only [putSliceClearedData,entry.registers] using frame.r15

/-- The actual four POPs and RET return the empty represented buffer and exact updated touched count. -/
theorem put_slice_large_return_exec {retained owned data base stop bytes pending counter entered current}
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (entry : PutSliceSmallEntered data base counter entered)
    (frame : WordFrame (putSliceClearedData entered base) current) :
    runsWith (optionalCpuEngine errorCpu) stop
      (BufferedSliceReturn retained data base ByteArray.empty (counter.toNat+data.regs.rcx.toNat))
      5 ⟨current,base+631⟩ := by
  have originalFrame : ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
    rw [frame.memory]
    exact entry.large_cleared_original_frame inputs
  have savedFrame : ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
    rw [frame.memory]
    exact entry.large_cleared_saved_frame inputs
  have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    rw [frame.memory]
    apply put_slice_cleared_code
    exact bytesAt_frame (entry.large_original_frame inputs) inputs.codeOwned inputs.code
  have native := put_slice_saved_return_exec retained data current base stop originalFrame savedFrame
    (put_slice_large_return_frame data entered current base counter entry frame)
    inputs.stackOwned inputs.returnWord (by
      intro offset member
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) code
  apply runsWith_post_mono (h := native)
  intro final returned
  refine ⟨returned.1,returned.2.2,?_,?_,?_⟩
  · rw [returned.2.1,frame.memory]
    exact put_slice_cleared_count entered base
  · rw [returned.2.1,frame.memory]
    exact entry.large_cleared_counter_word inputs
  · intro index bounded
    simp only [Mochi.Impl.BA.length_toList,show ByteArray.empty.size=0 by decide] at bounded
    omega

end Mochi.Machine.Mread
