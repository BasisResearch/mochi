import MochiMread.BufferedAdviceCopyReady

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Inline writes and the post-flush tail retain every original owned byte after maintenance. -/
theorem PutSliceAdvisedFullCopyReady.original_frame
    {retained owned data entered before current base stop bytes pending counter initial}
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, owned address → current.dmem.get? address=data.dmem.get? address := by
  rw [ready.frame.memory,ready.start.memory]
  exact ready.start.entered.original_frame owned inputs.separate inputs.counterDisjoint

/-- Every original save word survives optional maintenance, the inline flush and its native tail. -/
theorem PutSliceAdvisedFullCopyReady.saved_frame
    {retained owned data entered before current base stop bytes pending counter initial}
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceSavedBytes data address → current.dmem.get? address=
      (putSlicePrologueData data).dmem.get? address := by
  rw [ready.frame.memory,ready.start.memory]
  exact ready.start.entered.saved_frame inputs.counterSeparate

/-- The exact touched word selected by maintenance remains readable after the full pending flush. -/
theorem PutSliceAdvisedFullCopyReady.counter_word
    {retained owned data entered before current base stop bytes pending counter initial}
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some (if (data.regs.rcx+counter).toNat≤262143 then ((data.regs.rcx+counter).toNat : Int) else 0) := by
  rw [ready.frame.memory,ready.start.memory]
  exact ready.start.entered.counter

/-- The full pending-count word stays readable until the real post-flush copy replaces it. -/
theorem PutSliceAdvisedFullCopyReady.count_word
    {retained owned data entered before current base stop bytes pending counter initial}
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
  rw [loadInt_frame _ 8 (ready.original_frame inputs) inputs.countOwned]
  exact inputs.countWord

/-- Every actual output-buffer destination stays mapped through maintenance and the inline flush. -/
theorem PutSliceAdvisedFullCopyReady.buffer_writable
    {retained owned data entered before current base stop bytes pending counter initial}
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ index, index<65536 → ∃ previous : Int,
      Mem.loadInt current.dmem ((base+2119808).toBitVec+BitVec.ofNat 64 index) 1=some previous := by
  intro index bounded
  obtain ⟨byte,loaded⟩ := inputs.bufferMapped index bounded
  refine ⟨(byte.toNat : Int),?_⟩
  rw [Mem.loadInt_one,ready.frame.memory,ready.start.memory,
    ready.start.entered.buffer_frame inputs.bufferSeparate index bounded,loaded]
  rfl

/-- The native full-buffer tail retains every register needed before the four restoring POPs. -/
theorem PutSliceAdvisedFullCopyReady.pop_frame {data entered before current base counter initial}
    (ready : PutSliceAdvisedFullCopyReady data entered before current base counter initial) :
    PutSlicePopFrame data current := by
  refine ⟨ready.frame.vectors.trans (ready.start.vectors.trans ready.start.entered.frame.vectors),?_,?_,?_⟩
  · calc
      current.regs.rsp=before.regs.rsp := ready.frame.stack
      _=entered.regs.rsp := by rw [ready.start.registers]
      _=(putSlicePrologueData data).regs.rsp := ready.start.entered.frame.stack
  · calc
      current.regs.r14=before.regs.r14 := ready.frame.r14
      _=entered.regs.r14 := by rw [ready.start.registers]
      _=data.regs.r14 := ready.start.entered.frame.r14
  · calc
      current.regs.r15=before.regs.r15 := ready.frame.r15
      _=entered.regs.r15 := by rw [ready.start.registers]
      _=data.regs.r15 := ready.start.entered.frame.r15

end Mochi.Machine.Mread
