import MochiMread.AdviceLargeResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Clearing the pending count retains declared original bytes after either maintenance branch. -/
theorem PutSliceDispatchComplete.large_cleared_original_frame
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter) :
    ∀ address, retained address → (putSliceWideClearedData final.cpu.data base).dmem.get? address=
      data.dmem.get? address := by
  intro address member
  exact (Mem.get?_storeInt_of_ne final.cpu.data.dmem (base+2119776).toBitVec address 8 0
    (inputs.countDisjoint address member)).trans
    (completed.original_frame owned inputs.separate inputs.counterDisjoint address (inputs.retainedOwned address member))

/-- All four original save words survive the direct body's pending-count clear. -/
theorem PutSliceDispatchComplete.large_cleared_saved_frame
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceSavedBytes data address → (putSliceWideClearedData final.cpu.data base).dmem.get? address=
      (putSlicePrologueData data).dmem.get? address := by
  intro address saved
  exact (Mem.get?_storeInt_of_ne final.cpu.data.dmem (base+2119776).toBitVec address 8 0
    (fun slot within => put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate
      address ((base+2119776).toBitVec+BitVec.ofNat 64 slot) saved
      (Or.inl (inputs.countOwned slot within)))).trans
    (completed.saved_frame inputs.counterSeparate address saved)

/-- The pending-count clear retains the exact counter selected by the real tick branch. -/
theorem PutSliceDispatchComplete.large_cleared_counter_word
    {retained owned data base stop bytes pending counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt (putSliceWideClearedData final.cpu.data base).dmem (base+2119552).toBitVec 8=
      some ((if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0) : Int) := by
  have same : Mem.loadInt (putSliceWideClearedData final.cpu.data base).dmem (base+2119552).toBitVec 8=
      Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8 := by
    apply Mem.loadInt_congr
    intro index within
    apply Mem.get?_storeInt_of_ne
    intro slot inside
    exact (inputs.counterDisjoint ((base+2119776).toBitVec+BitVec.ofNat 64 slot)
      (inputs.countOwned slot inside) index within).symm
  rw [same,completed.counter]

/-- The direct body retains the exact sufficient caller frame for the real four POPs. -/
theorem put_slice_advised_large_return_frame (data before current : MachineData) (base : Int64)
    (entry : PutSlicePopFrame data before)
    (frame : WordFrame (putSliceWideClearedData before base) current) :
    PutSlicePopFrame data current :=
  ⟨frame.vectors.trans entry.vectors,frame.stack.trans entry.stack,
   frame.r14.trans entry.r14,frame.r15.trans entry.r15⟩

/-- The actual POPs and RET return the original caller and the post-maintenance physical counter. -/
theorem put_slice_advised_large_return_exec
    {retained owned data base stop bytes pending counter world entered current}
    (inputs : PutSliceAdvisedLargeInputs retained owned data base stop bytes pending counter)
    (entry : PutSliceDispatchComplete data base counter world entered)
    (frame : WordFrame (putSliceWideClearedData entered.cpu.data base) current) :
    runsWith (optionalCpuEngine errorCpu) stop
      (BufferedSliceReturn retained data base ByteArray.empty
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toNat else 0))
      5 ⟨current,base+631⟩ := by
  have original : ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
    rw [frame.memory]
    exact entry.large_cleared_original_frame inputs
  have saved : ∀ address, PutSliceSavedBytes data address → current.dmem.get? address=
      (putSlicePrologueData data).dmem.get? address := by
    rw [frame.memory]
    exact entry.large_cleared_saved_frame inputs
  have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    rw [frame.memory]
    exact put_slice_wide_cleared_code entered.cpu.data base
      (entry.code_preserved owned inputs.code inputs.codeOwned inputs.separate)
  have native := put_slice_advice_saved_return_exec retained data current base stop original saved
    (put_slice_advised_large_return_frame data entered.cpu.data current base entry.frame frame)
    inputs.stackOwned inputs.returnWord (by
      intro offset member
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) code
  apply runsWith_post_mono (h := native)
  intro final returned
  refine ⟨returned.1,returned.2.2,?_,?_,?_⟩
  · rw [returned.2.1,frame.memory]
    exact put_slice_wide_cleared_count entered.cpu.data base
  · rw [returned.2.1,frame.memory]
    exact (entry.large_cleared_counter_word inputs).trans (by split <;> rfl)
  · intro index inside
    simp only [Mochi.Impl.BA.length_toList,show ByteArray.empty.size=0 by decide] at inside
    omega

end Mochi.Machine.Mread
