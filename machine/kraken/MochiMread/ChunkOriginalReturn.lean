import MochiMread.ChunkOriginalSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Every retained original caller byte survives all repeated-chunk counter stores. -/
theorem PutSliceChunksSuccess.original_frame
    {retained owned data entered current base stop bytes pending counter initial payload final}
    (success : PutSliceChunksSuccess current base initial payload final)
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    ∀ address, retained address → final.cpu.data.dmem.get? address=data.dmem.get? address := by
  intro address member
  exact (success.memory.outside address (inputs.counterDisjoint address (inputs.retainedOwned address member))).trans
    (ready.original_frame inputs address member)

/-- All original saved register bytes survive every repeated native chunk and advice iteration. -/
theorem PutSliceChunksSuccess.saved_frame
    {retained owned data entered current base stop bytes pending counter initial payload final}
    (success : PutSliceChunksSuccess current base initial payload final)
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceSavedBytes data address → final.cpu.data.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address saved
  exact (success.memory.outside address (fun slot inside =>
    put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address
      ((base+2119552).toBitVec+BitVec.ofNat 64 slot) saved (Or.inr (Or.inr ⟨slot,inside,rfl⟩)))).trans
    (ready.saved_frame inputs address saved)

/-- Repeated native touched stores retain the physically empty pending-count word. -/
theorem PutSliceChunksSuccess.count_word
    {retained owned data entered current base stop bytes pending counter initial payload final}
    (success : PutSliceChunksSuccess current base initial payload final)
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt final.cpu.data.dmem (base+2119776).toBitVec 8=some 0 := by
  have same : Mem.loadInt final.cpu.data.dmem (base+2119776).toBitVec 8=
      Mem.loadInt current.dmem (base+2119776).toBitVec 8 := by
    apply Mem.loadInt_congr
    intro index within
    exact success.memory.outside _ (inputs.counterDisjoint _ (inputs.countOwned index within))
  rw [same]
  exact ready.count_word

/-- Only the live stack, vector and R14/R15 fields are needed after the original saved words have been framed. -/
theorem PutSliceChunksSuccess.pop_frame
    {data entered current base initial payload final}
    (success : PutSliceChunksSuccess current base initial payload final)
    (ready : PutSliceChunkOriginalReady data entered current base) :
    PutSlicePopFrame data final.cpu.data :=
  ⟨success.vectors.trans ready.caller.vectors,success.stack.trans ready.caller.stack,
   success.r14.trans ready.caller.r14,success.r15.trans ready.caller.r15⟩

/-- All four actual POPs and RET restore the original caller with an empty physical buffer and bounded counter. -/
theorem put_slice_chunks_original_return_exec
    {retained owned data entered current base stop bytes pending counter initial payload final}
    (success : PutSliceChunksSuccess current base initial payload final)
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (nextCounter : UInt64)
    (counterWord : Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=some (nextCounter.toNat : Int)) :
    runsWith (optionalCpuEngine errorCpu) stop
      (BufferedSliceReturn retained data base ByteArray.empty nextCounter.toNat)
      5 ⟨final.cpu.data,base+631⟩ := by
  have code := success.memory.code (ready.code inputs)
  have native := put_slice_advice_saved_return_exec retained data final.cpu.data base stop
    (success.original_frame ready inputs) (success.saved_frame ready inputs)
    (success.pop_frame ready) inputs.stackOwned inputs.returnWord (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega) code
  apply runsWith_post_mono (h := native)
  intro returned physical
  refine ⟨physical.1,physical.2.2,?_,?_,?_⟩
  · rw [physical.2.1]
    exact success.count_word ready inputs
  · rw [physical.2.1]
    exact counterWord
  · intro index inside
    simp only [Mochi.Impl.BA.length_toList,show ByteArray.empty.size=0 by decide] at inside
    omega

end Mochi.Machine.Mread
