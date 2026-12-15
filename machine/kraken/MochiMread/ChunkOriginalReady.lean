import MochiMread.ChunkOriginalEntered
import MochiMread.ChunkPendingComplete
import MochiMread.ChunkClear
import MochiMread.ChunksComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The original entry and pending flush followed by the actual pending-count clear. -/
structure PutSliceChunkOriginalReady (data entered current : MachineData) (base : Int64) : Prop where
  entry : PutSliceChunkEntered data entered
  memory : current.dmem=Mem.storeInt entered.dmem (base+2119776).toBitVec 8 0
  caller : PutSlicePopFrame data current
  source : current.regs.r8=data.regs.rdi+data.regs.rdx
  length : current.regs.r9=data.regs.rcx

/-- The real native count clear retains the original caller frame and the entire selected source cursor. -/
theorem put_slice_chunk_original_ready_exec
    {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (entry : PutSliceChunkEntered data entered) (frame : WordFrame entered current)
    (r8 : current.regs.r8=entered.regs.r8) (r9 : current.regs.r9=entered.regs.r9) :
    runsWith (optionalCpuEngine errorCpu) (base+475)
      (fun final => PutSliceChunkOriginalReady data entered final.data base) 1 ⟨current,base+464⟩ := by
  have original := entry.original_frame inputs
  have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    rw [frame.memory]
    exact bytesAt_frame original inputs.codeOwned inputs.code
  have countWord : Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
    rw [frame.memory]
    exact entry.count_word inputs
  apply put_slice_chunk_clear_count_exec (optionalCpuEngine errorCpu) error_scalar_executor current base (base+475)
    (pending.size : Int) 0 _ code (relative_pc_ne base 464 475 (by decide) (by decide) (by decide)) countWord
  intro cleared memory vectors registers
  apply runsWith_stop (optionalCpuEngine errorCpu) (base+475)
    (fun final => PutSliceChunkOriginalReady data entered final.data base) 0 ⟨cleared,base+475⟩ rfl
  refine ⟨entry,?_,?_,?_,?_⟩
  · simpa only [frame.memory] using memory
  · refine ⟨vectors.trans (frame.vectors.trans entry.pop_frame.vectors),?_,?_,?_⟩
    · simpa only [registers] using frame.stack.trans entry.pop_frame.stack
    · simpa only [registers] using frame.r14.trans entry.pop_frame.r14
    · simpa only [registers] using frame.r15.trans entry.pop_frame.r15
  · rw [registers,r8,entry.registers]
  · rw [registers,r9,entry.registers]

/-- The actual count clear retains every declared original caller byte. -/
theorem PutSliceChunkOriginalReady.original_frame {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    ∀ address, retained address → current.dmem.get? address=data.dmem.get? address := by
  intro address member
  rw [ready.memory]
  exact (Mem.get?_storeInt_of_ne entered.dmem (base+2119776).toBitVec address 8 0
    (inputs.countDisjoint address member)).trans
    (ready.entry.original_frame inputs address (inputs.retainedOwned address member))

/-- All four original PUSH words survive the real pending-count clear. -/
theorem PutSliceChunkOriginalReady.saved_frame {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceSavedBytes data address → current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address saved
  rw [ready.memory]
  exact (Mem.get?_storeInt_of_ne entered.dmem (base+2119776).toBitVec address 8 0
    (fun slot inside => put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate
      address ((base+2119776).toBitVec+BitVec.ofNat 64 slot) saved (Or.inl (inputs.countOwned slot inside)))).trans
    (by rw [ready.entry.memory])

/-- The full exact code quote survives the actual count store. -/
theorem PutSliceChunkOriginalReady.code {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
  rw [ready.memory]
  exact put_slice_wide_cleared_code entered base
    (bytesAt_frame (ready.entry.original_frame inputs) inputs.codeOwned inputs.code)

/-- The actual cleared count word represents an empty pending buffer. -/
theorem PutSliceChunkOriginalReady.count_word {data entered current base}
    (ready : PutSliceChunkOriginalReady data entered current base) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some 0 := by
  rw [ready.memory]
  exact put_slice_wide_cleared_count entered base

/-- The initial touched counter survives the disjoint pending-count store. -/
theorem PutSliceChunkOriginalReady.counter_word {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int) := by
  have same : Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      Mem.loadInt entered.dmem (base+2119552).toBitVec 8 := by
    rw [ready.memory]
    apply Mem.loadInt_congr
    intro index within
    apply Mem.get?_storeInt_of_ne
    intro slot inside
    exact (inputs.counterDisjoint _ (inputs.countOwned slot inside) index within).symm
  rw [same]
  exact ready.entry.counter_word inputs

end Mochi.Machine.Mread
