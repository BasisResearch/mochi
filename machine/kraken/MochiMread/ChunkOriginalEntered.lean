import MochiMread.ChunkOriginalInputs
import MochiMread.PutSliceSmallBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- All declared original bytes survive the actual four entry PUSHs. -/
theorem PutSliceChunkEntered.original_frame {retained owned data current base stop bytes pending counter}
    (entered : PutSliceChunkEntered data current)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    ∀ address, owned address → current.dmem.get? address=data.dmem.get? address := by
  rw [entered.memory]
  exact put_slice_prologue_frame owned data inputs.separate

/-- The complete original counter word survives the actual large-chunk entry. -/
theorem PutSliceChunkEntered.counter_word {retained owned data current base stop bytes pending counter}
    (entered : PutSliceChunkEntered data current)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int) := by
  rw [entered.memory]
  have frame := put_slice_prologue_frame (PutSlicePreOwned owned base) data inputs.pre_separate
  rw [loadInt_frame _ 8 frame (fun index inside => Or.inr (Or.inr ⟨index,inside,rfl⟩))]
  exact inputs.counterWord

/-- The original pending-count load sees the exact represented buffer length. -/
theorem PutSliceChunkEntered.count_word {retained owned data current base stop bytes pending counter}
    (entered : PutSliceChunkEntered data current)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
  rw [loadInt_frame _ 8 (entered.original_frame inputs) inputs.countOwned]
  exact inputs.countWord

/-- All represented pending bytes remain loaded before the actual initial flush. -/
theorem PutSliceChunkEntered.pending_bytes {retained owned data current base stop bytes pending counter}
    (entered : PutSliceChunkEntered data current)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    BytesAt current.dmem (base+2119808).toBitVec pending.toList := by
  rw [entered.memory]
  apply bytesAt_frame (put_slice_prologue_frame (PutSlicePreOwned owned base) data inputs.pre_separate) _ inputs.prefixBytes
  intro index bounded
  exact Or.inr (Or.inl ⟨index,by
    have capacity := inputs.pendingBound
    have length := Mochi.Impl.BA.length_toList pending
    omega,rfl⟩)

/-- The original mapped source at the real R8 cursor represents exactly the old extraction. -/
theorem PutSliceChunkEntered.source_bytes {retained owned data current base stop bytes pending counter}
    (entered : PutSliceChunkEntered data current)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    BytesAt current.dmem current.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  have source := bytesAt_frame (entered.original_frame inputs)
    (fun index inside => inputs.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside)) inputs.source
  have selected := put_slice_source_bytes current.dmem data.regs.rdi.toBitVec bytes
    data.regs.rdx.toNat data.regs.rcx.toNat source inputs.lengthAdmitted inputs.offsetAdmitted
  have offset : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  simpa only [entered.registers,UInt64.toBitVec_add,offset] using selected

/-- The actual large-chunk entry retains every live caller field needed by the final POP sequence. -/
theorem PutSliceChunkEntered.pop_frame {data current}
    (entered : PutSliceChunkEntered data current) : PutSlicePopFrame data current := by
  refine ⟨entered.vectors,?_,?_,?_⟩
  all_goals simp only [entered.registers,put_slice_prologue_registers]

end Mochi.Machine.Mread
