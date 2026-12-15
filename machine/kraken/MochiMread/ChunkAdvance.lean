import MochiMread.ChunkSelect
import MochiMread.PutSliceFlushCopy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual outer-loop source advance and remaining-count branch select another chunk or the saved caller return. -/
theorem put_slice_chunk_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[619,622,625] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+data.regs.r12,r9 := data.regs.r9-data.regs.r12} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.r9.toBitVec-data.regs.r12.toBitVec=0#64 then 631 else 475)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+619⟩ := by
  refine runsWith_reader_scalar_step executor (outside 619 (by decide))
    (put_slice_chunk_scalar_fetch_619 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 622 (by decide))
    (put_slice_chunk_scalar_fetch_622 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 625 (by decide))
    (put_slice_chunk_scalar_fetch_625 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl (by rw [UInt64.add_comm data.regs.r12 data.regs.r8])

/-- The exact native selected word is positive, bounded and strictly decreases the outer loop's natural remaining count. -/
theorem put_slice_chunk_progress (remaining : UInt64) (positive : 0<remaining.toNat) :
    0<(putSliceChunkWord remaining).toNat ∧
    (putSliceChunkWord remaining).toNat≤remaining.toNat ∧
    (remaining-putSliceChunkWord remaining).toNat=remaining.toNat-(putSliceChunkWord remaining).toNat ∧
    (remaining-putSliceChunkWord remaining).toNat<remaining.toNat := by
  have exactWord := put_slice_chunk_word_toNat remaining
  have selectedPositive : 0<(putSliceChunkWord remaining).toNat := by
    rw [exactWord]
    omega
  have selectedBound : (putSliceChunkWord remaining).toNat≤remaining.toNat := by
    rw [exactWord]
    exact Nat.min_le_left _ _
  exact ⟨selectedPositive,selectedBound,flush_remaining_progress remaining
    (putSliceChunkWord remaining) selectedPositive selectedBound⟩

end Mochi.Machine.Mread
