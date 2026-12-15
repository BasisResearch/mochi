import MochiMread.ChunkEntry
import MochiMread.ChunkClear

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Native chunk count selected by the emitted conditional move. -/
def putSliceChunkWord (remaining : UInt64) : UInt64 :=
  if remaining.toNat≤262144 then remaining else 262144

/-- The emitted word equals the original C chunk bound expressed as a natural minimum. -/
theorem put_slice_chunk_word_toNat (remaining : UInt64) :
    (putSliceChunkWord remaining).toNat=min remaining.toNat 262144 := by
  by_cases fits : remaining.toNat≤262144
  · simp only [putSliceChunkWord,fits,↓reduceIte,Nat.min_eq_left fits]
  · have larger : 262144≤remaining.toNat := by omega
    simp only [putSliceChunkWord,fits,↓reduceIte,Nat.min_eq_right larger]
    rfl

/-- The concrete unsigned conditional move selects exactly the represented chunk word. -/
theorem put_slice_chunk_selected_bits (remaining : UInt64) :
    (if remaining.toNat<262144 ∨ remaining.toBitVec-262144#64=0#64
      then remaining.toBitVec else 262144#64)=(putSliceChunkWord remaining).toBitVec := by
  have equal : remaining.toBitVec-262144#64=0#64 ↔ remaining.toNat=262144 := by
    rw [bv_sub_zero_nat]
    rfl
  simp only [equal]
  by_cases fits : remaining.toNat≤262144
  · have condition : remaining.toNat<262144 ∨ remaining.toNat=262144 := by omega
    simp only [condition,putSliceChunkWord,fits,↓reduceIte]
  · have condition : ¬(remaining.toNat<262144 ∨ remaining.toNat=262144) := by omega
    simp only [condition,putSliceChunkWord,fits,↓reduceIte]
    rfl

/-- The six actual chunk-selection instructions preserve the source and derive the exact bounded request. -/
theorem put_slice_chunk_select_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[475,481,484,487,491,494] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rsi := data.regs.r8
        r12 := putSliceChunkWord data.regs.r9
        r10 := putSliceChunkWord data.regs.r9} →
      runsWith execute stop post fuel ⟨current,base+496⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+475⟩ := by
  refine runsWith_reader_scalar_step executor (outside 475 (by decide))
    (put_slice_chunk_scalar_fetch_475 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 481 (by decide))
    (put_slice_chunk_scalar_fetch_481 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 484 (by decide))
    (put_slice_chunk_scalar_fetch_484 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 487 (by decide))
    (put_slice_chunk_scalar_fetch_487 _ base code) ?_
  simp_mmap_at
  rw [put_slice_chunk_selected_bits]
  refine runsWith_reader_scalar_step executor (outside 491 (by decide))
    (put_slice_chunk_scalar_fetch_491 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 494 (by decide))
    (put_slice_chunk_scalar_fetch_494 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- Three actual register moves prepare the chunk loop's stdout write. -/
theorem put_slice_chunk_write_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[496,501,506] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 1,rdi := 1,rdx := data.regs.r10} →
      runsWith execute stop post fuel ⟨current,base+509⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+496⟩ := by
  refine runsWith_reader_scalar_step executor (outside 496 (by decide))
    (put_slice_chunk_scalar_fetch_496 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 501 (by decide))
    (put_slice_chunk_scalar_fetch_501 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 506 (by decide))
    (put_slice_chunk_scalar_fetch_506 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
