import MochiMread.ChunkFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The inline error path prepares the actual exit_group(3) boundary. -/
theorem put_slice_chunk_output_exit_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [638,640,645,650] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 231,rdi := 3,rsi := 0,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+653⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+638⟩ := by
  refine runsWith_reader_scalar_step executor (outside 638 (by decide))
    (put_slice_chunk_scalar_fetch_638 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 640 (by decide))
    (put_slice_chunk_scalar_fetch_640 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 645 (by decide))
    (put_slice_chunk_scalar_fetch_645 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 650 (by decide))
    (put_slice_chunk_scalar_fetch_650 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
