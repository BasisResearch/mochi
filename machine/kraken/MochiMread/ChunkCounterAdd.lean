import MochiMread.ChunkFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual counter ADD updates RAX while admitting every modeled arithmetic flag choice. -/
theorem put_slice_chunk_counter_add_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+531≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.r12+data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+534⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+531⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_chunk_scalar_fetch_531 _ base code) ?_
  simp_mmap_at
  apply resume <;> rfl

end Mochi.Machine.Mread
