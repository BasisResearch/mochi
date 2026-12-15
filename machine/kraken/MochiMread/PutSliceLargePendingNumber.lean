import MochiMread.PutSliceLargeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The inline retry restores write's syscall number from the stdout descriptor. -/
theorem put_slice_large_pending_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+704 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+707⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+704⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_large_scalar_fetch_704 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
