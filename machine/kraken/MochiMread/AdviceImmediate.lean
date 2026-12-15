import MochiMread.AdviceCount

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual immediate MOV establishes MADV_DONTNEED without changing the comparison flags. -/
theorem put_slice_advice_immediate_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+171≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := 4} → current.status=data.status →
      runsWith execute stop post fuel ⟨current,base+176⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+171⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_advice_scalar_fetch_171 _ base code) ?_
  simp_mmap_at
  apply resume <;> rfl

end Mochi.Machine.Mread
