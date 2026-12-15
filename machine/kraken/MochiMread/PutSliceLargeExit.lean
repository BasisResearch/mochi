import MochiMread.PutSliceLargeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The inline error path prepares the actual exit_group(3) boundary. -/
theorem put_slice_large_direct_exit_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [813,815,820,825] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 231,rdi := 3,rsi := 0,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+828⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+813⟩ := by
  refine runsWith_reader_scalar_step executor (outside 813 (by decide))
    (put_slice_large_scalar_fetch_813 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 815 (by decide))
    (put_slice_large_scalar_fetch_815 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 820 (by decide))
    (put_slice_large_scalar_fetch_820 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 825 (by decide))
    (put_slice_large_scalar_fetch_825 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The inline error path prepares the actual exit_group(3) boundary. -/
theorem put_slice_large_pending_exit_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [714,716,721,726] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 231,rdi := 3,rsi := 0,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+729⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+714⟩ := by
  refine runsWith_reader_scalar_step executor (outside 714 (by decide))
    (put_slice_large_scalar_fetch_714 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 716 (by decide))
    (put_slice_large_scalar_fetch_716 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 721 (by decide))
    (put_slice_large_scalar_fetch_721 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 726 (by decide))
    (put_slice_large_scalar_fetch_726 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
