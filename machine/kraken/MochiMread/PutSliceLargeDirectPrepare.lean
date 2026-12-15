import MochiMread.PutSliceLargeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Three actual moves prepare a direct write from the current mapped-source cursor. -/
theorem put_slice_large_direct_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[784,787,790] → base+.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi,rsi := data.regs.r8,rdx := data.regs.r9} →
      runsWith execute stop post fuel ⟨current,base+793⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+784⟩ := by
  refine runsWith_reader_scalar_step executor (outside 784 (by decide))
    (put_slice_large_scalar_fetch_784 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 787 (by decide))
    (put_slice_large_scalar_fetch_787 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 790 (by decide))
    (put_slice_large_scalar_fetch_790 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The real cursor updates select another direct write or the native return branch. -/
theorem put_slice_large_direct_retry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[800,803,806] → base+.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+data.regs.rax,r9 := data.regs.r9-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.r9.toBitVec-data.regs.rax.toBitVec=0#64 then 808 else 784)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+800⟩ := by
  refine runsWith_reader_scalar_step executor (outside 800 (by decide))
    (put_slice_large_scalar_fetch_800 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 803 (by decide))
    (put_slice_large_scalar_fetch_803 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 806 (by decide))
    (put_slice_large_scalar_fetch_806 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl (by rw [UInt64.add_comm data.regs.rax data.regs.r8])

/-- The real final direct-write branch reaches the shared four-POP epilogue. -/
theorem put_slice_large_return_jump_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+808≠stop)
    (resume : runsWith execute stop post fuel ⟨data,base+631⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+808⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_large_scalar_fetch_808 _ base code) ?_
  simp_mmap_at
  exact resume

end Mochi.Machine.Mread
