import MochiMread.PutSliceFlushCount

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The source pointer advances by the copied chunk before the actual full-buffer guard. -/
theorem put_slice_source_dispatch_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[357,360,367] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.rcx+data.regs.r8} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rdx.toNat=65536 then 392 else 369)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+357⟩ := by
  refine runsWith_reader_scalar_step executor (outside 357 (by decide))
    (put_slice_flush_scalar_fetch_357 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 360 (by decide))
    (put_slice_flush_scalar_fetch_360 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 367 (by decide))
    (put_slice_flush_scalar_fetch_367 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rdx.toBitVec-65536#64=0#64 ↔ data.regs.rdx.toNat=65536 := by
    rw [bv_sub_zero_nat]
    rfl
  simp only [equal]
  by_cases full : data.regs.rdx.toNat=65536
  all_goals
    simp only [full,↓reduceIte,Effects.All]
    have next := resume
    simp only [full,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
