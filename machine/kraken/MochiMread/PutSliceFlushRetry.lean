import MochiMread.PutSliceFlushPrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The three actual inline retry instructions advance the pointer and remaining count. -/
theorem put_slice_flush_retry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [430,433,436] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 then 438 else 416)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+430⟩ := by
  refine runsWith_reader_scalar_step executor (outside 430 (by decide))
    (put_slice_flush_scalar_fetch_430 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 433 (by decide))
    (put_slice_flush_scalar_fetch_433 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 436 (by decide))
    (put_slice_flush_scalar_fetch_436 data.dmem base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl (by rw [UInt64.add_comm data.regs.rax data.regs.rsi])

end Mochi.Machine.Mread
