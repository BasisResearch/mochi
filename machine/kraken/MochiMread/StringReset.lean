import MochiMread.StringLoopCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The successful full-buffer path selects slot zero and the new count one. -/
theorem put_string_reset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [114,116,121] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 0,rdx := 1} →
      runsWith execute stop post fuel ⟨current,base+55⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+114⟩ := by
  refine runsWith_reader_scalar_step executor (outside 114 (by decide))
    (put_string_fetch_114 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 116 (by decide))
    (put_string_fetch_116 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 121 (by decide))
    (put_string_fetch_121 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The source-pointer increment is shared by the nonfull and flushed-buffer paths. -/
theorem put_string_source_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+55 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+1} →
      runsWith execute stop post fuel ⟨current,base+59⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+55⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_string_fetch_55 data.dmem base code) ?_
  simp_mmap_at
  refine resume _ rfl rfl ?_
  rw [UInt64.add_comm]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_reset_exec
#print axioms Mochi.Machine.Mread.put_string_source_advance_exec
