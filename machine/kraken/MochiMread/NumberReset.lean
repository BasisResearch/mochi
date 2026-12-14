import MochiMread.NumberLoopCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The successful full-buffer path selects slot zero and the new count one. -/
theorem put_number_reset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [242,244,249] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 0,rdx := 1} →
      runsWith execute stop post fuel ⟨current,base+175⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+242⟩ := by
  refine runsWith_reader_scalar_step executor (outside 242 (by decide))
    (put_number_original_fetch_242 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 244 (by decide))
    (put_number_original_fetch_244 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 249 (by decide))
    (put_number_original_fetch_249 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_reset_exec
