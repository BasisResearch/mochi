import MochiMread.NumberRepresentationSize

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- Two real instructions retain the current value and advance the next digit-store pointer. -/
theorem put_number_digit_prefix_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+80 ≠ stop ∧ base+83 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi,r8 := data.regs.r8+1} →
      runsWith execute stop post fuel ⟨current,base+87⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+80⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_number_original_fetch_80 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_number_original_fetch_83 data.dmem base code) ?_
  simp_mmap_at
  refine resume _ rfl rfl ?_
  rw [UInt64.add_comm]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_digit_prefix_exec
