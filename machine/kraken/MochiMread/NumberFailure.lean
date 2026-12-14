import MochiMread.NumberResponse

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual failure instructions prepare exit_group(3) with zero ancillary arguments. -/
theorem put_number_exit_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [251,253,258,263] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := 0,rax := 231,rdi := 3,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+266⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+251⟩ := by
  refine runsWith_reader_scalar_step executor (outside 251 (by decide))
    (put_number_original_fetch_251 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 253 (by decide))
    (put_number_original_fetch_253 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 258 (by decide))
    (put_number_original_fetch_258 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 263 (by decide))
    (put_number_original_fetch_263 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_exit_prepare_exec
