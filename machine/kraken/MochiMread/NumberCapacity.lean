import MochiMread.NumberOutputStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real capacity comparison selects insertion or the full-buffer write path. -/
theorem put_number_capacity_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+159 ≠ stop ∧ base+166 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rdx=65536 then 200 else 168)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+159⟩ := by
  have equal : (data.regs.rdx.toBitVec-65536#64=0#64) ↔ data.regs.rdx=65536 := by
    rw [bv_sub_zero_nat]
    exact UInt64.toNat_inj
  refine runsWith_reader_scalar_step executor outside.1 (put_number_original_fetch_159 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_number_original_fetch_166 data.dmem base code) ?_
  simp_mmap_at
  simp only [equal]
  by_cases full : data.regs.rdx=65536
  · rw [if_pos full]
    simp only [Effects.All]
    rw [if_pos full] at resume
    exact resume _ rfl rfl rfl
  · rw [if_neg full]
    simp only [Effects.All]
    rw [if_neg full] at resume
    exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_capacity_exec
