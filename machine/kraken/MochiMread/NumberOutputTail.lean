import MochiMread.NumberCapacity

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual pointer comparison selects the next source byte or the saved-register return tail. -/
theorem put_number_output_tail_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+190 ≠ stop ∧ base+193 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r8=data.regs.r10 then 195 else 155)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+190⟩ := by
  have equal : (data.regs.r8.toBitVec-data.regs.r10.toBitVec=0#64) ↔ data.regs.r8=data.regs.r10 := by
    rw [bv_sub_zero_nat]
    exact UInt64.toNat_inj
  refine runsWith_reader_scalar_step executor outside.1 (put_number_original_fetch_190 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_number_original_fetch_193 data.dmem base code) ?_
  simp_mmap_at
  simp only [equal]
  by_cases finished : data.regs.r8=data.regs.r10
  · simp only [finished,↓reduceIte,Effects.All]
    rw [if_pos finished] at resume
    exact resume _ rfl rfl rfl
  · simp only [finished,↓reduceIte,Effects.All]
    rw [if_neg finished] at resume
    exact resume _ rfl rfl rfl

/-- The shared flushed-buffer path executes its actual descending source-pointer update. -/
theorem put_number_source_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+175 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8-1} →
      runsWith execute stop post fuel ⟨current,base+179⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+175⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_175 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_output_tail_exec
#print axioms Mochi.Machine.Mread.put_number_source_advance_exec
