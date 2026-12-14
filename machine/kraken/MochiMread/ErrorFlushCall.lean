import MochiMread.ErrorFlushInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted flush CALL pushes its actual return word and executes the whole native helper. -/
theorem die3_flush_call_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload) :
    Eventually errorMachine
      (FlushR8Result (ErrorFlushOwned owned data) (nearCallData data (base+20))
        (base+Int64.ofInt (-832)) (base+20) initial payload)
      ⟨⟨data,base+15⟩,⟨initial,none⟩⟩ := by
  obtain ⟨old,slot⟩ := inputs.slot
  have different : base+15≠base+Int64.ofInt (-832) := by
    intro same
    have bits := congrArg Int64.toBitVec same
    simp only [Int64.toBitVec_add] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : (15 : Int64).toBitVec≠(Int64.ofInt (-832)).toBitVec) impossible
  have entered : runsWith (optionalCpuEngine errorCpu) (base+Int64.ofInt (-832))
      (fun state => state.data=nearCallData data (base+20)) 1 ⟨data,base+15⟩ := by
    apply die3_call_15_exec _ error_scalar_executor data base (base+Int64.ofInt (-832))
      old 0 _ inputs.code different slot
    simp only [runsWith,↓reduceIte]
  have reached := error_cpu_block_world _ _ 1 _ ⟨initial,none⟩ rfl entered
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameData,sameWorld⟩
  change pc=base+Int64.ofInt (-832) at position
  subst pc
  change current=nearCallData data (base+20) at sameData
  subst current
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact flush_r8_error_world (ErrorFlushOwned owned data) (nearCallData data (base+20))
    initial payload (base+Int64.ofInt (-832)) (base+20) (die3_flush_resources owned data base payload inputs)

/-- Every CPU or Linux prefix of the actual CALL and flush is safe. -/
theorem die3_flush_call_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload) :
    ∀ count, safePrefix errorMachine
      (FlushR8Result (ErrorFlushOwned owned data) (nearCallData data (base+20))
        (base+Int64.ofInt (-832)) (base+20) initial payload) count
      ⟨⟨data,base+15⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (die3_flush_call_world owned data base payload initial inputs)

/-- The actual flush CALL has an inhabited native return or exact I/O failure result. -/
theorem die3_flush_call_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload) :
    ∃ final, FlushR8Result (ErrorFlushOwned owned data) (nearCallData data (base+20))
      (base+Int64.ofInt (-832)) (base+20) initial payload final :=
  error_eventually_witness _ _ (die3_flush_call_world owned data base payload initial inputs)

end Mochi.Machine.Mread
