import MochiMread.TextDiagnosticStringWrite

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_die3_flush_call_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload) :
    Eventually textMachine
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
  have reached := text_error_cpu_block_world _ _ 1 _ ⟨initial,none⟩ rfl entered
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameData,sameWorld⟩
  change pc=base+Int64.ofInt (-832) at position
  subst pc
  change current=nearCallData data (base+20) at sameData
  subst current
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact text_flush_r8_complete_world (ErrorFlushOwned owned data) (nearCallData data (base+20))
    initial payload (base+Int64.ofInt (-832)) (base+20) (die3_flush_resources owned data base payload inputs)

theorem text_die3_flush_call_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload) :
    ∀ count, safePrefix textMachine
      (FlushR8Result (ErrorFlushOwned owned data) (nearCallData data (base+20))
        (base+Int64.ofInt (-832)) (base+20) initial payload) count
      ⟨⟨data,base+15⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_die3_flush_call_world owned data base payload initial inputs)

theorem text_die3_flush_call_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload) :
    ∃ final, FlushR8Result (ErrorFlushOwned owned data) (nearCallData data (base+20))
      (base+Int64.ofInt (-832)) (base+20) initial payload final :=
  text_eventually_witness _ _ (text_die3_flush_call_world owned data base payload initial inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_die3_flush_call_world
#print axioms Mochi.Machine.Mread.text_die3_flush_call_safe
#print axioms Mochi.Machine.Mread.text_die3_flush_call_witness
