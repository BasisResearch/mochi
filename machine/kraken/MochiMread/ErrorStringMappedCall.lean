import MochiMread.ErrorStringMappedSmall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted string CALL derives its return and buffers the entire fitting diagnostic source. -/
theorem die3_string_call_mapped_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorStringInputs owned data base text)
    (nonzero : ∀ byte, byte ∈ text → byte≠0) (fits : text.length≤65536) :
    Eventually errorMachine
      (ErrorStringMappedResult (ErrorFlushOwned owned data) (nearCallData data (base+28))
        (base+Int64.ofInt (-560)) (base+28) ByteArray.empty text ⟨initial,none⟩)
      ⟨⟨data,base+23⟩,⟨initial,none⟩⟩ := by
  obtain ⟨old,slot⟩ := inputs.slot
  have different : base+23≠base+Int64.ofInt (-560) := by
    intro same
    have bits := congrArg Int64.toBitVec same
    simp only [Int64.toBitVec_add] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : (23 : Int64).toBitVec≠(Int64.ofInt (-560)).toBitVec) impossible
  have entered : runsWith (optionalCpuEngine errorCpu) (base+Int64.ofInt (-560))
      (fun state => state.data=nearCallData data (base+28)) 1 ⟨data,base+23⟩ := by
    apply die3_call_23_exec _ error_scalar_executor data base (base+Int64.ofInt (-560))
      old 0 _ inputs.code different slot
    simp only [runsWith,↓reduceIte]
  have reached := error_cpu_block_world _ _ 1 _ ⟨initial,none⟩ rfl entered
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameData,sameWorld⟩
  change pc=base+Int64.ofInt (-560) at position
  subst pc
  change current=nearCallData data (base+28) at sameData
  subst current
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have memory := nearCallData_memory owned data (base+28) inputs.callSeparate
  have source : BytesAt (nearCallData data (base+28)).dmem
      (nearCallData data (base+28)).regs.rdi.toBitVec (text++[0]) :=
    bytesAt_frame memory inputs.sourceOwned inputs.source
  have completed := error_string_small_mapped_world (ErrorFlushOwned owned data) (nearCallData data (base+28))
    (base+Int64.ofInt (-560)) (base+28) (die3_string_resources owned data base text inputs)
    text ByteArray.empty initial (die3_string_pending owned data base text inputs) source
    (fun i bounded => Or.inl (inputs.sourceOwned i bounded)) nonzero (by simpa using fits)
  exact error_string_eventually _ _ completed

end Mochi.Machine.Mread
