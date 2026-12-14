import MochiMread.ErrorSuffix

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The fixed suffix, newline CALL and full native stderr loop realize the exact diagnostic bytes. -/
theorem die3_suffix_write_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorByteInputs owned data base payload)
    (codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (second : data.regs.r12=0) (third : data.regs.rbx=0)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [109,131,148] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually errorMachine (ErrorWriteResult data initial (payload.push 10))
      ⟨⟨data,base+28⟩,⟨initial,none⟩⟩ := by
  have suffix := die3_fixed_suffix_world owned data base payload ⟨initial,none⟩ rfl inputs second third
  apply eventually_trans errorMachine _ _ _ suffix
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameWorld,frame,count,bytes⟩
  change pc=base+64 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have resources : ErrorWriteResources current base (payload.push 10) := by
    refine ⟨bytesAt_frame frame.memory codeOwned inputs.code,bytes,?_,admission⟩
    rw [ByteArray.size_push]
    have bound := inputs.short
    omega
  have positive : 0<(payload.push 10).size := by rw [ByteArray.size_push]; omega
  have word : Mem.loadInt current.dmem (base+2121056).toBitVec 8=some ((payload.push 10).size : Int) := by
    simpa only [ByteArray.size_push] using count
  have completed := error_write_nonempty_world current initial (payload.push 10) base resources word positive
  apply eventually_weaken errorMachine _ _ _ ?_ completed
  intro final result
  have savedStatus : current.regs.rbp=data.regs.rbp := frame.registers.rbp
  simpa only [ErrorWriteResult,die3ExitStatus,savedStatus] using result

end Mochi.Machine.Mread
