import MochiMread.ErrorByteFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The five fixed-suffix instructions and actual newline CALL produce the exact pending diagnostic. -/
theorem die3_fixed_suffix_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (world : ProcessWorld)
    (live : world.status=none) (inputs : ErrorByteInputs owned data base payload)
    (second : data.regs.r12=0) (third : data.regs.rbx=0) :
    Eventually errorMachine (ErrorSuffixResult owned data base payload world)
      ⟨⟨data,base+28⟩,world⟩ := by
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with rdi := 10}
  have prepared : runsWith (optionalCpuEngine errorCpu) (base+59) post 5 ⟨data,base+28⟩ := by
    apply die3_fixed_suffix_exec _ error_scalar_executor data base (base+59) 0 post inputs.code (by
      intro offset member
      have bound : offset<59 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 59 (by omega) (by decide) (by omega)) second third
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := error_cpu_block_world _ _ 5 _ world live prepared
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+59 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.zmms=data.zmms ∧
    current.regs={data.regs with rdi := 10} at facts
  obtain ⟨memory,vectors,registers⟩ := facts
  have ready := ErrorByteInputs.readOnly owned data current base payload inputs memory (by rw [registers])
  have completed := die3_byte_call_world owned current base payload world live ready
  apply eventually_weaken errorMachine _ _ _ ?_ completed
  rintro final ⟨position,sameWorld,returned,sameVectors,count,bytes⟩
  have frame := error_call_return_frame owned current (base+64) _ final.cpu ready.callSeparate returned sameVectors
  refine ⟨position,sameWorld,?_,count,?_⟩
  · refine ⟨⟨rfl,frame.registers.vectors.trans vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · simpa only [registers] using frame.registers.stack
    · simpa only [registers] using frame.registers.rbx
    · simpa only [registers] using frame.registers.rbp
    · simpa only [registers] using frame.registers.r12
    · simpa only [registers] using frame.registers.r13
    · simpa only [registers] using frame.registers.r14
    · simpa only [registers] using frame.registers.r15
    · intro address member
      exact (frame.memory address member).trans (congrArg (fun mem => mem.get? address) memory)
  · simpa only [registers,show (10 : UInt64).toUInt8=10 by rfl] using bytes

end Mochi.Machine.Mread
