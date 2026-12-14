import MochiMread.StringMachine

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The actual byte test reaches RET for NUL and the next capacity guard otherwise. -/
theorem put_string_tail_world (data : MachineData) (base : Int64) (byte : UInt8)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+(if byte=0 then 128 else 79) ∧
        final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs=data.regs ∧ final.world=world) ⟨⟨data,base+74⟩,world⟩ := by
  let target := base+(if byte=0 then 128 else 79)
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧
    state.data.zmms=data.zmms ∧ state.data.regs=data.regs
  have completed : runsWith (optionalCpuEngine stringCpu) target post 2 ⟨data,base+74⟩ := by
    rw [string_cpu_eq]
    apply put_string_tail_branch_exec data base target byte 0 post code (by
      by_cases zero : byte=0
      · simp only [target,zero,↓reduceIte]
        exact ⟨relative_pc_ne base 74 128 (by decide) (by decide) (by decide),
          relative_pc_ne base 77 128 (by decide) (by decide) (by decide)⟩
      · simp only [target,zero,↓reduceIte]
        exact ⟨relative_pc_ne base 74 79 (by decide) (by decide) (by decide),
          relative_pc_ne base 77 79 (by decide) (by decide) (by decide)⟩) character
    intro current memory vectors registers
    simp only [target,runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := string_cpu_block_world target post 2 ⟨data,base+74⟩ world live completed
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  exact ⟨position,memory,vectors,registers,sameWorld⟩

/-- The actual RET restores the caller frame and retains every protected source and code byte. -/
theorem put_string_return_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+128 ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (frame : WordFrame {caller with dmem := data.dmem} data)
    (kept : ∀ address, owned address → data.dmem.get? address=caller.dmem.get? address) :
    Eventually stringMachine
      (fun final => final.cpu.pc=stop ∧ final.world=world ∧
        ByteReturn owned caller data.regs.rax.toUInt8 final.cpu ∧ final.cpu.data.zmms=caller.zmms)
      ⟨⟨data,base+128⟩,world⟩ := by
  have returned := put_string_return_exec (optionalCpuEngine stringCpu) string_scalar_executor
    data base stop code outside returnWord
  have reached := string_cpu_block_world stop _ 1 ⟨data,base+128⟩ world live returned
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,result,sameWorld⟩
  have byteReturn := ByteReturn.ofWord owned result
  refine ⟨position,sameWorld,⟨byteReturn.value,?_,?_,byteReturn.rbx.trans frame.rbx,
    byteReturn.rbp.trans frame.rbp,byteReturn.r12.trans frame.r12,byteReturn.r13.trans frame.r13,
    byteReturn.r14.trans frame.r14,byteReturn.r15.trans frame.r15⟩,result.2.2.1.trans frame.vectors⟩
  · intro address member
    exact (byteReturn.memory address member).trans (kept address member)
  · simpa only [frame.stack] using byteReturn.stack

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_tail_world
#print axioms Mochi.Machine.Mread.put_string_return_world
