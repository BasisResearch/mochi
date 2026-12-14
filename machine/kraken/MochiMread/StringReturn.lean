import MochiMread.StringResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- A real RET restores the original caller after any number of buffered stores. -/
theorem StringFrame.returned {owned : BitVec 64 → Prop} {caller current : MachineData}
    {value : UInt64} {final : MachineState} (frame : StringFrame owned caller current)
    (result : U8Result current value final) :
    ByteReturn owned caller value.toUInt8 final ∧ final.data.zmms=caller.zmms := by
  have returned := ByteReturn.ofWord owned result
  refine ⟨⟨returned.value,?_,?_,returned.rbx.trans frame.registers.rbx,
    returned.rbp.trans frame.registers.rbp,returned.r12.trans frame.registers.r12,
    returned.r13.trans frame.registers.r13,returned.r14.trans frame.registers.r14,
    returned.r15.trans frame.registers.r15⟩,result.2.2.1.trans frame.registers.vectors⟩
  · intro address member
    exact (returned.memory address member).trans (frame.memory address member)
  · simpa only [frame.registers.stack] using returned.stack

/-- The actual return realizes the complete output equation with its exact remaining native buffer. -/
theorem put_string_pending_return_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (output : OutputWorld) (payload stderr : ByteArray) (expected : List UInt8)
    (pending : StringPending owned caller base payload data)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList=expected) :
    Eventually stringMachine (StringResult owned caller base stop stderr expected)
      ⟨⟨data,base+128⟩,⟨output,none⟩⟩ := by
  have completed := put_string_return_exec (optionalCpuEngine stringCpu) string_scalar_executor data base stop
    (resources.currentCode pending.frame) (resources.outside 128 (by decide))
    (resources.currentReturn pending.frame)
  have reached := string_cpu_block_world stop _ 1 ⟨data,base+128⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,result,sameWorld⟩
  have callerReturn := pending.frame.returned result
  apply Or.inl
  refine ⟨position,?_,?_,⟨data.regs.rax.toUInt8,callerReturn.1⟩,callerReturn.2,
    payload,pending.bound,?_,?_,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact errorStream
  · rw [result.2.1]
    exact pending.count
  · rw [result.2.1]
    exact pending.readable
  · rw [sameWorld]
    exact represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringFrame.returned
#print axioms Mochi.Machine.Mread.put_string_pending_return_world
