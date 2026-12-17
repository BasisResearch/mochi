import MochiMread.TextDiagnosticStringLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_error_string_pending_return_mapped_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (payload : ByteArray) (text : List UInt8) (pending : ByteArray) (world : ProcessWorld)
    (live : world.status=none)
    (buffer : StringPending owned caller base pending data)
    (represented : pending.toList=payload.toList++text) :
    Eventually textMachine (ErrorStringMappedResult owned caller base stop payload text world)
      ⟨⟨data,base+128⟩,world⟩ := by
  have completed := put_string_return_exec (optionalCpuEngine stringCpu) string_scalar_executor data base stop
    (resources.currentCode buffer.frame) (resources.outside 128 (by decide))
    (resources.currentReturn buffer.frame)
  have reached := text_string_cpu_block_world stop _ 1 ⟨data,base+128⟩ world live completed
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,result,sameWorld⟩
  have callerReturn := buffer.frame.returned result
  constructor
  · refine ⟨position,sameWorld,⟨data.regs.rax.toUInt8,callerReturn.1⟩,callerReturn.2,
      pending,buffer.bound,?_,?_,represented⟩
    · rw [result.2.1]
      exact buffer.count
    · rw [result.2.1]
      exact buffer.readable
  · intro i bounded
    rw [result.2.1]
    exact buffer.mapped i bounded

theorem text_error_string_ready_return_mapped_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (payload : ByteArray) (text : List UInt8) (world : ProcessWorld)
    (live : world.status=none) (ready : WorldState ProcessWorld)
    (represented : ErrorStringReady owned caller base payload text world ready) :
    Eventually textMachine (ErrorStringMappedResult owned caller base stop payload text world) ready := by
  rcases ready with ⟨⟨current,pc⟩,currentWorld⟩
  obtain ⟨position,sameWorld,pending,input,bytes⟩ := represented
  change pc=base+128 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  exact text_error_string_pending_return_mapped_world owned caller current base stop resources payload text pending
    world live input.pending bytes

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_error_string_pending_return_mapped_world
#print axioms Mochi.Machine.Mread.text_error_string_ready_return_mapped_world
