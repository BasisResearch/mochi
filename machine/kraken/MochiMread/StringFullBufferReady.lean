import MochiMread.StringWriteLoopReady
import MochiMread.StringPrepareWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The complete full-buffer write path handles every partial reply and reaches slot-zero insertion. -/
theorem put_string_full_buffer_ready_world (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (resources : StringFlushResources caller base payload)
    (descriptor : caller.regs.rdi=1) (count : caller.regs.rdx=65536)
    (buffer : caller.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : caller.regs.r9.toBitVec.take 8=byte.toBitVec) :
    Eventually stringMachine (StringFlushReady caller base initial payload byte)
      ⟨⟨caller,base+88⟩,⟨initial,none⟩⟩ := by
  have prepared := put_string_write_prepare_world caller base ⟨initial,none⟩ rfl resources.code
  apply eventually_trans stringMachine _ _ _ prepared
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,memory,vectors,registers,sameWorld⟩
  change pc=base+99 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  dsimp only at memory vectors registers
  apply put_string_write_loop_ready_world caller initial payload byte base resources
    65536 0 ⟨⟨current,base+99⟩,⟨initial,none⟩⟩ (by decide)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · exact ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  · rw [registers]
    exact descriptor
  · rw [registers]
    exact descriptor
  · rw [registers,count]
    decide
  · simp only [registers,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  · simpa only [registers] using buffer
  · rw [registers]
  · simpa only [registers] using character
  · simpa only [Nat.zero_add] using resources.full.symm
  · simp only [List.take_zero,List.append_nil]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_full_buffer_ready_world
