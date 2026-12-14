import MochiMread.NumberWriteLoop
import MochiMread.NumberPrepareWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu numberMachine

/-- The complete full-buffer write path handles every partial reply and reaches slot-zero insertion. -/
theorem put_number_full_buffer_world (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (resources : NumberFlushResources caller base payload)
    (count : caller.regs.rdx=65536)
    (buffer : caller.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (character : caller.regs.r9.toBitVec.take 8=byte.toBitVec) :
    Eventually numberMachine (NumberFlushResult caller base initial payload byte)
      ⟨⟨caller,base+200⟩,⟨initial,none⟩⟩ := by
  have prepared := put_number_write_prepare_world caller base ⟨initial,none⟩ rfl resources.code
  apply eventually_trans numberMachine _ _ _ prepared
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,memory,vectors,registers,sameWorld⟩
  change pc=base+227 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  dsimp only at memory vectors registers
  apply put_number_write_loop_world caller initial payload byte base resources
    65536 0 ⟨⟨current,base+227⟩,⟨initial,none⟩⟩ (by decide)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · exact ⟨⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩,by rw [registers]⟩
  · rw [registers]
  · rw [registers]
  · rw [registers,count]
    decide
  · simp only [registers,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  · simpa only [registers] using buffer
  · rw [registers]
  · simpa only [registers] using character
  · simpa only [Nat.zero_add] using resources.full.symm
  · simp only [List.take_zero,List.append_nil]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_full_buffer_world
