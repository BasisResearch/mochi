import MochiMread.StringAdvance

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- Read-only loop branches retain both source bytes and the exact pending output. -/
theorem StringLoopInput.readOnly {owned : BitVec 64 → Prop} {caller before after : MachineData}
    {base : Int64} {text : List UInt8} {payload : ByteArray}
    (input : StringLoopInput owned caller base text payload before)
    (frame : WordFrame before after) (registers : after.regs=before.regs) :
    StringLoopInput owned caller base text payload after := by
  refine ⟨input.pending.readOnly frame,?_,?_,?_,?_,?_,?_⟩
  · simpa only [frame.memory,registers] using input.source
  · simpa only [registers] using input.sourceOwned
  · simpa only [registers] using input.count
  · simpa only [registers] using input.descriptor
  · simpa only [registers] using input.buffer
  · simpa only [registers] using input.character

/-- The real capacity branch retains the complete string-loop representation. -/
theorem put_string_capacity_input_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (text : List UInt8) (payload : ByteArray) (world : ProcessWorld) (live : world.status=none)
    (input : StringLoopInput owned caller base text payload data) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+(if data.regs.rdx=65536 then 88 else 48) ∧
        StringLoopInput owned caller base text payload final.cpu.data ∧
        final.cpu.data.regs=data.regs ∧ final.world=world) ⟨⟨data,base+79⟩,world⟩ := by
  have reached := put_string_capacity_world data base world live (resources.currentCode input.pending.frame)
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,frame,registers,sameWorld⟩
  exact ⟨position,input.readOnly frame registers,registers,sameWorld⟩

/-- The real next-byte branch reaches RET or the next capacity guard with the exact remaining source. -/
theorem put_string_tail_input_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (text : List UInt8) (payload : ByteArray) (world : ProcessWorld) (live : world.status=none)
    (input : StringLoopInput owned caller base text payload data) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+(if text.headD 0=0 then 128 else 79) ∧
        StringLoopInput owned caller base text payload final.cpu.data ∧ final.world=world)
      ⟨⟨data,base+74⟩,world⟩ := by
  have reached := put_string_tail_world data base (text.headD 0) world live
    (resources.currentCode input.pending.frame) input.character
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,memory,vectors,registers,sameWorld⟩
  have frame : WordFrame data final.cpu.data :=
    ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  exact ⟨position,input.readOnly frame registers,sameWorld⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringLoopInput.readOnly
#print axioms Mochi.Machine.Mread.put_string_capacity_input_world
#print axioms Mochi.Machine.Mread.put_string_tail_input_world
