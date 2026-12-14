import MochiMread.StringWitness

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Every returning string call realizes the unchanged Lean byte-output action. -/
theorem put_string_result_refines (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload text : ByteArray)
    (final : WorldState ProcessWorld)
    (result : StringResult owned caller base stop initial.stderr
      (initial.stdout.toList++payload.toList++text.toList) final)
    (live : final.world.status=none) :
    final.cpu.pc=stop ∧ final.world.output.stderr=initial.stderr ∧
      ∃ pending : ByteArray, pending.size ≤ 65536 ∧
        Mem.loadInt final.cpu.data.dmem (base+2121616).toBitVec 8=some (pending.size : Int) ∧
        BytesAt final.cpu.data.dmem (base+2121648).toBitVec pending.toList ∧
        (Mochi.Disk.R2.Read.put text).run (initial.stdout++payload)=
          (Except.ok (),final.world.output.stdout++pending) := by
  rcases result with normal | failed
  · obtain ⟨position,status,stderr,frame,vectors,pending,bound,count,buffer,represented⟩ := normal
    refine ⟨position,stderr,pending,bound,count,buffer,?_⟩
    apply flush_put_spec
    simpa only [Mochi.Impl.BA.toList_append] using represented
  · have impossible : (none : Option Nat)=some 3 := live.symm.trans failed.1
    cases impossible

/-- Every returning call retains selected RAM, vectors and the System V caller frame. -/
theorem put_string_result_frame (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload text : ByteArray)
    (final : WorldState ProcessWorld)
    (result : StringResult owned caller base stop initial.stderr
      (initial.stdout.toList++payload.toList++text.toList) final)
    (live : final.world.status=none) :
    (∃ value : UInt8, ByteReturn owned caller value final.cpu) ∧ final.cpu.data.zmms=caller.zmms := by
  rcases result with normal | failed
  · exact ⟨normal.2.2.2.1,normal.2.2.2.2.1⟩
  · have impossible : (none : Option Nat)=some 3 := live.symm.trans failed.1
    cases impossible

/-- The original Lean string operation is obtained through its unchanged UTF-8 byte encoding. -/
theorem put_string_result_refines_string (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray) (text : String)
    (final : WorldState ProcessWorld)
    (result : StringResult owned caller base stop initial.stderr
      (initial.stdout.toList++payload.toList++text.toUTF8.toList) final)
    (live : final.world.status=none) :
    ∃ pending : ByteArray, pending.size ≤ 65536 ∧
      Mem.loadInt final.cpu.data.dmem (base+2121616).toBitVec 8=some (pending.size : Int) ∧
      BytesAt final.cpu.data.dmem (base+2121648).toBitVec pending.toList ∧
      (Mochi.Disk.R2.Read.putS text).run (initial.stdout++payload)=
        (Except.ok (),final.world.output.stdout++pending) := by
  exact (put_string_result_refines owned caller base stop initial payload text.toUTF8 final result live).2.2

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_result_refines
#print axioms Mochi.Machine.Mread.put_string_result_frame
#print axioms Mochi.Machine.Mread.put_string_result_refines_string
