import MochiMread.NumberWitness

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Every returning native decimal call realizes the unchanged Lean string-output action on the exact native value. -/
theorem put_number_result_refines (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray)
    (final : WorldState ProcessWorld)
    (result : NumberResult owned caller base stop initial.stderr
      (initial.stdout.toList++payload.toList++(toString caller.regs.rdi.toNat).toUTF8.toList) final)
    (live : final.world.status=none) :
    final.cpu.pc=stop ∧ final.world.output.stderr=initial.stderr ∧
      ∃ pending : ByteArray, pending.size ≤ 65536 ∧
        Mem.loadInt final.cpu.data.dmem (base+2121456).toBitVec 8=some (pending.size : Int) ∧
        BytesAt final.cpu.data.dmem (base+2121488).toBitVec pending.toList ∧
        (Mochi.Disk.R2.Read.putS (toString caller.regs.rdi.toNat)).run (initial.stdout++payload)=
          (Except.ok (),final.world.output.stdout++pending) := by
  rcases result with normal | failed
  · obtain ⟨position,status,stderr,frame,vectors,pending,bound,count,buffer,represented⟩ := normal
    refine ⟨position,stderr,pending,bound,count,buffer,?_⟩
    apply flush_put_spec
    simpa only [Mochi.Impl.BA.toList_append] using represented
  · have impossible : (none : Option Nat)=some 3 := live.symm.trans failed.1
    cases impossible

/-- Every returning decimal call retains selected original RAM, vectors and the complete System V caller frame. -/
theorem put_number_result_frame (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray)
    (final : WorldState ProcessWorld)
    (result : NumberResult owned caller base stop initial.stderr
      (initial.stdout.toList++payload.toList++(toString caller.regs.rdi.toNat).toUTF8.toList) final)
    (live : final.world.status=none) :
    (∃ value : UInt8, ByteReturn owned caller value final.cpu) ∧ final.cpu.data.zmms=caller.zmms := by
  rcases result with normal | failed
  · exact ⟨normal.2.2.2.1,normal.2.2.2.2.1⟩
  · have impossible : (none : Option Nat)=some 3 := live.symm.trans failed.1
    cases impossible

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_result_refines
#print axioms Mochi.Machine.Mread.put_number_result_frame
