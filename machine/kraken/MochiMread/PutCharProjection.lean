import MochiMread.PutCharComplete

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- A returning character call represents the unchanged Lean output action. -/
theorem put_char_result_refines (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (final : WorldState ProcessWorld)
    (result : PutCharResult owned caller base stop initial payload byte final)
    (live : final.world.status=none) :
    final.cpu.pc=stop ∧ final.world.output.stderr=initial.stderr ∧
      ∃ pending : ByteArray, pending.size ≤ 65536 ∧
        Mem.loadInt final.cpu.data.dmem (base+2121184).toBitVec 8=some (pending.size : Int) ∧
        BytesAt final.cpu.data.dmem (base+2121216).toBitVec pending.toList ∧
        (Mochi.Disk.R2.Read.put ⟨#[byte]⟩).run (initial.stdout++payload)=
          (Except.ok (),final.world.output.stdout++pending) := by
  rcases result with normal | failed
  · exact ⟨normal.1,normal.2.2.1,normal.2.2.2.2.2⟩
  · have impossible : (none : Option Nat)=some 3 := live.symm.trans failed.1
    cases impossible

/-- Every returning call retains protected RAM, vectors and the System V frame. -/
theorem put_char_result_frame (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray) (byte : UInt8)
    (final : WorldState ProcessWorld)
    (result : PutCharResult owned caller base stop initial payload byte final)
    (live : final.world.status=none) :
    (∃ value : UInt8, ByteReturn owned caller value final.cpu) ∧
      final.cpu.data.zmms=caller.zmms := by
  rcases result with normal | failed
  · exact ⟨normal.2.2.2.1,normal.2.2.2.2.1⟩
  · have impossible : (none : Option Nat)=some 3 := live.symm.trans failed.1
    cases impossible

end Mochi.Machine.Mread.Syscall
