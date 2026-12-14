import MochiMread.NumberReturnWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Normal native return represents the complete logical output and caller frame.
A failed write terminates with its exact observable stdout prefix. -/
def NumberResult (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (stderr : ByteArray) (expected : List UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧ final.world.output.stderr=stderr ∧
    (∃ value, ByteReturn owned caller value final.cpu) ∧ final.cpu.data.zmms=caller.zmms ∧
    ∃ pending : ByteArray, pending.size ≤ 65536 ∧
      Mem.loadInt final.cpu.data.dmem (base+2121456).toBitVec 8=some (pending.size : Int) ∧
      BytesAt final.cpu.data.dmem (base+2121488).toBitVec pending.toList ∧
      final.world.output.stdout.toList++pending.toList=expected) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=stderr ∧
    List.IsPrefix final.world.output.stdout.toList expected)

end Mochi.Machine.Mread
