import MochiMread.NumberBufferLoads
import MochiMread.StringByteResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- One actual numeric source byte is buffered exactly, or the process exits after an exact output prefix. -/
def NumberByteResult (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (stderr : ByteArray) (expected rest : List UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+190 ∧ final.world.status=none ∧ final.world.output.stderr=stderr ∧
    ∃ payload : ByteArray, NumberBufferInput owned caller base rest payload final.cpu.data ∧
      final.world.output.stdout.toList++payload.toList++rest=expected) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=stderr ∧
    List.IsPrefix final.world.output.stdout.toList expected)

end Mochi.Machine.Mread
