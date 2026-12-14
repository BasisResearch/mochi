import MochiMread.StringInputFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- One source byte reaches the next-byte test with its logical output retained, or exits on a prefix. -/
def StringByteResult (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (stderr : ByteArray) (expected rest : List UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+74 ∧ final.world.status=none ∧ final.world.output.stderr=stderr ∧
    ∃ pending : ByteArray, StringLoopInput owned caller base rest pending final.cpu.data ∧
      final.world.output.stdout.toList++pending.toList++rest=expected) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=stderr ∧
    List.IsPrefix final.world.output.stdout.toList expected)

/-- Pending-buffer push and source consumption preserve the complete logical output equation. -/
theorem put_string_push_equation (output : ByteArray) (payload : ByteArray) (byte : UInt8)
    (rest expected : List UInt8)
    (represented : output.toList++payload.toList++(byte::rest)=expected) :
    output.toList++(payload.push byte).toList++rest=expected := by
  simpa only [Mochi.Impl.BA.toList_push,List.append_assoc,List.singleton_append] using represented

/-- A failed full-buffer write has emitted an exact prefix of the complete expected string. -/
theorem put_string_failure_prefix (initial output payload : ByteArray) (text expected : List UInt8)
    (sent : Nat) (trace : output.toList=initial.toList++payload.toList.take sent)
    (represented : initial.toList++payload.toList++text=expected) :
    List.IsPrefix output.toList expected := by
  refine ⟨payload.toList.drop sent++text,?_⟩
  rw [trace,←represented]
  rw [List.append_assoc,←List.append_assoc (payload.toList.take sent),List.take_append_drop]
  simp only [List.append_assoc]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_push_equation
#print axioms Mochi.Machine.Mread.put_string_failure_prefix
