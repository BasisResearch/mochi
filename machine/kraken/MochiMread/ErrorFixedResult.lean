import MochiMread.ErrorFlushToString

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Complete fixed diagnostic output, or the exact stdout/stderr prefix before an I/O failure. -/
def ErrorFixedResult (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (text : List UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.world.status=some (die3ExitStatus caller) ∧
    final.world.output.stdout.toList=initial.stdout.toList++payload.toList ∧
    final.world.output.stderr.toList=initial.stderr.toList++(text++[10])) ∨
  (final.world.status=some 3 ∧
    final.world.output.stdout.toList=initial.stdout.toList++payload.toList ∧
    ∃ sent, sent≤text.length+1 ∧
      final.world.output.stderr.toList=initial.stderr.toList++(text++[10]).take sent) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++payload.toList.take sent)

/-- A completed native diagnostic retains the exact bytes and original requested status. -/
theorem error_fixed_text_result (caller : MachineData) (initial output : OutputWorld)
    (payload : ByteArray) (text : List UInt8) (final : WorldState ProcessWorld)
    (stdout : output.stdout.toList=initial.stdout.toList++payload.toList)
    (stderr : output.stderr=initial.stderr)
    (result : ErrorTextWriteResult caller output text final) :
    ErrorFixedResult caller initial payload text final := by
  rcases result with ⟨status,sameStdout,bytes⟩ | ⟨status,sameStdout,sent,bound,bytes⟩
  · exact Or.inl ⟨status,(congrArg ByteArray.toList sameStdout).trans stdout,by simpa only [stderr] using bytes⟩
  · exact Or.inr (Or.inl ⟨status,(congrArg ByteArray.toList sameStdout).trans stdout,
      sent,bound,by simpa only [stderr] using bytes⟩)

end Mochi.Machine.Mread
