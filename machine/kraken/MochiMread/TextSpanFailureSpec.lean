import MochiMread.TextEscapedWholeSpan

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem read_bind_error {α β : Type} (action : Mochi.Disk.R2.Read.RM α)
    (continuation : α → Mochi.Disk.R2.Read.RM β) (output remaining : ByteArray) (error : Nat × String)
    (failed : action.run output=(Except.error error,remaining)) :
    (action >>= continuation).run output=(Except.error error,remaining) := by
  change (ExceptT.bindCont continuation (action.run output).1) (action.run output).2=_
  rw [failed]
  rfl

/-- The unchanged text action propagates the exact old span failure and output state. -/
theorem text_put_text_span_error_spec (tables : Mochi.Disk.R2.Read.T) (cell : Nat)
    (output remaining : ByteArray) (error : Nat × String)
    (failed : (Mochi.Disk.R2.Read.spanAt tables cell).run output=(Except.error error,remaining)) :
    (Mochi.Disk.R2.Read.putText tables cell).run output=(Except.error error,remaining) := by
  unfold Mochi.Disk.R2.Read.putText
  exact read_bind_error (Mochi.Disk.R2.Read.spanAt tables cell) _ output remaining error failed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.read_bind_error
#print axioms Mochi.Machine.Mread.text_put_text_span_error_spec
