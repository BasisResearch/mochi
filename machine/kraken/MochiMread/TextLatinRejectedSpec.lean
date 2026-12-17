import MochiMread.TextLatinSourceRejected

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Either rejected Latin source bound selects the unchanged text action's exact damaged-table failure. -/
theorem text_put_text_latin_rejected_spec (tables : Mochi.Disk.R2.Read.T) (cell offset length : Nat)
    (output : ByteArray)
    (span : ∀ pending : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run pending=
      (Except.ok (offset,length,true),pending))
    (invalid : tables.obj.size<length ∨ tables.obj.size-length<offset) :
    (Mochi.Disk.R2.Read.putText tables cell).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  have exactSpan : Mochi.Disk.R2.Read.spanAt tables cell=pure (offset,length,true) := by
    funext pending
    exact span pending
  rw [Mochi.Disk.R2.Read.putText,exactSpan]
  change (if length>tables.obj.size ∨ offset>tables.obj.size-length then
    (Mochi.Disk.R2.Read.damaged : Mochi.Disk.R2.Read.RM Unit)
    else Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1
      (tables.obj.extract offset (offset+length)))).run output=_
  rw [if_pos invalid]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_put_text_latin_rejected_spec
