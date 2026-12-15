import MochiMread.TextLatinRejectedOffset
import MochiMread.TextRawSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- An admitted Latin span selects exactly the old decoder and its old output action. -/
theorem text_put_text_latin_spec (tables : Mochi.Disk.R2.Read.T) (cell offset length : Nat)
    (span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset,length,true),output))
    (lengthBound : length≤tables.obj.size) (offsetBound : offset≤tables.obj.size-length) :
    Mochi.Disk.R2.Read.putText tables cell=
      Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 (tables.obj.extract offset (offset+length))) := by
  have exactSpan : Mochi.Disk.R2.Read.spanAt tables cell=pure (offset,length,true) := by
    funext output
    exact span output
  rw [Mochi.Disk.R2.Read.putText,exactSpan]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  change (if length>tables.obj.size ∨ offset>tables.obj.size-length then _ else _)=_
  rw [if_neg (by omega)]

/-- Either native rejected bound selects the unchanged damaged-table action. -/
theorem text_put_text_latin_damage_spec (tables : Mochi.Disk.R2.Read.T) (cell offset length : Nat)
    (span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset,length,true),output))
    (invalid : length>tables.obj.size ∨ offset>tables.obj.size-length) :
    Mochi.Disk.R2.Read.putText tables cell=Mochi.Disk.R2.Read.damaged := by
  have exactSpan : Mochi.Disk.R2.Read.spanAt tables cell=pure (offset,length,true) := by
    funext output
    exact span output
  rw [Mochi.Disk.R2.Read.putText,exactSpan]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  change (if length>tables.obj.size ∨ offset>tables.obj.size-length then _ else _)=_
  rw [if_pos invalid]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_put_text_latin_spec
#print axioms Mochi.Machine.Mread.text_put_text_latin_damage_spec
