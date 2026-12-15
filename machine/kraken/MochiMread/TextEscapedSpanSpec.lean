import MochiMread.TextEscapedCallerFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- A represented successful escape span is the same unchanged pure action for every output prefix. -/
theorem text_escaped_span_output_spec (tables : Mochi.Disk.R2.Read.T) (cell : Nat) (initial : ByteArray)
    (offset length : Nat) (flag : Bool)
    (escaped : cell/Mochi.Disk.R2.Read.esc%2==1)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : cell%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (logical : (Mochi.Disk.R2.Read.spanAt tables cell).run initial=(Except.ok (offset,length,flag),initial)) :
    ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset,length,flag),output) := by
  have specified := span_escape_valid_spec tables cell initial escaped countValid rowValid
  have values := Except.ok.inj (congrArg Prod.fst (logical.symm.trans specified))
  intro output
  have current := span_escape_valid_spec tables cell output escaped countValid rowValid
  simpa only [←values] using current

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_span_output_spec
