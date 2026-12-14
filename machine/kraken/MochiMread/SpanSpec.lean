import MochiMread.SpanArithmetic

namespace Mochi.Machine.Mread
open Mochi.Disk
set_option maxHeartbeats 100000

/-- The original escaped-span success leaves the original output exactly intact. -/
theorem span_escape_valid_spec (tables : R2.Read.T) (cell : Nat) (output : ByteArray)
    (escaped : cell/R2.Read.esc%2==1)
    (countValid : rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : cell%R2.Read.esc<rdU64 tables.big 8/2) :
    (R2.Read.spanAt tables cell).run output=
      (Except.ok (R2.Read.cell tables.big (2*(cell%R2.Read.esc)),
        R2.Read.cell tables.big (2*(cell%R2.Read.esc)+1)%R2.Read.flagB,
        R2.Read.cell tables.big (2*(cell%R2.Read.esc)+1)/R2.Read.flagB%2==1),output) := by
  have countGuard : ¬(if tables.big.size<16 then 0 else (tables.big.size-16)/8)<rdU64 tables.big 8 := by omega
  have rowGuard : ¬cell%R2.Read.esc≥rdU64 tables.big 8/2 := by omega
  simp [R2.Read.spanAt,R2.Read.rows,escaped,countGuard,rowGuard]
  rfl

/-- A damaged count is rejected by the unchanged Lean read before either output store. -/
theorem span_escape_count_error_spec (tables : R2.Read.T) (cell : Nat) (output : ByteArray)
    (escaped : cell/R2.Read.esc%2==1)
    (invalid : (if tables.big.size<16 then 0 else (tables.big.size-16)/8)<rdU64 tables.big 8) :
    (R2.Read.spanAt tables cell).run output=
      (Except.error (4,R2.Read.damagedMsg),output) := by
  simp [R2.Read.spanAt,R2.Read.rows,R2.Read.damaged,escaped,invalid]
  rfl

/-- A row beyond the admitted count is rejected by the unchanged Lean read. -/
theorem span_escape_row_error_spec (tables : R2.Read.T) (cell : Nat) (output : ByteArray)
    (escaped : cell/R2.Read.esc%2==1)
    (countValid : rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (invalid : cell%R2.Read.esc≥rdU64 tables.big 8/2) :
    (R2.Read.spanAt tables cell).run output=
      (Except.error (4,R2.Read.damagedMsg),output) := by
  have countGuard : ¬(if tables.big.size<16 then 0 else (tables.big.size-16)/8)<rdU64 tables.big 8 := by omega
  simp [R2.Read.spanAt,R2.Read.rows,R2.Read.damaged,escaped,countGuard,invalid]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_escape_valid_spec
#print axioms Mochi.Machine.Mread.span_escape_count_error_spec
#print axioms Mochi.Machine.Mread.span_escape_row_error_spec
