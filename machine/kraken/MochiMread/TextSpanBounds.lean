import MochiMread.TextEscapedMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem text_escaped_bit_spec (value : UInt64) (escaped : value.toBitVec.getLsbD 62=true) :
    value.toNat/Mochi.Disk.R2.Read.esc%2==1 := by
  have selected := text_cell_escape_bit value
  rw [escaped] at selected
  have numeric : value.toNat/Mochi.Disk.R2.Read.esc%2=1 := of_decide_eq_true selected.symm
  simp only [numeric,beq_self_eq_true]

/-- The unchanged admitted escaped-span action returns two representable native words. -/
theorem text_escaped_span_word_bounds (tables : Mochi.Disk.R2.Read.T) (cell : Nat) (output : ByteArray)
    (offset length : Nat) (flag : Bool)
    (escaped : cell/Mochi.Disk.R2.Read.esc%2==1)
    (countValid : Mochi.Disk.rdU64 tables.big 8≤if tables.big.size<16 then 0 else (tables.big.size-16)/8)
    (rowValid : cell%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)
    (logical : (Mochi.Disk.R2.Read.spanAt tables cell).run output=(Except.ok (offset,length,flag),output)) :
    offset<2^64 ∧ length<2^64 := by
  have specified := span_escape_valid_spec tables cell output escaped countValid rowValid
  have values := Except.ok.inj (congrArg Prod.fst (logical.symm.trans specified))
  have offsetValue : offset=Mochi.Disk.R2.Read.cell tables.big
      (2*(cell%Mochi.Disk.R2.Read.esc)) := congrArg Prod.fst values
  have lengthValue : length=Mochi.Disk.R2.Read.cell tables.big
      (2*(cell%Mochi.Disk.R2.Read.esc)+1)%Mochi.Disk.R2.Read.flagB :=
    congrArg (fun span : Nat×Nat×Bool => span.2.1) values
  rw [offsetValue,lengthValue]
  refine ⟨reader_line_cell_bound tables.big (2*(cell%Mochi.Disk.R2.Read.esc)),?_⟩
  have small := Nat.mod_lt (Mochi.Disk.R2.Read.cell tables.big (2*(cell%Mochi.Disk.R2.Read.esc)+1))
    (by decide : 0<Mochi.Disk.R2.Read.flagB)
  change _<2^63 at small
  omega

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_bit_spec
#print axioms Mochi.Machine.Mread.text_escaped_span_word_bounds
