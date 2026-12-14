import MochiMread.SpanCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The exact emitted register-only REX.W BTR RDX,63 encoding. -/
def decodeSpanReset : List UInt8 → Option (List UInt8)
  | 0x48::0x0f::0xba::0xf2::0x3f::tail => some tail
  | _ => none

/-- BTR clears the selected native bit and retains its old value in CF.
OF, SF, AF and PF range over their undefined values. ZF is conservatively allowed
either value, so every proved postcondition includes the currently specified preserved ZF. -/
def spanBitResetInstruction (state : MachineState) : Effects :=
  .require_exec_access ⟨state.pc,state.pc+5⟩ fun _ =>
    .undefined fun flags : StatusFlags => .done
      ⟨{ state.data with
        regs := {state.data.regs with rdx := UInt64.ofBitVec (state.data.regs.rdx.toBitVec &&& 0x7fffffffffffffff#64)}
        status := {flags with cf := state.data.regs.rdx.toBitVec.msb} },state.pc+5⟩

theorem span_reset_decodes : decodeSpanReset [0x48,0x0f,0xba,0xf2,0x3f]=some [] := rfl

theorem span_reset_reject_width : decodeSpanReset [0x0f,0xba,0xf2,0x3f]=none := rfl

theorem span_reset_reject_register : decodeSpanReset [0x48,0x0f,0xba,0xf3,0x3f]=none := rfl

theorem span_reset_reject_group : decodeSpanReset [0x48,0x0f,0xba,0xea,0x3f]=none := rfl

theorem span_reset_reject_bit : decodeSpanReset [0x48,0x0f,0xba,0xf2,0x3e]=none := rfl

/-- Clearing bit63 is precisely the original Lean remainder below the flag bit. -/
theorem span_reset_word_value (value : UInt64) :
    (value.toBitVec &&& 0x7fffffffffffffff#64).toNat=value.toNat%2^63 := by
  simp only [BitVec.toNat_and,UInt64.toNat_toBitVec]
  change value.toNat &&& (2^63-1)=value.toNat%2^63
  exact Nat.and_two_pow_sub_one_eq_mod value.toNat 63

/-- Every successful BTR effect retains complete RAM, vectors and every other register. -/
theorem span_reset_effect (data : MachineData) (pc : Int64) :
    (spanBitResetInstruction ⟨data,pc⟩).All
      (fun final => final.pc=pc+5 ∧ final.data.dmem=data.dmem ∧ final.data.zmms=data.zmms ∧
        final.data.regs={data.regs with rdx := UInt64.ofBitVec (data.regs.rdx.toBitVec &&& 0x7fffffffffffffff#64)} ∧
        final.data.status.cf=data.regs.rdx.toBitVec.msb) := by
  simp [spanBitResetInstruction,Effects.All]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_reset_decodes
#print axioms Mochi.Machine.Mread.span_reset_reject_width
#print axioms Mochi.Machine.Mread.span_reset_reject_register
#print axioms Mochi.Machine.Mread.span_reset_reject_group
#print axioms Mochi.Machine.Mread.span_reset_reject_bit
#print axioms Mochi.Machine.Mread.span_reset_word_value
#print axioms Mochi.Machine.Mread.span_reset_effect
