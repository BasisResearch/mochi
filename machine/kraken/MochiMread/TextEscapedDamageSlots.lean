import MochiMread.TextEscapedSliceSlots
import MochiMread.TextEscapedLatinRejectedSafety

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The span CALL leaves a readable actual native return word. -/
theorem text_escaped_actual_call_word (data : MachineData) (base : Int64) :
    ∃ old, Mem.loadInt (textEscapedCallData data base).dmem
      (textEscapedCallData data base).regs.rsp.toBitVec 8=some old := by
  let entered := textPrologueData data
  let arguments := {entered with regs := {entered.regs with rsi := entered.regs.rsp,rdx := entered.regs.rsp+8}}
  obtain ⟨old,readable,_⟩ := nearCallData_returnPC arguments (base+397)
  exact ⟨old,readable⟩

/-- The saved words, decoded words and actual incoming span return word supply every rejected-slice PUSH/CALL slot. -/
theorem text_escaped_raw_damage_slots {owned : BitVec 64 → Prop} {data encoded : MachineData}
    {base pc : Int64} {offset length : Nat} {size pointer : UInt64} {final : MachineState}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length 0 ⟨encoded,pc⟩)
    (ready : TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final)
    (rbxOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index))
    (callOwned : ∀ index, index<8 →
      owned ((textEscapedCallData data base).regs.rsp.toBitVec+BitVec.ofNat 64 index)) :
    PutSliceStackWords final.data 5 := by
  have four := text_escaped_raw_slice_slots returned ready rbxOwned rbpOwned
  intro index inside
  by_cases small : index<4
  · exact four index small
  · have equal : index=4 := by omega
    subst index
    obtain ⟨old,readable⟩ := text_escaped_actual_call_word data base
    refine ⟨old,?_⟩
    change Mem.loadInt final.data.dmem (final.data.regs.rsp.toBitVec-40#64) 8=some old
    have stack := text_escaped_span_stack data base encoded returned.caller.stack
    have address : final.data.regs.rsp.toBitVec-40#64=(textEscapedCallData data base).regs.rsp.toBitVec := by
      rw [ready.2.2]
      change (encoded.regs.rsp+16+8+8).toBitVec-40#64=_
      rw [stack]
      change (((textPrologueData data).regs.rsp+16+8+8).toBitVec-40#64)=
        ((textPrologueData data).regs.rsp-8).toBitVec
      simp only [UInt64.toBitVec_add,UInt64.toBitVec_sub,BitVec.sub_eq_add_neg,
        BitVec.add_assoc]
      rfl
    rw [ready.1,address,loadInt_frame _ 8 returned.caller.memory callOwned]
    exact readable

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_actual_call_word
#print axioms Mochi.Machine.Mread.text_escaped_raw_damage_slots
