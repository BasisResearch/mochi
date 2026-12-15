import MochiMread.TextEscapedSavedWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem SpanReturn.textRbxWord {owned : BitVec 64 → Prop} {data current : MachineData}
    {base pc : Int64} {offset length : Nat} {flag : UInt64}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length flag ⟨current,pc⟩)
    (wordOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index)) :
    Mem.loadInt current.dmem (current.regs.rsp+16).toBitVec 8=some (data.regs.rbx.toNat : Int) := by
  rw [text_escaped_span_stack data base current returned.caller.stack,
    loadInt_frame _ 8 returned.caller.memory wordOwned]
  exact text_escaped_saved_rbx_word data base

theorem SpanReturn.textRbpWord {owned : BitVec 64 → Prop} {data current : MachineData}
    {base pc : Int64} {offset length : Nat} {flag : UInt64}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length flag ⟨current,pc⟩)
    (wordOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index)) :
    Mem.loadInt current.dmem (current.regs.rsp+24).toBitVec 8=some (data.regs.rbp.toNat : Int) := by
  rw [text_escaped_span_stack data base current returned.caller.stack,
    loadInt_frame _ 8 returned.caller.memory wordOwned]
  exact text_escaped_saved_rbp_word data base

/-- The real incoming text return word survives the prologue, span CALL and complete native callee. -/
theorem SpanReturn.textReturnWord {owned : BitVec 64 → Prop} {data current : MachineData}
    {base pc stop : Int64} {offset length : Nat} {flag : UInt64}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length flag ⟨current,pc⟩)
    (wordOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+32).toBitVec+BitVec.ofNat 64 index))
    (original : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    Mem.loadInt current.dmem (current.regs.rsp+32).toBitVec 8=some stop.toInt := by
  rw [text_escaped_span_stack data base current returned.caller.stack,
    loadInt_frame _ 8 returned.caller.memory wordOwned,text_escaped_caller_return_word]
  exact original

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.SpanReturn.textRbxWord
#print axioms Mochi.Machine.Mread.SpanReturn.textRbpWord
#print axioms Mochi.Machine.Mread.SpanReturn.textReturnWord
