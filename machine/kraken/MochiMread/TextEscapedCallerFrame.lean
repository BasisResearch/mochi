import MochiMread.TextEscapedEncodingWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem SpanReturn.textOffsetWord {owned : BitVec 64 → Prop} {data current : MachineData}
    {base pc : Int64} {offset length : Nat} {flag : UInt64}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length flag ⟨current,pc⟩) :
    Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some (offset : Int) := by
  rw [text_escaped_span_stack data base current returned.caller.stack]
  exact returned.offsetWord

theorem SpanReturn.textLengthWord {owned : BitVec 64 → Prop} {data current : MachineData}
    {base pc : Int64} {offset length : Nat} {flag : UInt64}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length flag ⟨current,pc⟩) :
    Mem.loadInt current.dmem (current.regs.rsp+8).toBitVec 8=some (length : Int) := by
  rw [text_escaped_span_stack data base current returned.caller.stack]
  exact returned.lengthWord

/-- The escaped CALL and native callee retain the original text caller's selected RAM and saves. -/
theorem SpanReturn.textCallerFrame {retained spanOwned : BitVec 64 → Prop} {data current : MachineData}
    {base pc : Int64} {offset length : Nat} {flag : UInt64}
    (returned : SpanReturn spanOwned (textEscapedCallData data base) offset length flag ⟨current,pc⟩)
    (subset : ∀ address, retained address → spanOwned address)
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index) :
    StringFrame retained {data with regs := {data.regs with rsp := (textPrologueData data).regs.rsp}} current := by
  refine ⟨⟨rfl,returned.vectors,?_,returned.caller.rbx,returned.caller.rbp,
    returned.caller.r12,returned.caller.r13,returned.caller.r14,returned.caller.r15⟩,?_⟩
  · exact text_escaped_span_stack data base current returned.caller.stack
  · intro address member
    exact (returned.caller.memory address (subset address member)).trans
      (text_escaped_call_memory retained data base savesSeparate callSeparate address member)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.SpanReturn.textOffsetWord
#print axioms Mochi.Machine.Mread.SpanReturn.textLengthWord
#print axioms Mochi.Machine.Mread.SpanReturn.textCallerFrame
