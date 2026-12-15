import MochiMread.TextEscapedSpanWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The actual prologue and E8 return-word store retain every declared byte outside their physical stack slots. -/
theorem text_escaped_call_memory (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (savesSeparate : ∀ address, retained address → ∀ position : Nat, position∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 position+BitVec.ofNat 64 index)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index) :
    ∀ address, retained address → (textEscapedCallData data base).dmem.get? address=data.dmem.get? address := by
  let entered := textPrologueData data
  let arguments : MachineData := {entered with regs := {entered.regs with
    rsi := entered.regs.rsp,rdx := entered.regs.rsp+8}}
  have called := nearCallData_memory retained arguments (base+397) callSeparate
  have saved := text_prologue_frame retained data savesSeparate
  intro address member
  exact (called address member).trans (saved address member)

theorem TextEscapedEntryInputs.callCode {retained : BitVec 64 → Prop} {data : MachineData} {base : Int64}
    (inputs : TextEscapedEntryInputs retained data base)
    (callSeparate : ∀ address, retained address → ∀ index, index<8 →
      address≠(textPrologueData data).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index) :
    BytesAt (textEscapedCallData data base).dmem base.toBitVec readerPutTextBytes :=
  bytesAt_frame (text_escaped_call_memory retained data base inputs.savesSeparate callSeparate)
    inputs.codeOwned inputs.code

theorem text_escaped_span_stack (data : MachineData) (base : Int64) (current : MachineData)
    (stack : current.regs.rsp.toBitVec=(textEscapedCallData data base).regs.rsp.toBitVec+8#64) :
    current.regs.rsp=(textPrologueData data).regs.rsp := by
  apply UInt64.toBitVec_inj.mp
  rw [stack]
  change ((textPrologueData data).regs.rsp-8).toBitVec+8#64=(textPrologueData data).regs.rsp.toBitVec
  rw [UInt64.toBitVec_sub]
  exact BitVec.sub_add_cancel _ _

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_call_memory
#print axioms Mochi.Machine.Mread.TextEscapedEntryInputs.callCode
#print axioms Mochi.Machine.Mread.text_escaped_span_stack
