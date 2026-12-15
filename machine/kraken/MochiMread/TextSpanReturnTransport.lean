import MochiMread.TextSpanInputTransport

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem SpanReturn.rebaseCaller {owned : BitVec 64 → Prop} {before after : MachineData}
    {offset length : Nat} {flag : UInt64} {state : MachineState}
    (result : SpanReturn owned after offset length flag state)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) (vectors : after.zmms=before.zmms) :
    SpanReturn owned before offset length flag state := by
  refine ⟨⟨result.caller.value,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    result.vectors.trans vectors,result.value,?_,?_⟩
  · simpa only [memory] using result.caller.memory
  · simpa only [registers] using result.caller.stack
  · simpa only [registers] using result.caller.rbx
  · simpa only [registers] using result.caller.rbp
  · simpa only [registers] using result.caller.r12
  · simpa only [registers] using result.caller.r13
  · simpa only [registers] using result.caller.r14
  · simpa only [registers] using result.caller.r15
  · simpa only [registers] using result.offsetWord
  · simpa only [registers] using result.lengthWord

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.SpanReturn.rebaseCaller
