import MochiMread.TextEscapedRawZero

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The completed span and native raw tail supply the selected initial heap and original saved registers. -/
theorem text_escaped_raw_heap_frame {retained owned spanOwned : BitVec 64 → Prop}
    {data encoded current : MachineData} {base pc : Int64} {offset length : Nat} {size pointer : UInt64}
    (returned : SpanReturn spanOwned (textEscapedCallData data base) offset length 0 ⟨encoded,base+414⟩)
    (tail : TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp ⟨current,pc⟩)
    (caller : StringFrame retained data current)
    (subset : ∀ address, owned address → spanOwned address) :
    StringFrame owned (textEscapedRawData data base size pointer offset length) current := by
  refine ⟨⟨rfl,caller.registers.vectors,caller.registers.stack,caller.registers.rbx,
    caller.registers.rbp,caller.registers.r12,caller.registers.r13,caller.registers.r14,
    caller.registers.r15⟩,?_⟩
  intro address member
  rw [tail.1]
  exact returned.caller.memory address (subset address member)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_raw_heap_frame
