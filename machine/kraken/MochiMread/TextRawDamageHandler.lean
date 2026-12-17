import MochiMread.TextEscapedDamageSlots
import MochiMread.TextSliceDamageTransport

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem text_raw_damage_base (base : Int64) :
    (base+Int64.ofInt (-1568))-1104=base+Int64.ofInt (-2672) := by
  simp only [Int64.sub_eq_add_neg,Int64.add_assoc]
  rfl

/-- The native tail restores the original incoming stack before the slice saves. -/
theorem text_raw_tail_original_stack {owned : BitVec 64 → Prop} {data encoded : MachineData}
    {base pc next : Int64} {offset length : Nat} {size pointer : UInt64} {current : MachineData}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length 0 ⟨encoded,pc⟩)
    (tail : TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp ⟨current,next⟩) :
    current.regs.rsp=data.regs.rsp := by
  rw [tail.2.2]
  change encoded.regs.rsp+16+8+8=data.regs.rsp
  rw [text_escaped_span_stack data base encoded returned.caller.stack]
  change (data.regs.rsp-8-8-16)+16+8+8=data.regs.rsp
  simp only [UInt64.sub_add_cancel]

/-- Raw tail transfer gives the same diagnostic-entry RAM and stack as the Latin bounds CALL. -/
theorem text_raw_tail_damage_handler {owned : BitVec 64 → Prop} {encoded current : MachineData}
    {size pointer rbx rbp : UInt64} {pc base : Int64} {pending : ByteArray}
    (tail : TextRawTransferReady encoded size pointer rbx rbp ⟨current,pc⟩)
    (handler : DamagedInitialResources owned (spanDamageProjection encoded)
      (base+Int64.ofInt (-2672)) pending) :
    DamagedInitialResources owned (putSliceDamageProjection current)
      ((base+Int64.ofInt (-1568))-1104) pending := by
  rw [text_raw_damage_base]
  apply DamagedInitialResources.stackFrame owned (spanDamageProjection encoded)
    (putSliceDamageProjection current) (base+Int64.ofInt (-2672)) pending handler
  · intro address member
    change current.dmem.get? address=encoded.dmem.get? address
    rw [tail.1]
  · change current.regs.rsp-8-8-8-8-8=encoded.regs.rsp-8
    rw [tail.2.2]
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add,UInt64.toBitVec_sub,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_raw_damage_base
#print axioms Mochi.Machine.Mread.text_raw_tail_original_stack
#print axioms Mochi.Machine.Mread.text_raw_tail_damage_handler
