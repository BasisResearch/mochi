import MochiMread.TextDamageStableFrame
import MochiMread.TextEscapedEncodingSlotWorld
import MochiMread.TextEscapedCallerFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Original post-CALL RAM with the actual text body stack restored. -/
def textEscapedReturnData (data : MachineData) (base : Int64) : MachineData :=
  let called := textEscapedCallData data base
  {called with regs := {called.regs with rsp := (textPrologueData data).regs.rsp}}

/-- Initial byte resources for a source-bounds diagnostic after a valid native span return. -/
structure TextEscapedDamageHeap (spanOwned owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) : Prop where
  resources : TextDamageResources owned (textEscapedReturnData data base) base pending
  stableOwned : ∀ address, DamagedStableRead owned
    (spanDamageProjection (textEscapedReturnData data base)) (base+Int64.ofInt (-2672)) address →
      spanOwned address
  callSlotOwned : ∀ index, index<8 → spanOwned
    ((textEscapedReturnData data base).regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
  lowerSlotOwned : ∀ index, index<8 → spanOwned
    ((spanDamageProjection (textEscapedReturnData data base)).regs.rsp.toBitVec-16#64+
      BitVec.ofNat 64 index)

/-- Actual span scratch CALLs supply the overwritten wrapper slot, while the selected byte frame supplies the rest. -/
theorem TextEscapedDamageHeap.toDamage {spanOwned owned : BitVec 64 → Prop} {data current : MachineData}
    {base pc : Int64} {pending : ByteArray} {offset length : Nat} {flag : UInt64}
    (heap : TextEscapedDamageHeap spanOwned owned data base pending)
    (returned : SpanReturn spanOwned (textEscapedCallData data base) offset length flag ⟨current,pc⟩)
    (slot : ∃ old, Mem.loadInt current.dmem
      ((textEscapedCallData data base).regs.rsp.toBitVec-8#64) 8=some old)
    (textOwned : ∀ index, index<readerPutTextBytes.length → spanOwned (base.toBitVec+BitVec.ofNat 64 index)) :
    TextDamageResources owned current base pending := by
  let before := textEscapedReturnData data base
  have stack : current.regs.rsp=before.regs.rsp :=
    text_escaped_span_stack data base current returned.caller.stack
  have projectedStack : (spanDamageProjection current).regs.rsp=(spanDamageProjection before).regs.rsp := by
    simp only [spanDamageProjection,stack]
  have frame : ∀ address, DamagedStableRead owned (spanDamageProjection before)
      (base+Int64.ofInt (-2672)) address →
      (spanDamageProjection current).dmem.get? address=(spanDamageProjection before).dmem.get? address := by
    intro address member
    exact returned.caller.memory address (heap.stableOwned address member)
  have wrapperSlots : ∀ position : Nat, position∈[8,16] → ∃ old,
      Mem.loadInt (spanDamageProjection current).dmem
        ((spanDamageProjection current).regs.rsp.toBitVec-BitVec.ofNat 64 position) 8=some old := by
    intro position listed
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl
    · simpa only [spanDamageProjection,stack,before,textEscapedReturnData,textEscapedCallData,nearCallData,eqCallData,
        show BitVec.ofNat 64 8=8#64 by rfl] using slot
    · obtain ⟨old,readable⟩ := heap.resources.handler.slots 16 (by decide)
      refine ⟨old,?_⟩
      change Mem.loadInt current.dmem
        ((spanDamageProjection current).regs.rsp.toBitVec-16#64) 8=some old
      rw [projectedStack]
      have loaded := loadInt_frame
        ((spanDamageProjection before).regs.rsp.toBitVec-16#64) 8
        returned.caller.memory heap.lowerSlotOwned
      rw [loaded]
      exact readable
  refine ⟨?_,?_,?_,?_⟩
  · exact bytesAt_frame returned.caller.memory textOwned heap.resources.code
  · obtain ⟨old,readable⟩ := heap.resources.slot
    refine ⟨old,?_⟩
    rw [stack,loadInt_frame _ 8 returned.caller.memory heap.callSlotOwned]
    exact readable
  · exact DamagedInitialResources.stableFrame owned (spanDamageProjection before)
      (spanDamageProjection current) (base+Int64.ofInt (-2672)) pending
      heap.resources.handler frame projectedStack wrapperSlots
  · intro address member index inside
    have previous : DamagedInitialRead owned (spanDamageProjection before)
        (base+Int64.ofInt (-2672)) address :=
      (damaged_initial_read_stack projectedStack).mp member
    simpa only [stack] using heap.resources.separate address previous index inside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextEscapedDamageHeap.toDamage
