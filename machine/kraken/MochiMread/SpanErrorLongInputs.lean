import MochiMread.SpanErrorBadHeader

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Original mapped header and diagnostic resources for either malformed long-table guard. -/
structure SpanLongDamageInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerSpanBytes
  helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes
  codeOwned : ∀ i, i<readerSpanBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  helperOwned : ∀ i, i<readWordBytes.length → retained ((base-1504).toBitVec+BitVec.ofNat 64 i)
  headerOwned : ∀ i, i<8 → retained (payload.toBitVec+8#64+BitVec.ofNat 64 i)
  sizeWord : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int)
  pointerWord : Mem.loadInt data.dmem (base+2115808).toBitVec 8=some (payload.toNat : Int)
  headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int)
  long : 16≤size.toNat
  invalid : (size.toNat-16)/8<count.toNat ∨ count.toNat/2≤data.regs.rdi.toNat%2^62
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  handler : DamagedInitialResources owned (spanDamageProjection data)
    (base+Int64.ofInt (-704)) pending
  handlerOwned : ∀ p, DamagedInitialRead owned (spanDamageProjection data)
    (base+Int64.ofInt (-704)) p → retained p
  disjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i

/-- Both real word-helper instructions differ from the span diagnostic target. -/
theorem span_error_damage_helper_outside (base : Int64) :
    base-1504≠base+Int64.ofInt (-704) ∧ (base-1504)+4≠base+Int64.ofInt (-704) := by
  constructor
  · intro same
    have bits := congrArg Int64.toBitVec same
    change base.toBitVec-1504#64=base.toBitVec+(-704#64) at bits
    rw [BitVec.sub_eq_add_neg] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : -1504#64≠ -704#64) impossible
  · intro same
    have bits := congrArg Int64.toBitVec same
    change base.toBitVec-1504#64+4#64=base.toBitVec+(-704#64) at bits
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : -1504#64+4#64≠ -704#64) impossible

end Mochi.Machine.Mread
