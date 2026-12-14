import MochiMread.ErrorDamageFrame
import MochiMread.RowsComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The native malformed-count argument projection with all original RAM retained. -/
def rowsDamageProjection (data : MachineData) (size tablePointer count : UInt64) : MachineData :=
  {data with regs := {data.regs with
    rsp := data.regs.rsp-8
    rax := count
    rcx := data.regs.rsi
    rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2
    rdi := tablePointer
    rsi := 8}}

/-- Original table bytes, stack and complete diagnostic resources before row counting executes. -/
structure RowsDamageInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerRowsBytes
  helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes
  codeOwned : ∀ i, i<readerRowsBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  helperOwned : ∀ i, i<readWordBytes.length → retained ((base-880).toBitVec+BitVec.ofNat 64 i)
  headerOwned : ∀ i, i<8 → retained (tablePointer.toBitVec+8#64+BitVec.ofNat 64 i)
  disjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int)
  pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (tablePointer.toNat : Int)
  headerWord : Mem.loadInt data.dmem (tablePointer.toBitVec+8#64) 8=some (count.toNat : Int)
  long : 16≤size.toNat
  invalid : (size.toNat-16)/8<count.toNat
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  handler : DamagedInitialResources owned (rowsDamageProjection data size tablePointer count)
    (base-80) pending
  handlerOwned : ∀ p, DamagedInitialRead owned (rowsDamageProjection data size tablePointer count)
    (base-80) p → retained p

/-- Every forward instruction in the count helper differs from its backward diagnostic target. -/
theorem rows_damage_outside (base : Int64) (offset : Nat) (bounded : offset<64) :
    base+Int64.ofNat offset≠base-80 := by
  intro same
  have bits := congrArg Int64.toBitVec same
  change base.toBitVec+BitVec.ofNat 64 offset=base.toBitVec-80#64 at bits
  rw [BitVec.sub_eq_add_neg] at bits
  have equal := (BitVec.add_right_inj base.toBitVec).mp bits
  have values := congrArg BitVec.toNat equal
  change offset%2^64=18446744073709551536 at values
  rw [Nat.mod_eq_of_lt (by omega)] at values
  omega

/-- Both real word-helper instructions differ from the damaged target. -/
theorem rows_damage_helper_outside (base : Int64) :
    base-880≠base-80 ∧ (base-880)+4≠base-80 := by
  constructor
  · intro same
    have bits := congrArg Int64.toBitVec same
    change base.toBitVec-880#64=base.toBitVec-80#64 at bits
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : -880#64≠ -80#64) impossible
  · intro same
    have bits := congrArg Int64.toBitVec same
    change base.toBitVec-880#64+4#64=base.toBitVec-80#64 at bits
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : -880#64+4#64≠ -80#64) impossible

end Mochi.Machine.Mread
