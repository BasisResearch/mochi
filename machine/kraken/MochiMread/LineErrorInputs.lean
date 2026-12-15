import MochiMread.LineErrorMappedCheckpoint

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The diagnostic entry stack depth with every original RAM byte retained. -/
def lineDamageProjection (data : MachineData) : MachineData :=
  {data with regs := {data.regs with rsp := data.regs.rsp-8}}

/-- Original mapped bytes, output slots and diagnostic resources for every admitted line interval branch. -/
structure LineWorldInputs (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray) : Prop where
  mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115584).toBitVec) payload tables.chg
  code : BytesAt data.dmem base.toBitVec readerLineBytes
  helper : BytesAt data.dmem (base-1696).toBitVec readWordBytes
  codeOwned : ∀ i, i<readerLineBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  helperOwned : ∀ i, i<readWordBytes.length → retained ((base-1696).toBitVec+BitVec.ofNat 64 i)
  stackOwned : ∀ i, i<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 i)
  structureOwned : ∀ i, i<16 → retained ((base+2115584).toBitVec+BitVec.ofNat 64 i)
  payloadOwned : ∀ i, i<tables.chg.size → retained (payload.toBitVec+BitVec.ofNat 64 i)
  slotDisjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  startDisjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsi.toBitVec+BitVec.ofNat 64 i
  endDisjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rdx.toBitVec+BitVec.ofNat 64 i
  outputDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsi.toBitVec+BitVec.ofNat 64 i≠data.regs.rdx.toBitVec+BitVec.ofNat 64 j
  startSlotDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsi.toBitVec+BitVec.ofNat 64 i≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  endSlotDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rdx.toBitVec+BitVec.ofNat 64 i≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  outside : ∀ pc : Nat, pc<194 → base+Int64.ofNat pc≠stop
  helperOutside : base-1696≠stop ∧ (base-1696)+4≠stop
  startWritable : ∃ old, Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some old
  endWritable : ∃ old, Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some old
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  bounded : 5*data.regs.rdi.toNat≤(2^64-1-16)/8
  handler : DamagedInitialResources owned (lineDamageProjection data)
    (base-896) pending
  handlerOwned : ∀ p, DamagedInitialRead owned (lineDamageProjection data)
    (base-896) p → retained p

/-- Every forward line instruction differs from its backward diagnostic entry. -/
theorem line_error_damage_outside (base : Int64) (offset : Nat) (bounded : offset<194) :
    base+Int64.ofNat offset≠base-896 := by
  intro same
  have bits := congrArg Int64.toBitVec same
  change base.toBitVec+BitVec.ofNat 64 offset=base.toBitVec-896#64 at bits
  rw [BitVec.sub_eq_add_neg] at bits
  have equal := (BitVec.add_right_inj base.toBitVec).mp bits
  have values := congrArg BitVec.toNat equal
  change offset%2^64=18446744073709550720 at values
  rw [Nat.mod_eq_of_lt (by omega)] at values
  omega

/-- Both real word-helper instructions differ from the line diagnostic entry. -/
theorem line_error_damage_helper_outside (base : Int64) :
    base-1696≠base-896 ∧ (base-1696)+4≠base-896 := by
  constructor
  · intro same
    have bits := congrArg Int64.toBitVec same
    change base.toBitVec-1696#64=base.toBitVec-896#64 at bits
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : -1696#64≠ -896#64) impossible
  · intro same
    have bits := congrArg Int64.toBitVec same
    change base.toBitVec-1696#64+4#64=base.toBitVec-896#64 at bits
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : -1696#64+4#64≠ -896#64) impossible

end Mochi.Machine.Mread
