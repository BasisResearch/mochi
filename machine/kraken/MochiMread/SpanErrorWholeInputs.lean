import MochiMread.SpanErrorLongSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Original mapped bytes, output slots and diagnostic resources for every escaped span branch. -/
structure SpanWorldInputs (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray) : Prop where
  mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) payload tables.big
  code : BytesAt data.dmem base.toBitVec readerSpanBytes
  helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes
  codeOwned : ∀ i, i<readerSpanBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  helperOwned : ∀ i, i<readWordBytes.length → retained ((base-1504).toBitVec+BitVec.ofNat 64 i)
  stackOwned : ∀ i, i<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 i)
  structureOwned : ∀ i, i<16 → retained ((base+2115808).toBitVec+BitVec.ofNat 64 i)
  payloadOwned : ∀ i, i<tables.big.size → retained (payload.toBitVec+BitVec.ofNat 64 i)
  slotDisjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  offsetDisjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsi.toBitVec+BitVec.ofNat 64 i
  lengthDisjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rdx.toBitVec+BitVec.ofNat 64 i
  outputDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsi.toBitVec+BitVec.ofNat 64 i≠data.regs.rdx.toBitVec+BitVec.ofNat 64 j
  offsetSlotDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsi.toBitVec+BitVec.ofNat 64 i≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  lengthSlotDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rdx.toBitVec+BitVec.ofNat 64 i≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  outside : ∀ pc : Nat, pc<189 → base+Int64.ofNat pc≠stop
  helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop
  offsetWritable : ∃ old, Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some old
  lengthWritable : ∃ old, Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some old
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1
  handler : DamagedInitialResources owned (spanDamageProjection data)
    (base+Int64.ofInt (-704)) pending
  handlerOwned : ∀ p, DamagedInitialRead owned (spanDamageProjection data)
    (base+Int64.ofInt (-704)) p → retained p

/-- A short logical mapping supplies the physical size and complete native diagnostic resources. -/
theorem span_world_short_inputs (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending)
    (short : tables.big.size≤15) :
    SpanShortDamageInputs retained owned data base tables.big.size.toUInt64 pending := by
  have sizeEq : tables.big.size.toUInt64.toNat=tables.big.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have limit := inputs.mapped.lengthBound
    omega
  have sizeAddress : (base+2115808).toBitVec+8#64=(base+2115816).toBitVec := by
    simp only [Int64.toBitVec_add,
      show (2115808 : Int64).toBitVec=2115808#64 by rfl,
      show (2115816 : Int64).toBitVec=2115816#64 by rfl,BitVec.add_assoc]
    rfl
  have sizeWord := inputs.mapped.sizeWord
  change Mem.loadInt data.dmem ((base+2115808).toBitVec+8#64) 8=some (tables.big.size : Int) at sizeWord
  rw [sizeAddress] at sizeWord
  exact ⟨inputs.code,by simpa only [sizeEq] using sizeWord,
    by simpa only [sizeEq] using short,inputs.slot,inputs.handler,inputs.handlerOwned,inputs.slotDisjoint⟩

/-- A malformed long logical mapping supplies every physical header and diagnostic resource. -/
theorem span_world_long_bad_inputs (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (inputs : SpanWorldInputs retained owned tables payload data base stop pending)
    (long : 16≤tables.big.size)
    (invalid : ¬(Mochi.Disk.rdU64 tables.big 8≤(tables.big.size-16)/8 ∧
      data.regs.rdi.toNat%Mochi.Disk.R2.Read.esc<Mochi.Disk.rdU64 tables.big 8/2)) :
    SpanLongDamageInputs retained owned data base tables.big.size.toUInt64 payload
      (Mochi.Disk.rdU64 tables.big 8).toUInt64 pending := by
  have sizeEq : tables.big.size.toUInt64.toNat=tables.big.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have limit := inputs.mapped.lengthBound
    omega
  have countEq : (Mochi.Disk.rdU64 tables.big 8).toUInt64.toNat=Mochi.Disk.rdU64 tables.big 8 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (rdU64_bound tables.big 8)
  have sizeAddress : (base+2115808).toBitVec+8#64=(base+2115816).toBitVec := by
    simp only [Int64.toBitVec_add,
      show (2115808 : Int64).toBitVec=2115808#64 by rfl,
      show (2115816 : Int64).toBitVec=2115816#64 by rfl,BitVec.add_assoc]
    rfl
  have sizeWord := inputs.mapped.sizeWord
  change Mem.loadInt data.dmem ((base+2115808).toBitVec+8#64) 8=some (tables.big.size : Int) at sizeWord
  rw [sizeAddress] at sizeWord
  refine ⟨inputs.code,inputs.helper,inputs.codeOwned,inputs.helperOwned,?_,
    by simpa only [sizeEq] using sizeWord,inputs.mapped.pointerWord,?_,
    by simpa only [sizeEq] using long,?_,inputs.slot,inputs.handler,inputs.handlerOwned,inputs.slotDisjoint⟩
  · intro i bounded
    have address : payload.toBitVec+8#64+BitVec.ofNat 64 i=
        payload.toBitVec+BitVec.ofNat 64 (8+i) := by
      simp only [BitVec.ofNat_add,show BitVec.ofNat 64 8=8#64 by rfl,BitVec.add_assoc]
    rw [address]
    exact inputs.payloadOwned (8+i) (by omega)
  · simpa only [countEq,show BitVec.ofNat 64 8=8#64 by rfl] using inputs.mapped.load_word 8 (by omega)
  · simp only [sizeEq,countEq]
    simp only [Mochi.Disk.R2.Read.esc] at invalid
    omega

/-- Exact escaped-span return with both stores and old Lean action, or the full native diagnostic. -/
def SpanWorldResult (retained : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (data : MachineData) (stop : Int64) (pending : ByteArray) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧ ∃ offset length flag,
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
      (Except.ok (offset,length,flag),initial.stdout++pending) ∧
    SpanReturn retained data offset length flag.toNat.toUInt64 final.cpu) ∨
  ((Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
    (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    ErrorDamagedResult initial pending final)

end Mochi.Machine.Mread
