import MochiMread.ErrorNeedCountSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Initial mapped-table and diagnostic resources for every count-validation branch. -/
structure NeedCountWorldInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray) : Prop where
  mapped : MappedBuffer data.dmem data.regs.rdi tablePointer bytes
  code : BytesAt data.dmem base.toBitVec readerNeedCountBytes
  helperCode : BytesAt data.dmem (base-832).toBitVec readWordBytes
  codeOwned : ∀ i, i<readerNeedCountBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  helperOwned : ∀ i, i<readWordBytes.length → retained ((base-832).toBitVec+BitVec.ofNat 64 i)
  headerOwned : ∀ i, i<8 → retained (tablePointer.toBitVec+8#64+BitVec.ofNat 64 i)
  stackOwned : ∀ i, i<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 i)
  disjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset<42 → base+Int64.ofNat offset≠stop
  helperOutside : base-832≠stop ∧ (base-832)+4≠stop
  handler : DamagedInitialResources owned
    (needCountDamageProjection data bytes.size.toUInt64 tablePointer (Mochi.Disk.rdU64 bytes 8).toUInt64)
    (base-32) pending
  handlerOwned : ∀ p, DamagedInitialRead owned
    (needCountDamageProjection data bytes.size.toUInt64 tablePointer (Mochi.Disk.rdU64 bytes 8).toUInt64)
    (base-32) p → retained p

/-- Invalid logical mapped counts derive all native count/header and complete diagnostic inputs. -/
theorem need_count_world_bad_inputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (inputs : NeedCountWorldInputs retained owned data base stop bytes tablePointer pending)
    (invalid : ¬Mochi.Disk.rdU64 bytes 8≤if bytes.size<16 then 0 else (bytes.size-16)/8) :
    NeedCountDamageInputs retained owned data base bytes.size.toUInt64 tablePointer
      (Mochi.Disk.rdU64 bytes 8).toUInt64 pending := by
  have sizeEq : bytes.size.toUInt64.toNat=bytes.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have limit := inputs.mapped.lengthBound
    omega
  have countEq : (Mochi.Disk.rdU64 bytes 8).toUInt64.toNat=Mochi.Disk.rdU64 bytes 8 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (rdU64_bound bytes 8)
  have large : 16≤bytes.size := by
    by_cases long : 16≤bytes.size
    · exact long
    · have zero : Mochi.Disk.rdU64 bytes 8=0 := by
        simp only [Mochi.Disk.rdU64,show ¬8+8≤bytes.size by omega,↓reduceIte]
      exact False.elim (invalid (by rw [zero]; omega))
  refine ⟨inputs.code,inputs.helperCode,inputs.codeOwned,inputs.helperOwned,inputs.headerOwned,
    inputs.disjoint,?_,inputs.mapped.pointerWord,?_,?_,?_,inputs.slot,inputs.handler,inputs.handlerOwned⟩
  · simpa only [sizeEq] using inputs.mapped.sizeWord
  · simpa only [countEq] using inputs.mapped.load_word 8 (by omega)
  · simpa only [sizeEq] using large
  · simp only [sizeEq,countEq]
    simp only [show ¬bytes.size<16 by omega,↓reduceIte] at invalid
    omega

/-- Exact native return and old rows action, or the complete native malformed-table diagnostic. -/
def NeedCountWorldResult (data : MachineData) (stop : Int64) (bytes pending : ByteArray)
    (initial : OutputWorld) (base : Int64) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧
    (Mochi.Disk.R2.Read.rows bytes 1).run (initial.stdout++pending)=
      (Except.ok (Mochi.Disk.rdU64 bytes 8),initial.stdout++pending) ∧
    ∃ value : UInt64,
      U8Result {data with dmem := if 16≤bytes.size then (nearCallData data (base+31)).dmem else data.dmem}
        value final.cpu) ∨
  ((Mochi.Disk.R2.Read.rows bytes 1).run (initial.stdout++pending)=
    (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    ErrorDamagedResult initial pending final)

end Mochi.Machine.Mread
