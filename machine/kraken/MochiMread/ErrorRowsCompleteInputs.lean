import MochiMread.ErrorRowsSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Initial mapped-table and diagnostic resources for every rows branch at positive row width. -/
structure RowsWorldInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray) : Prop where
  mapped : MappedBuffer data.dmem data.regs.rdi tablePointer bytes
  code : BytesAt data.dmem base.toBitVec readerRowsBytes
  helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes
  codeOwned : ∀ i, i<readerRowsBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  helperOwned : ∀ i, i<readWordBytes.length → retained ((base-880).toBitVec+BitVec.ofNat 64 i)
  headerOwned : ∀ i, i<8 → retained (tablePointer.toBitVec+8#64+BitVec.ofNat 64 i)
  stackOwned : ∀ i, i<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 i)
  disjoint : ∀ p, retained p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset<56 → base+Int64.ofNat offset≠stop
  helperOutside : base-880≠stop ∧ (base-880)+4≠stop
  positive : 0<data.regs.rsi.toNat
  handler : DamagedInitialResources owned
    (rowsDamageProjection data bytes.size.toUInt64 tablePointer (Mochi.Disk.rdU64 bytes 8).toUInt64)
    (base-80) pending
  handlerOwned : ∀ p, DamagedInitialRead owned
    (rowsDamageProjection data bytes.size.toUInt64 tablePointer (Mochi.Disk.rdU64 bytes 8).toUInt64)
    (base-80) p → retained p

/-- Invalid logical mapped counts derive all native count/header and complete diagnostic inputs. -/
theorem rows_world_bad_inputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes : ByteArray) (tablePointer : UInt64) (pending : ByteArray)
    (inputs : RowsWorldInputs retained owned data base stop bytes tablePointer pending)
    (invalid : ¬Mochi.Disk.rdU64 bytes 8≤if bytes.size<16 then 0 else (bytes.size-16)/8) :
    RowsDamageInputs retained owned data base bytes.size.toUInt64 tablePointer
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
def RowsWorldResult (data : MachineData) (stop : Int64) (bytes pending : ByteArray)
    (initial : OutputWorld) (base : Int64) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧ ∃ result : Nat,
    (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run (initial.stdout++pending)=
      (Except.ok result,initial.stdout++pending) ∧
    U8Result {data with dmem := if 16≤bytes.size then (nearCallData data (base+34)).dmem else data.dmem}
      result.toUInt64 final.cpu) ∨
  ((Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run (initial.stdout++pending)=
    (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    ErrorDamagedResult initial pending final)

end Mochi.Machine.Mread
