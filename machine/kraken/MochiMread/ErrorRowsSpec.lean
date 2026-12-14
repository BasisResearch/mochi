import MochiMread.ErrorRowsWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The actual mapped size and count words select the unchanged Lean malformed-table branch. -/
theorem RowsDamageInputs.spec (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending output : ByteArray)
    (inputs : RowsDamageInputs retained owned data base size tablePointer count pending)
    (bytes : ByteArray) (mapped : MappedBuffer data.dmem data.regs.rdi tablePointer bytes) :
    (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  have sizeInt := Option.some.inj (inputs.sizeWord.symm.trans mapped.sizeWord)
  have sizeEq : size.toNat=bytes.size := by omega
  have large : 16≤bytes.size := by have long := inputs.long; omega
  have header := mapped.load_word 8 (by omega)
  have countInt := Option.some.inj (inputs.headerWord.symm.trans header)
  have countEq : count.toNat=Mochi.Disk.rdU64 bytes 8 := by omega
  have invalid : (if bytes.size<16 then 0 else (bytes.size-16)/8)<Mochi.Disk.rdU64 bytes 8 := by
    have bad := inputs.invalid
    simp only [show ¬bytes.size<16 by omega,↓reduceIte]
    simpa only [sizeEq,countEq] using bad
  exact rows_damaged_spec bytes output data.regs.rsi.toNat invalid

/-- Mapped malformed-row-count validation and the complete native diagnostic refine the old reader error action. -/
theorem rows_damage_refines_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : RowsDamageInputs retained owned data base size tablePointer count pending)
    (bytes : ByteArray) (mapped : MappedBuffer data.dmem data.regs.rdi tablePointer bytes) :
    Eventually errorMachine (fun final =>
      (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
      ErrorDamagedResult initial pending final) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := rows_damage_world retained owned data base size tablePointer count pending initial inputs
  apply eventually_weaken errorMachine _ _ _ ?_ completed
  intro final result
  exact ⟨inputs.spec retained owned data base size tablePointer count pending (initial.stdout++pending) bytes mapped,result⟩

/-- The native status4 observation has exactly the old mapped-reader error value and both complete streams. -/
theorem rows_damage_native_spec (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size tablePointer count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : RowsDamageInputs retained owned data base size tablePointer count pending)
    (bytes : ByteArray) (mapped : MappedBuffer data.dmem data.regs.rdi tablePointer bytes)
    (final : WorldState ProcessWorld) (result : ErrorDamagedResult initial pending final)
    (status : final.world.status=some 4) :
    (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run (initial.stdout++pending)=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    final.world.output.stdout.toList=(initial.stdout++pending).toList ∧
    final.world.output.stderr.toList=
      initial.stderr.toList++(Mochi.Disk.R2.Read.damagedMsg.toUTF8.toList++[10]) := by
  have observation := damaged_native_spec Unit initial pending final result status
  exact ⟨inputs.spec retained owned data base size tablePointer count pending (initial.stdout++pending) bytes mapped,
    observation.2⟩

end Mochi.Machine.Mread
