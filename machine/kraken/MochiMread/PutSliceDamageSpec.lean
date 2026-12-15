import MochiMread.PutSliceDamageWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The two native rejected bounds select exactly the unchanged Lean putSlice error action. -/
theorem PutSliceDamageInputs.spec (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending output bytes : ByteArray)
    (inputs : PutSliceDamageInputs retained owned data base pending)
    (sizeEq : bytes.size=data.regs.rsi.toNat) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  have invalid : data.regs.rcx.toNat>bytes.size ∨
      data.regs.rdx.toNat>bytes.size-data.regs.rcx.toNat := by
    simpa only [sizeEq] using inputs.invalid
  simp [Mochi.Disk.R2.Read.putSlice,Mochi.Disk.R2.Read.damaged,invalid]
  rfl

/-- Either rejected native slice path refines the old guarded action through its complete diagnostic. -/
theorem put_slice_damage_refines_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending bytes : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceDamageInputs retained owned data base pending)
    (sizeEq : bytes.size=data.regs.rsi.toNat) :
    Eventually errorMachine (fun final =>
      (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
          (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
      ErrorDamagedResult initial pending final) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := put_slice_damage_world retained owned data base pending initial inputs
  apply eventually_weaken errorMachine _ _ _ ?_ completed
  intro final result
  exact ⟨inputs.spec retained owned data base pending (initial.stdout++pending) bytes sizeEq,result⟩

/-- Status4 native completion preserves the old slice failure, stdout and exact damaged-table message. -/
theorem put_slice_damage_native_spec (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending bytes : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceDamageInputs retained owned data base pending)
    (sizeEq : bytes.size=data.regs.rsi.toNat) (final : WorldState ProcessWorld)
    (result : ErrorDamagedResult initial pending final) (status : final.world.status=some 4) :
    (Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run
        (initial.stdout++pending)=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    final.world.output.stdout.toList=(initial.stdout++pending).toList ∧
    final.world.output.stderr.toList=
      initial.stderr.toList++(Mochi.Disk.R2.Read.damagedMsg.toUTF8.toList++[10]) := by
  have diagnostic := damaged_native_spec Unit initial pending final result status
  exact ⟨inputs.spec retained owned data base pending (initial.stdout++pending) bytes sizeEq,diagnostic.2⟩

end Mochi.Machine.Mread
