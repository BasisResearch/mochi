import MochiMread.TextSliceDamageTransport
import MochiMread.TextPackedRawInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The original packed raw entry, restored native tail transfer and either rejected slice bound realize the old text error. -/
theorem text_packed_raw_rejected_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (tables : Mochi.Disk.R2.Read.T) (size pointer : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (entry : TextPackedRawEntryInputs retained data base size pointer)
    (inputs : PutSliceDamageInputs retained owned (textPackedRawData data size pointer)
      (base+Int64.ofInt (-1568)) pending)
    (objectSize : tables.obj.size=size.toNat) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entered := entry.prefixWorld tables initial
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,ready,sameWorld⟩
  change pc=base+Int64.ofInt (-1568) at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have memory : current.dmem=(textPackedRawData data size pointer).dmem := ready.1
  have registers : current.regs=(textPackedRawData data size pointer).regs := ready.2.2.1
  have currentInputs := inputs.congr memory registers
  have currentSize : tables.obj.size=current.regs.rsi.toNat := by
    simpa only [registers,textPackedRawData] using objectSize
  have oldText : Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.putSlice tables.obj current.regs.rdx.toNat current.regs.rcx.toNat := by
    simpa only [registers,textPackedRawData] using ready.2.2.2
  have logical := currentInputs.spec retained owned current (base+Int64.ofInt (-1568)) pending
    (initial.stdout++pending) tables.obj currentSize
  have completed := text_slice_damage_world retained owned current (base+Int64.ofInt (-1568))
    pending initial currentInputs
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  refine ⟨result,?_⟩
  rw [oldText]
  exact logical

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_raw_rejected_world
