import MochiMread.TextPackedRawRejected

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall

theorem text_packed_raw_rejected_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (tables : Mochi.Disk.R2.Read.T) (size pointer : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (entry : TextPackedRawEntryInputs retained data base size pointer)
    (inputs : PutSliceDamageInputs retained owned (textPackedRawData data size pointer)
      (base+Int64.ofInt (-1568)) pending)
    (objectSize : tables.obj.size=size.toNat) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_rejected_world retained owned data base tables size pointer pending initial entry inputs objectSize)

theorem text_packed_raw_rejected_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (tables : Mochi.Disk.R2.Read.T) (size pointer : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (entry : TextPackedRawEntryInputs retained data base size pointer)
    (inputs : PutSliceDamageInputs retained owned (textPackedRawData data size pointer)
      (base+Int64.ofInt (-1568)) pending)
    (objectSize : tables.obj.size=size.toNat) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_packed_raw_rejected_world retained owned data base tables size pointer pending initial entry inputs objectSize)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_raw_rejected_safe
#print axioms Mochi.Machine.Mread.text_packed_raw_rejected_witness
