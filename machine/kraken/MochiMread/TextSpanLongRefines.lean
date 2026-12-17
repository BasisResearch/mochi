import MochiMread.TextSpanLongDamage

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_span_long_damage_refines_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanLongDamageInputs retained owned data base size payload count pending)
    (tables : Mochi.Disk.R2.Read.T)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) payload tables.big)
    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1) :
    Eventually textMachine (fun final =>
      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
      ErrorDamagedResult initial pending final) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := text_span_long_damage_world retained owned data base size payload count pending initial inputs
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  exact ⟨inputs.spec retained owned data base size payload count pending (initial.stdout++pending)
    tables mapped escaped,result⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_long_damage_refines_world
