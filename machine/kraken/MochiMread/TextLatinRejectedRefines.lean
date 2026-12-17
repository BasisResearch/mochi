import MochiMread.TextLatinRejectedSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Either rejected source bound realizes the unchanged text error action and complete native diagnostic. -/
theorem text_latin_rejected_refines_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size offset : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (resources : TextDamageResources owned data base pending)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (invalid : size.toNat<data.regs.r9.toNat ∨ size.toNat-data.regs.r9.toNat<offset.toNat)
    (tables : Mochi.Disk.R2.Read.T) (cell : Nat) (objectSize : tables.obj.size=size.toNat)
    (span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset.toNat,data.regs.r9.toNat,true),output)) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables cell).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,base+62⟩,⟨initial,none⟩⟩ := by
  have specification := text_put_text_latin_rejected_spec tables cell offset.toNat data.regs.r9.toNat
    (initial.stdout++pending) span (by simpa only [objectSize] using invalid)
  have completed : Eventually textMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base+62⟩,⟨initial,none⟩⟩ := by
    by_cases lengthBad : size.toNat<data.regs.r9.toNat
    · exact text_latin_bad_length_world owned data base size pending initial resources sizeWord lengthBad
    · have lengthBound : data.regs.r9.toNat≤size.toNat := by omega
      have offsetBad : size.toNat-data.regs.r9.toNat<offset.toNat := invalid.resolve_left lengthBad
      exact text_latin_bad_offset_world owned data base size offset pending initial resources sizeWord
        offsetWord lengthBound offsetBad
  exact eventually_weaken textMachine _ _ _ (fun _ result => ⟨result,specification⟩) completed

theorem text_latin_rejected_refines_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size offset : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (resources : TextDamageResources owned data base pending)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (invalid : size.toNat<data.regs.r9.toNat ∨ size.toNat-data.regs.r9.toNat<offset.toNat)
    (tables : Mochi.Disk.R2.Read.T) (cell : Nat) (objectSize : tables.obj.size=size.toNat)
    (span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset.toNat,data.regs.r9.toNat,true),output)) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables cell).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) steps
      ⟨⟨data,base+62⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_rejected_refines_world owned data base size offset pending initial resources sizeWord offsetWord invalid
    tables cell objectSize span)

theorem text_latin_rejected_refines_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size offset : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (resources : TextDamageResources owned data base pending)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (invalid : size.toNat<data.regs.r9.toNat ∨ size.toNat-data.regs.r9.toNat<offset.toNat)
    (tables : Mochi.Disk.R2.Read.T) (cell : Nat) (objectSize : tables.obj.size=size.toNat)
    (span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset.toNat,data.regs.r9.toNat,true),output)) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables cell).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_latin_rejected_refines_world owned data base size offset pending initial resources sizeWord offsetWord invalid
    tables cell objectSize span)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_rejected_refines_world
#print axioms Mochi.Machine.Mread.text_latin_rejected_refines_safe
#print axioms Mochi.Machine.Mread.text_latin_rejected_refines_witness
