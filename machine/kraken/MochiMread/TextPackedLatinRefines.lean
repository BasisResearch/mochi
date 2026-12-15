import MochiMread.TextPackedLatinResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem TextPackedLatinResources.oldText {retained : BitVec 64 → Prop} {data : MachineData}
    {base stop : Int64} {size offset pointer counter : UInt64} {count : Nat} {bytes pending : ByteArray}
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending)
    (entry : TextPackedLatinEntryInputs retained data base) (tables : Mochi.Disk.R2.Read.T)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes) := by
  have lengthBound : (textPackedWordsData data).regs.r9.toNat≤tables.obj.size := by
    rw [objectSize]
    exact inputs.prefixInputs.lengthBound
  have offsetBound : (textPackedWordsData data).regs.rdx.toNat≤
      tables.obj.size-(textPackedWordsData data).regs.r9.toNat := by
    rw [←inputs.offsetValue,objectSize]
    exact inputs.prefixInputs.offsetBound
  have logical := text_put_text_packed_latin_spec tables data entry.packed entry.latin lengthBound offsetBound
  rw [←inputs.offsetValue,←inputs.lengthValue,objectBytes] at logical
  exact logical

/-- Original entry through native return refines the unchanged text action under the represented object slice. -/
theorem text_packed_latin_refines_world (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size offset pointer counter : UInt64) (count : Nat)
    (bytes pending : ByteArray) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (entry : TextPackedLatinEntryInputs retained data base)
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    Eventually textMachine
      (fun final => TextPackedLatinResult retained data base stop (pointer+offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes))
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := text_packed_latin_world retained data base stop size offset pointer counter count bytes pending
    initial tables entry inputs.toSpan
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  exact ⟨result,inputs.oldText entry tables objectSize objectBytes⟩

theorem text_packed_latin_refines_safe (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size offset pointer counter : UInt64) (count : Nat)
    (bytes pending : ByteArray) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (entry : TextPackedLatinEntryInputs retained data base)
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    ∀ steps, safePrefix textMachine
      (fun final => TextPackedLatinResult retained data base stop (pointer+offset) bytes initial pending final ∧
        Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
          Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes))
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_latin_refines_world retained data base stop size offset pointer counter
    count bytes pending initial tables entry inputs objectSize objectBytes)

theorem text_packed_latin_refines_witness (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size offset pointer counter : UInt64) (count : Nat)
    (bytes pending : ByteArray) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (entry : TextPackedLatinEntryInputs retained data base)
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending)
    (objectSize : tables.obj.size=size.toNat)
    (objectBytes : tables.obj.extract offset.toNat (offset.toNat+bytes.size)=bytes) :
    ∃ final, TextPackedLatinResult retained data base stop (pointer+offset) bytes initial pending final ∧
      Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
        Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1 bytes) :=
  text_eventually_witness _ _ (text_packed_latin_refines_world retained data base stop size offset pointer counter
    count bytes pending initial tables entry inputs objectSize objectBytes)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextPackedLatinResources.oldText
#print axioms Mochi.Machine.Mread.text_packed_latin_refines_world
#print axioms Mochi.Machine.Mread.text_packed_latin_refines_safe
#print axioms Mochi.Machine.Mread.text_packed_latin_refines_witness
