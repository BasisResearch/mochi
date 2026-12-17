import MochiMread.TextDamageTransport

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The original packed Latin entry and either source rejection realize the old text error and complete native diagnostic. -/
theorem text_packed_latin_rejected_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (tables : Mochi.Disk.R2.Read.T) (entry : TextPackedLatinEntryInputs retained data base)
    (resources : TextDamageResources owned (textPackedData (textPrologueData data)) base pending)
    (sizeWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      (base+2113880).toBitVec 8=some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (invalid : size.toNat<(textPackedWordsData data).regs.r9.toNat ∨
      size.toNat-(textPackedWordsData data).regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat) :
    Eventually textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending))
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨oldOffset,offsetWritable⟩ := entry.offsetWritable
  obtain ⟨oldLength,lengthWritable⟩ := entry.lengthWritable
  have entered := text_packed_latin_prefix_world retained data base initial tables oldOffset oldLength
    entry.code entry.codeOwned entry.savesSeparate entry.slots entry.localsSeparate offsetWritable
    lengthWritable entry.packed entry.latin
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,ready,sameWorld⟩
  change pc=base+62 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have memory : current.dmem=(textPackedData (textPrologueData data)).dmem := ready.memory
  have registers : current.regs=(textPackedWordsData (textPrologueData data)).regs := ready.registers
  have lengthRegister : current.regs.r9=(textPackedWordsData data).regs.r9 :=
    congrArg (fun regs => regs.r9) registers
  have currentSize : Mem.loadInt current.dmem (base+2113880).toBitVec 8=some (size.toNat : Int) := by
    rw [memory]
    exact sizeWord
  have currentOffset : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=
      some ((textPackedWordsData data).regs.rdx.toNat : Int) := by
    rw [memory,registers]
    exact text_packed_offset_word (textPrologueData data)
  have currentInvalid : size.toNat<current.regs.r9.toNat ∨
      size.toNat-current.regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat := by
    rw [lengthRegister]
    exact invalid
  have span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok ((textPackedWordsData data).regs.rdx.toNat,current.regs.r9.toNat,true),output) := by
    intro output
    rw [lengthRegister]
    simpa only [entry.latin] using text_packed_words_refine_old tables data output entry.packed
  exact text_latin_rejected_refines_world owned current base size (textPackedWordsData data).regs.rdx
    pending initial (resources.congr memory registers) currentSize currentOffset currentInvalid
    tables data.regs.rdi.toNat objectSize span

theorem text_packed_latin_rejected_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (tables : Mochi.Disk.R2.Read.T) (entry : TextPackedLatinEntryInputs retained data base)
    (resources : TextDamageResources owned (textPackedData (textPrologueData data)) base pending)
    (sizeWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      (base+2113880).toBitVec 8=some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (invalid : size.toNat<(textPackedWordsData data).regs.r9.toNat ∨
      size.toNat-(textPackedWordsData data).regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat) :
    ∀ steps, safePrefix textMachine (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_latin_rejected_world retained owned data base size pending initial tables entry resources sizeWord objectSize invalid)

theorem text_packed_latin_rejected_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (tables : Mochi.Disk.R2.Read.T) (entry : TextPackedLatinEntryInputs retained data base)
    (resources : TextDamageResources owned (textPackedData (textPrologueData data)) base pending)
    (sizeWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      (base+2113880).toBitVec 8=some (size.toNat : Int))
    (objectSize : tables.obj.size=size.toNat)
    (invalid : size.toNat<(textPackedWordsData data).regs.r9.toNat ∨
      size.toNat-(textPackedWordsData data).regs.r9.toNat<(textPackedWordsData data).regs.rdx.toNat) :
    ∃ final : WorldState ProcessWorld, (fun final => ErrorDamagedResult initial pending final ∧
      (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending)) final :=
  text_eventually_witness _ _ (text_packed_latin_rejected_world retained owned data base size pending initial tables entry resources sizeWord objectSize invalid)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_latin_rejected_world
#print axioms Mochi.Machine.Mread.text_packed_latin_rejected_safe
#print axioms Mochi.Machine.Mread.text_packed_latin_rejected_witness
