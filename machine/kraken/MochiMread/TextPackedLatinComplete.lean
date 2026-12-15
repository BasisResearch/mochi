import MochiMread.TextPackedLocalWords
import MochiMread.TextLatinSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure TextPackedLatinEntryInputs (retained : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutTextBytes
  codeOwned : ∀ index, index<readerPutTextBytes.length → retained (base.toBitVec+BitVec.ofNat 64 index)
  savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
    ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  slots : PutSliceStackWords data 2
  localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
    ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
      BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  offsetWritable : ∃ old : Int,
    Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old
  lengthWritable : ∃ old : Int,
    Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old
  packed : data.regs.rdi.toBitVec.getLsbD 62=false
  latin : data.regs.rdi.toBitVec.msb=true

/-- The packed entry, all admitted Latin-span instructions and the actual return compose. -/
theorem text_packed_latin_world (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size offset pointer counter : UInt64) (count : Nat)
    (bytes pending : ByteArray) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (entry : TextPackedLatinEntryInputs retained data base)
    (span : TextLatinSpanInputs (textSavedOwner retained (textPrologueData data).regs.rsp)
      (textPackedData (textPrologueData data)) base stop size offset pointer counter count bytes pending
      data.regs.rbx data.regs.rbp) :
    Eventually textMachine (TextPackedLatinResult retained data base stop (pointer+offset) bytes initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨oldOffset,offsetWritable⟩ := entry.offsetWritable
  obtain ⟨oldLength,lengthWritable⟩ := entry.lengthWritable
  have entered := text_packed_latin_prefix_world retained data base initial tables oldOffset oldLength
    entry.code entry.codeOwned entry.savesSeparate entry.slots entry.localsSeparate
    offsetWritable lengthWritable entry.packed entry.latin
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,ready,sameWorld⟩
  change pc=base+62 at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have memory : current.dmem=(textPackedData (textPrologueData data)).dmem := ready.memory
  have registers : current.regs=(textPackedData (textPrologueData data)).regs := ready.registers
  have completed := text_latin_from_span_world
    (textSavedOwner retained (textPrologueData data).regs.rsp) current base stop size offset pointer counter
    count bytes pending data.regs.rbx data.regs.rbp initial (span.congr memory registers)
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  exact result.packedEntry ready entry.savesSeparate entry.localsSeparate

theorem text_packed_latin_safe (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size offset pointer counter : UInt64) (count : Nat)
    (bytes pending : ByteArray) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (entry : TextPackedLatinEntryInputs retained data base)
    (span : TextLatinSpanInputs (textSavedOwner retained (textPrologueData data).regs.rsp)
      (textPackedData (textPrologueData data)) base stop size offset pointer counter count bytes pending
      data.regs.rbx data.regs.rbp) :
    ∀ steps, safePrefix textMachine (TextPackedLatinResult retained data base stop (pointer+offset) bytes initial pending)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_latin_world retained data base stop size offset pointer counter count
    bytes pending initial tables entry span)

theorem text_packed_latin_witness (retained : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size offset pointer counter : UInt64) (count : Nat)
    (bytes pending : ByteArray) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (entry : TextPackedLatinEntryInputs retained data base)
    (span : TextLatinSpanInputs (textSavedOwner retained (textPrologueData data).regs.rsp)
      (textPackedData (textPrologueData data)) base stop size offset pointer counter count bytes pending
      data.regs.rbx data.regs.rbp) :
    ∃ final, TextPackedLatinResult retained data base stop (pointer+offset) bytes initial pending final :=
  text_eventually_witness _ _ (text_packed_latin_world retained data base stop size offset pointer counter count
    bytes pending initial tables entry span)

theorem text_put_text_packed_latin_spec (tables : Mochi.Disk.R2.Read.T) (data : MachineData)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false) (latin : data.regs.rdi.toBitVec.msb=true)
    (lengthBound : (textPackedWordsData data).regs.r9.toNat≤tables.obj.size)
    (offsetBound : (textPackedWordsData data).regs.rdx.toNat≤tables.obj.size-(textPackedWordsData data).regs.r9.toNat) :
    Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.put (Mochi.Disk.R2.Read.latin1
        (tables.obj.extract (textPackedWordsData data).regs.rdx.toNat
          ((textPackedWordsData data).regs.rdx.toNat+(textPackedWordsData data).regs.r9.toNat))) := by
  apply text_put_text_latin_spec tables data.regs.rdi.toNat
    (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat
  · intro output
    simpa only [latin] using text_packed_words_refine_old tables data output packed
  · exact lengthBound
  · exact offsetBound

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_latin_world
#print axioms Mochi.Machine.Mread.text_packed_latin_safe
#print axioms Mochi.Machine.Mread.text_packed_latin_witness
#print axioms Mochi.Machine.Mread.text_put_text_packed_latin_spec
