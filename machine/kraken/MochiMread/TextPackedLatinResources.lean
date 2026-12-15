import MochiMread.TextPackedLatinComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Physical resources after the specified native stores, with the caller saves supplied by the prologue proofs. -/
structure TextPackedLatinResources (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (bytes pending : ByteArray) : Prop where
  prefixInputs : TextLatinPrefixInputs (textPackedData (textPrologueData data)) base size offset pointer counter count
  resources : TextLatinStreamResources (textSavedOwner retained (textPrologueData data).regs.rsp)
    (textPackedData (textPrologueData data)) base (pointer+offset) bytes
  length : bytes.size=(textPackedData (textPrologueData data)).regs.r9.toNat
  nonwrapping : (pointer+offset).toNat+bytes.size<18446744073709551616
  separate : ∀ address, textSavedOwner retained (textPrologueData data).regs.rsp address → ∀ slot, slot<8 →
    address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot
  pendingAt : BytesAt (textPackedData (textPrologueData data)).dmem (base+2118240).toBitVec pending.toList
  countWord : Mem.loadInt (textPackedData (textPrologueData data)).dmem
    (base+2118208).toBitVec 8=some (pending.size : Int)
  slots : TextLatinSlots (textPackedData (textPrologueData data)).dmem base
  bound : pending.size≤65536
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ position : Nat, position∈[267,271,272,273] → base+Int64.ofNat position≠stop

/-- Actual prologue stores establish both saved registers and retain the actual incoming return word. -/
theorem TextPackedLatinResources.toSpan {retained : BitVec 64 → Prop} {data : MachineData}
    {base stop : Int64} {size offset pointer counter : UInt64} {count : Nat} {bytes pending : ByteArray}
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending) :
    TextLatinSpanInputs (textSavedOwner retained (textPrologueData data).regs.rsp)
      (textPackedData (textPrologueData data)) base stop size offset pointer counter count bytes pending
      data.regs.rbx data.regs.rbp := by
  refine ⟨inputs.prefixInputs,inputs.resources,inputs.length,inputs.nonwrapping,inputs.separate,
    inputs.pendingAt,inputs.countWord,inputs.slots,inputs.bound,?_,?_,?_,?_,inputs.outside⟩
  · exact text_saved_owner_word retained (textPrologueData data).regs.rsp
  · exact text_packed_prologue_rbx_word data
  · exact text_packed_prologue_rbp_word data
  · change Mem.loadInt (textPackedData (textPrologueData data)).dmem
      ((textPrologueData data).regs.rsp+32).toBitVec 8=some stop.toInt
    rw [text_packed_prologue_return_word]
    exact inputs.returnWord

theorem TextPackedLatinResources.offsetValue {retained : BitVec 64 → Prop} {data : MachineData}
    {base stop : Int64} {size offset pointer counter : UInt64} {count : Nat} {bytes pending : ByteArray}
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending) :
    offset=(textPackedWordsData data).regs.rdx := by
  have stored := text_packed_offset_word (textPrologueData data)
  have represented := inputs.prefixInputs.offsetWord
  change Mem.loadInt (textPackedData (textPrologueData data)).dmem
    (textPrologueData data).regs.rsp.toBitVec 8=some (offset.toNat : Int) at represented
  rw [stored] at represented
  have equal := Option.some.inj represented
  have numeric : (textPackedWordsData data).regs.rdx.toNat=offset.toNat := by
    exact Int.ofNat_inj.mp equal
  exact UInt64.toNat_inj.mp numeric.symm

theorem TextPackedLatinResources.lengthValue {retained : BitVec 64 → Prop} {data : MachineData}
    {base stop : Int64} {size offset pointer counter : UInt64} {count : Nat} {bytes pending : ByteArray}
    (inputs : TextPackedLatinResources retained data base stop size offset pointer counter count bytes pending) :
    bytes.size=(textPackedWordsData data).regs.r9.toNat := inputs.length

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextPackedLatinResources.toSpan
#print axioms Mochi.Machine.Mread.TextPackedLatinResources.offsetValue
#print axioms Mochi.Machine.Mread.TextPackedLatinResources.lengthValue
