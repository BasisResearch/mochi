import MochiMread.TextSliceHeapFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem text_raw_tail_stack_address (stack : UInt64) (index : Nat) (inside : index<4) :
    (stack+16+8+8).toBitVec-BitVec.ofNat 64 (8*(index+1))=
      (stack+UInt64.ofNat (24-8*index)).toBitVec := by
  have cases : index=0 ∨ index=1 ∨ index=2 ∨ index=3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  all_goals
    simp only [UInt64.toBitVec_add]
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

/-- The two saved words and two actual span outputs provide all four writable slice save slots. -/
theorem text_escaped_raw_slice_slots {owned : BitVec 64 → Prop} {data encoded : MachineData}
    {base pc : Int64} {offset length : Nat} {size pointer : UInt64} {final : MachineState}
    (returned : SpanReturn owned (textEscapedCallData data base) offset length 0 ⟨encoded,pc⟩)
    (ready : TextRawTransferReady encoded size pointer data.regs.rbx data.regs.rbp final)
    (rbxOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+16).toBitVec+BitVec.ofNat 64 index))
    (rbpOwned : ∀ index, index<8 →
      owned (((textPrologueData data).regs.rsp+24).toBitVec+BitVec.ofNat 64 index)) :
    PutSliceStackWords final.data 4 := by
  obtain ⟨memory,vectors,registers⟩ := ready
  intro index inside
  change ∃ old, Mem.loadInt final.data.dmem
    (final.data.regs.rsp.toBitVec-BitVec.ofNat 64 (8*(index+1))) 8=some old
  rw [memory,registers,text_raw_tail_stack_address encoded.regs.rsp index inside]
  have cases : index=0 ∨ index=1 ∨ index=2 ∨ index=3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨_,returned.textRbpWord rbpOwned⟩
  · exact ⟨_,returned.textRbxWord rbxOwned⟩
  · exact ⟨_,returned.textLengthWord⟩
  · rw [show UInt64.ofNat (24-8*3)=(0 : UInt64) by rfl,UInt64.add_zero]
    exact ⟨_,returned.textOffsetWord⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_raw_tail_stack_address
#print axioms Mochi.Machine.Mread.text_escaped_raw_slice_slots
