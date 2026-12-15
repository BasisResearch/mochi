import MochiMread.TextSavedOwner
import MochiMread.TextPackedSaved

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem text_prologue_return_pointer (data : MachineData) :
    (textPrologueData data).regs.rsp+32=data.regs.rsp := by
  rw [text_prologue_registers]
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add,UInt64.toBitVec_sub,BitVec.sub_sub]
  exact BitVec.sub_add_cancel data.regs.rsp.toBitVec 32#64

/-- The two physical saves preserve the original caller return word. -/
theorem text_prologue_return_word (data : MachineData) :
    Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+32).toBitVec 8=
      Mem.loadInt data.dmem data.regs.rsp.toBitVec 8 := by
  rw [text_prologue_return_pointer]
  let retained := fun address => ∃ index : Nat, index<8 ∧
    address=data.regs.rsp.toBitVec+BitVec.ofNat 64 index
  have frame := text_prologue_frame retained data (by
    rintro address ⟨index,inside,rfl⟩ position listed slot slotInside
    have bounded : position≤64 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega
    have gap : 0+8≤position ∨ position+8≤0 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.sub_zero] using
      stack_words_disjoint data.regs.rsp.toBitVec 0 position index slot
        (by decide) bounded inside slotInside gap)
  exact loadInt_frame _ 8 frame (fun index inside => ⟨index,inside,rfl⟩)

theorem text_packed_return_word_frame (data : MachineData) :
    Mem.loadInt (textPackedData data).dmem (data.regs.rsp+32).toBitVec 8=
      Mem.loadInt data.dmem (data.regs.rsp+32).toBitVec 8 := by
  have frame := text_packed_frame
    (fun address => ∃ index : Nat, index<8 ∧
      address=(data.regs.rsp+32).toBitVec+BitVec.ofNat 64 index)
    data (by
      rintro address ⟨index,inside,rfl⟩ position listed slot slotInside
      have bounded : position≤64 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega
      have gap : 32+8≤position ∨ position+8≤32 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega
      rw [UInt64.toBitVec_add,show (32 : UInt64).toBitVec=BitVec.ofNat 64 32 by rfl]
      exact text_forward_stack_words_disjoint data.regs.rsp 32 position index slot
        (by decide) bounded inside slotInside gap)
  exact loadInt_frame _ 8 frame (fun index inside => ⟨index,inside,rfl⟩)

/-- The complete packed prefix retains the actual incoming return word at the body epilogue's stack offset. -/
theorem text_packed_prologue_return_word (data : MachineData) :
    Mem.loadInt (textPackedData (textPrologueData data)).dmem
        ((textPrologueData data).regs.rsp+32).toBitVec 8=
      Mem.loadInt data.dmem data.regs.rsp.toBitVec 8 := by
  rw [text_packed_return_word_frame,text_prologue_return_word]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_prologue_return_pointer
#print axioms Mochi.Machine.Mread.text_prologue_return_word
#print axioms Mochi.Machine.Mread.text_packed_return_word_frame
#print axioms Mochi.Machine.Mread.text_packed_prologue_return_word
