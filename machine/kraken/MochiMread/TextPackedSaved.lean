import MochiMread.TextSavedWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_packed_saved_word_frame (data : MachineData) (offset : Nat) (saved : offset∈[16,24]) :
    Mem.loadInt (textPackedData data).dmem (data.regs.rsp+UInt64.ofNat offset).toBitVec 8=
      Mem.loadInt data.dmem (data.regs.rsp+UInt64.ofNat offset).toBitVec 8 := by
  have frame := text_packed_frame
    (fun address => ∃ index : Nat, index<8 ∧
      address=(data.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index)
    data (by
      rintro address ⟨index,inside,rfl⟩ localOffset localSlot other otherInside
      have offsetBound : offset≤64 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at saved
        omega
      have localBound : localOffset≤64 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at localSlot
        omega
      have gap : offset+8≤localOffset ∨ localOffset+8≤offset := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at saved localSlot
        omega
      simpa only [UInt64.toBitVec_add,UInt64.toBitVec_ofNat'] using
        text_forward_stack_words_disjoint data.regs.rsp offset localOffset index other
          offsetBound localBound inside otherInside gap)
  exact loadInt_frame _ 8 frame (fun index inside => ⟨index,inside,rfl⟩)

theorem text_packed_prologue_rbx_word (data : MachineData) :
    Mem.loadInt (textPackedData (textPrologueData data)).dmem
      ((textPrologueData data).regs.rsp+16).toBitVec 8=some (data.regs.rbx.toNat : Int) := by
  have frame := text_packed_saved_word_frame (textPrologueData data) 16 (by decide)
  have literal : UInt64.ofNat 16=(16 : UInt64) := rfl
  rw [literal] at frame
  rw [frame]
  exact text_prologue_rbx_word data

theorem text_packed_prologue_rbp_word (data : MachineData) :
    Mem.loadInt (textPackedData (textPrologueData data)).dmem
      ((textPrologueData data).regs.rsp+24).toBitVec 8=some (data.regs.rbp.toNat : Int) := by
  have frame := text_packed_saved_word_frame (textPrologueData data) 24 (by decide)
  have literal : UInt64.ofNat 24=(24 : UInt64) := rfl
  rw [literal] at frame
  rw [frame]
  exact text_prologue_rbp_word data

end Mochi.Machine.Mread
