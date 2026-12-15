import MochiMread.TextLatinGlobalsFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem text_escaped_saved_word_frame (data : MachineData) (base : Int64)
    (position : Nat) (listed : position∈[16,24,32]) :
    Mem.loadInt (textEscapedCallData data base).dmem
        ((textPrologueData data).regs.rsp+UInt64.ofNat position).toBitVec 8=
      Mem.loadInt (textPrologueData data).dmem
        ((textPrologueData data).regs.rsp+UInt64.ofNat position).toBitVec 8 := by
  let stack := (textPrologueData data).regs.rsp
  let arguments : MachineData := {textPrologueData data with
    regs := {(textPrologueData data).regs with rsi := stack,rdx := stack+8}}
  have frame := nearCallData_memory
    (fun address => ∃ index : Nat, index<8 ∧
      address=(stack+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index)
    arguments (base+397) (by
      rintro address ⟨index,inside,rfl⟩ slot small
      have bound : position+8≤64 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        omega
      have gap : position+8+8≤0 ∨ 0+8≤position+8 := by omega
      have separate := text_forward_stack_words_disjoint (stack-8) (position+8) 0 index slot
        bound (by decide) inside small gap
      have readAddress : (stack+UInt64.ofNat position).toBitVec=
          (stack-8).toBitVec+BitVec.ofNat 64 (position+8) := by
        simp only [UInt64.toBitVec_add,UInt64.toBitVec_sub,UInt64.toBitVec_ofNat',
          show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.ofNat_add,
          show BitVec.ofNat 64 8=8#64 by rfl]
        rw [BitVec.add_comm (BitVec.ofNat 64 position) 8#64,←BitVec.add_assoc,BitVec.sub_add_cancel]
      rw [readAddress]
      simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero,
        UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl] using separate)
  exact loadInt_frame _ 8 frame (fun index inside => ⟨index,inside,rfl⟩)

theorem text_escaped_saved_rbx_word (data : MachineData) (base : Int64) :
    Mem.loadInt (textEscapedCallData data base).dmem
      ((textPrologueData data).regs.rsp+16).toBitVec 8=some (data.regs.rbx.toNat : Int) := by
  have frame := text_escaped_saved_word_frame data base 16 (by decide)
  rw [show UInt64.ofNat 16=(16 : UInt64) by rfl] at frame
  exact frame.trans (text_prologue_rbx_word data)

theorem text_escaped_saved_rbp_word (data : MachineData) (base : Int64) :
    Mem.loadInt (textEscapedCallData data base).dmem
      ((textPrologueData data).regs.rsp+24).toBitVec 8=some (data.regs.rbp.toNat : Int) := by
  have frame := text_escaped_saved_word_frame data base 24 (by decide)
  rw [show UInt64.ofNat 24=(24 : UInt64) by rfl] at frame
  exact frame.trans (text_prologue_rbp_word data)

theorem text_escaped_caller_return_word (data : MachineData) (base : Int64) :
    Mem.loadInt (textEscapedCallData data base).dmem ((textPrologueData data).regs.rsp+32).toBitVec 8=
      Mem.loadInt data.dmem data.regs.rsp.toBitVec 8 := by
  have frame := text_escaped_saved_word_frame data base 32 (by decide)
  rw [show UInt64.ofNat 32=(32 : UInt64) by rfl] at frame
  exact frame.trans (text_prologue_return_word data)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_saved_word_frame
#print axioms Mochi.Machine.Mread.text_escaped_saved_rbx_word
#print axioms Mochi.Machine.Mread.text_escaped_saved_rbp_word
#print axioms Mochi.Machine.Mread.text_escaped_caller_return_word
