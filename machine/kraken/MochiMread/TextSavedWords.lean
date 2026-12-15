import MochiMread.TextRawTransfer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_prologue_rbx_word (data : MachineData) :
    Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+16).toBitVec 8=
      some (data.regs.rbx.toNat : Int) := by
  rw [text_prologue_registers]
  simp only [UInt64.sub_add_cancel]
  simp only [textPrologueData,pushedData,Reg64s.get64,Reg64s.set64,UInt64.toBitVec_sub,
    show (8 : UInt64).toBitVec=8#64 by rfl]
  rw [load_stored_u64]
  rfl

theorem text_prologue_rbp_word (data : MachineData) :
    Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+24).toBitVec 8=
      some (data.regs.rbp.toNat : Int) := by
  have address : (textPrologueData data).regs.rsp+24=data.regs.rsp-8 := by
    rw [text_prologue_registers]
    change (data.regs.rsp-8-8-16)+24=data.regs.rsp-8
    rw [show (24 : UInt64)=16+8 by rfl,←UInt64.add_assoc,UInt64.sub_add_cancel,UInt64.sub_add_cancel]
  rw [address]
  let first := pushedData data .rbp
  have frame := pushedData_protected
    (fun p => ∃ index : Nat, index<8 ∧ p=data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    first .rbx (by
      rintro p ⟨index,inside,rfl⟩ other otherInside
      have separate := stack_words_disjoint data.regs.rsp.toBitVec 8 16 index other
        (by decide) (by decide) inside otherInside (by decide)
      simpa only [first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
        show 8#64+8#64=16#64 by rfl] using separate)
  change Mem.loadInt (pushedData first .rbx).dmem (data.regs.rsp-8).toBitVec 8=_
  rw [loadInt_frame _ 8 frame (by
    intro index inside
    refine ⟨index,inside,?_⟩
    simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl])]
  change Mem.loadInt (Mem.storeInt data.dmem (data.regs.rsp.toBitVec-8#64) 8 data.regs.rbp.toBitVec.toInt)
    (data.regs.rsp-8).toBitVec 8=_
  simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
  rw [load_stored_u64]
  rfl

theorem text_forward_stack_words_disjoint (sp : UInt64) (first last index other : Nat)
    (firstBound : first≤64) (lastBound : last≤64) (indexBound : index<8) (otherBound : other<8)
    (gap : first+8≤last ∨ last+8≤first) :
    sp.toBitVec+BitVec.ofNat 64 first+BitVec.ofNat 64 index≠
      sp.toBitVec+BitVec.ofNat 64 last+BitVec.ofNat 64 other := by
  intro equal
  have numeric := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,UInt64.toNat_toBitVec] at numeric
  have bounded := sp.toBitVec.isLt
  simp only [UInt64.toNat_toBitVec] at bounded
  omega

end Mochi.Machine.Mread
