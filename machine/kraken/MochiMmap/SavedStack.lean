import MochiMmap.SliceSave
import MochiMmap.SliceReturn

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Disjoint eight-byte stack words retain their loads across a store. -/
theorem stack_store_other (mem : DataMem) (sp : BitVec 64) (writeOffset readOffset : Nat)
    (value : Int) (hw : writeOffset ≤ 64) (hr : readOffset ≤ 64)
    (hgap : writeOffset+8 ≤ readOffset ∨ readOffset+8 ≤ writeOffset) :
    Mem.loadInt (Mem.storeInt mem (sp-BitVec.ofNat 64 writeOffset) 8 value)
      (sp-BitVec.ofNat 64 readOffset) 8 =
      Mem.loadInt mem (sp-BitVec.ofNat 64 readOffset) 8 := by
  apply Mem.loadInt_congr
  intro i hi
  apply Mem.get?_storeInt_of_ne
  intro j hj
  exact stack_words_disjoint sp readOffset writeOffset i j hr hw hi hj hgap.symm

/-- The four compiled PUSH saves supply the complete later return resource. -/
theorem SliceReturnStack.saved (caller : MachineData) (stop : Int64) (word : Int)
    (hret : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 = some word)
    (hvalue : BitVec.ofInt 64 word = stop.toBitVec) :
    SliceReturnStack (sliceSavedData caller) caller stop := by
  let sp := caller.regs.rsp.toBitVec
  let m1 := Mem.storeInt caller.dmem (sp-8#64) 8 caller.regs.r13.toBitVec.toInt
  let m2 := Mem.storeInt m1 (sp-16#64) 8 caller.regs.r12.toBitVec.toInt
  let m3 := Mem.storeInt m2 (sp-24#64) 8 caller.regs.rbp.toBitVec.toInt
  let m4 := Mem.storeInt m3 (sp-32#64) 8 caller.regs.rbx.toBitVec.toInt
  have hmem : (sliceSavedData caller).dmem = m4 := by
    simp [sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,BitVec.sub_sub,m1,m2,m3,m4,sp]
  have hsp : (sliceSavedData caller).regs.rsp.toBitVec = sp-56#64 := by
    simp [sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,BitVec.sub_sub,sp]
  have hs24 : (sp-56#64)+24#64 = sp-32#64 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have hs32 : (sp-56#64)+32#64 = sp-24#64 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have hs40 : (sp-56#64)+40#64 = sp-16#64 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have hs48 : (sp-56#64)+48#64 = sp-8#64 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have hs56 : (sp-56#64)+56#64 = sp := BitVec.sub_add_cancel sp 56#64
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · obtain ⟨v,hload,hword⟩ := stored_word m3 (sp-32#64) caller.regs.rbx.toBitVec
    refine ⟨v,?_,hword⟩
    rw [hmem,hsp,hs24]
    exact hload
  · obtain ⟨v,hload,hword⟩ := stored_word m2 (sp-24#64) caller.regs.rbp.toBitVec
    refine ⟨v,?_,hword⟩
    rw [hmem,hsp,hs32]
    dsimp only [m4]
    rw [stack_store_other m3 sp 32 24
      caller.regs.rbx.toBitVec.toInt (by decide) (by decide) (by decide)]
    exact hload
  · obtain ⟨v,hload,hword⟩ := stored_word m1 (sp-16#64) caller.regs.r12.toBitVec
    refine ⟨v,?_,hword⟩
    rw [hmem,hsp,hs40]
    dsimp only [m4]
    rw [stack_store_other m3 sp 32 16
      caller.regs.rbx.toBitVec.toInt (by decide) (by decide) (by decide)]
    dsimp only [m3]
    rw [stack_store_other m2 sp 24 16
      caller.regs.rbp.toBitVec.toInt (by decide) (by decide) (by decide)]
    exact hload
  · obtain ⟨v,hload,hword⟩ := stored_word caller.dmem (sp-8#64) caller.regs.r13.toBitVec
    refine ⟨v,?_,hword⟩
    rw [hmem,hsp,hs48]
    dsimp only [m4]
    rw [stack_store_other m3 sp 32 8
      caller.regs.rbx.toBitVec.toInt (by decide) (by decide) (by decide)]
    dsimp only [m3]
    rw [stack_store_other m2 sp 24 8
      caller.regs.rbp.toBitVec.toInt (by decide) (by decide) (by decide)]
    dsimp only [m2]
    rw [stack_store_other m1 sp 16 8
      caller.regs.r12.toBitVec.toInt (by decide) (by decide) (by decide)]
    exact hload
  · refine ⟨word,?_,hvalue⟩
    rw [hmem,hsp,hs56]
    have h32 := stack_store_other m3 sp 32 0
      caller.regs.rbx.toBitVec.toInt (by decide) (by decide) (by decide)
    simp only [BitVec.sub_zero] at h32
    dsimp only [m4]
    rw [h32]
    have h24 := stack_store_other m2 sp 24 0
      caller.regs.rbp.toBitVec.toInt (by decide) (by decide) (by decide)
    simp only [BitVec.sub_zero] at h24
    dsimp only [m3]
    rw [h24]
    have h16 := stack_store_other m1 sp 16 0
      caller.regs.r12.toBitVec.toInt (by decide) (by decide) (by decide)
    simp only [BitVec.sub_zero] at h16
    dsimp only [m2]
    rw [h16]
    have h8 := stack_store_other caller.dmem sp 8 0
      caller.regs.r13.toBitVec.toInt (by decide) (by decide) (by decide)
    simp only [BitVec.sub_zero] at h8
    dsimp only [m1]
    rw [h8]
    exact hret
  · rw [hsp]
    exact BitVec.sub_add_cancel sp 56#64

/-- Protecting the five saved words transports the return resource across
allocation and writes to disjoint output memory. -/
theorem SliceReturnStack.frame (owned : BitVec 64 → Prop) (d e caller : MachineData)
    (stop : Int64) (hstack : SliceReturnStack d caller stop)
    (hsp : e.regs.rsp = d.regs.rsp) (h14 : e.regs.r14 = d.regs.r14) (h15 : e.regs.r15 = d.regs.r15)
    (hframe : ∀ p, owned p → e.dmem.get? p = d.dmem.get? p)
    (howned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ i, i < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 i)) :
    SliceReturnStack e caller stop := by
  have hload (offset : Nat) (ho : offset ∈ [24,32,40,48,56]) :
      Mem.loadInt e.dmem (e.regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8 =
      Mem.loadInt d.dmem (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8 := by
    rw [hsp]
    exact loadInt_frame _ _ hframe (howned offset ho)
  refine ⟨?_,?_,?_,?_,?_,?_,h14.trans hstack.r14,h15.trans hstack.r15⟩
  · obtain ⟨v,hv,hvalue⟩ := hstack.rbx
    exact ⟨v,(hload 24 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := hstack.rbp
    exact ⟨v,(hload 32 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := hstack.r12
    exact ⟨v,(hload 40 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := hstack.r13
    exact ⟨v,(hload 48 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := hstack.returnPC
    exact ⟨v,(hload 56 (by decide)).trans hv,hvalue⟩
  · rw [hsp]
    exact hstack.stack

end Mochi.Machine.Mmap
