import MochiMmap.OpenSave
import MochiMmap.SavedStack

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

theorem open_saved_memory (large : Bool) (caller : MachineData) (initEntry : Int64) :
    (openSavedData large caller initEntry).dmem = (sliceSavedData caller).dmem := by
  simp [openSavedData,sliceSavedData,pushedData,MachineData.setReg,Reg64s.set_low_W64,
    Reg64s.set64,Reg64s.get64,BitVec.sub_sub]

theorem open_saved_stack (large : Bool) (caller : MachineData) (initEntry : Int64) :
    (openSavedData large caller initEntry).regs.rsp.toBitVec =
      caller.regs.rsp.toBitVec-32#64-BitVec.ofNat 64 (openFrameSize large) := by
  simp [openSavedData,pushedData,MachineData.setReg,Reg64s.set_low_W64,
    Reg64s.set64,Reg64s.get64,BitVec.sub_sub]

/-- The constructor's real saves provide all later caller-return resources. -/
theorem OpenReturnStack.saved (large : Bool) (caller : MachineData) (initEntry stop : Int64)
    (word : Int) (hret : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 = some word)
    (hvalue : BitVec.ofInt 64 word = stop.toBitVec) :
    OpenReturnStack large (openSavedData large caller initEntry) caller stop := by
  have hs := SliceReturnStack.saved caller stop word hret hvalue
  have hslice : (sliceSavedData caller).regs.rsp.toBitVec = caller.regs.rsp.toBitVec-56#64 := by
    simp [sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,BitVec.sub_sub]
  have hbase : (openSavedData large caller initEntry).regs.rsp.toBitVec+
      BitVec.ofNat 64 (openFrameSize large) = (sliceSavedData caller).regs.rsp.toBitVec+24#64 := by
    rw [open_saved_stack,BitVec.sub_add_cancel,hslice]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [open_saved_memory,hbase]
    exact hs.rbx
  · rw [open_saved_memory,hbase]
    simpa only [BitVec.add_assoc,show (24#64+8#64)=32#64 by decide] using hs.rbp
  · rw [open_saved_memory,hbase]
    simpa only [BitVec.add_assoc,show (24#64+16#64)=40#64 by decide] using hs.r12
  · rw [open_saved_memory,hbase]
    simpa only [BitVec.add_assoc,show (24#64+24#64)=48#64 by decide] using hs.r13
  · rw [open_saved_memory,hbase]
    simpa only [BitVec.add_assoc,show (24#64+32#64)=56#64 by decide] using hs.returnPC
  · rw [hbase]
    simpa only [BitVec.add_assoc,show (24#64+32#64)=56#64 by decide] using hs.stack
  · simp [openSavedData,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,Reg64s.get64]
  · simp [openSavedData,pushedData,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,Reg64s.get64]

/-- Selected byte frames transport the exact constructor return words. -/
theorem OpenReturnStack.frame (owned : BitVec 64 → Prop) (large : Bool)
    (d e caller : MachineData) (stop : Int64) (h : OpenReturnStack large d caller stop)
    (hsp : e.regs.rsp = d.regs.rsp) (h14 : e.regs.r14 = d.regs.r14)
    (h15 : e.regs.r15 = d.regs.r15)
    (hframe : ∀ p, owned p → e.dmem.get? p = d.dmem.get? p)
    (howned : ∀ offset : Nat, offset ∈ [0,8,16,24,32] → ∀ i, i < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 i)) :
    OpenReturnStack large e caller stop := by
  have hload (offset : Nat) (ho : offset ∈ [0,8,16,24,32]) :
      Mem.loadInt e.dmem (e.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+
        BitVec.ofNat 64 offset) 8 =
      Mem.loadInt d.dmem (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+
        BitVec.ofNat 64 offset) 8 := by
    rw [hsp]
    exact loadInt_frame _ _ hframe (howned offset ho)
  refine ⟨?_,?_,?_,?_,?_,?_,h14.trans h.r14,h15.trans h.r15⟩
  · obtain ⟨v,hv,hvalue⟩ := h.rbx
    refine ⟨v,?_,hvalue⟩
    have hzero := hload 0 (by decide)
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hzero
    exact hzero.trans hv
  · obtain ⟨v,hv,hvalue⟩ := h.rbp
    exact ⟨v,(hload 8 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := h.r12
    exact ⟨v,(hload 16 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := h.r13
    exact ⟨v,(hload 24 (by decide)).trans hv,hvalue⟩
  · obtain ⟨v,hv,hvalue⟩ := h.returnPC
    exact ⟨v,(hload 32 (by decide)).trans hv,hvalue⟩
  · simpa only [hsp] using h.stack

end Mochi.Machine.Mmap
