import MochiMread.TextLatinEmpty

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem TextLatinCursor.rebase {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {origin : UInt64} {bytes pending : ByteArray} {index : Nat}
    {state : WorldState ProcessWorld}
    (cursor : TextLatinCursor owned after base origin bytes index pending state)
    (frame : StringFrame owned before after) :
    TextLatinCursor owned before base origin bytes index pending state :=
  ⟨frame.trans cursor.frame,cursor.source,cursor.ending,cursor.buffer,cursor.descriptor,
   cursor.pendingAt,cursor.countWord,cursor.slots,cursor.bound,cursor.live⟩

theorem TextLatinCompleteResult.rebase {owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {origin : UInt64} {bytes pending : ByteArray} {initial : OutputWorld}
    {savedRbx savedRbp : UInt64} {final : WorldState ProcessWorld}
    (frame : StringFrame owned
      {before with regs := {before.regs with
        rsp := before.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}}
      {after with regs := {after.regs with
        rsp := after.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}})
    (result : TextLatinCompleteResult owned after base stop origin bytes initial pending savedRbx savedRbp final) :
    TextLatinCompleteResult owned before base stop origin bytes initial pending savedRbx savedRbp final := by
  rcases result with success | failed
  · obtain ⟨position,stderr,remaining,cursor,output⟩ := success
    exact Or.inl ⟨position,stderr,remaining,cursor.rebase frame,output⟩
  · exact Or.inr failed

theorem TextLatinPrefixResult.memoryFrame {owned : BitVec 64 → Prop} {data : MachineData}
    {base : Int64} {offset pointer counter : UInt64} {world : OutputWorld}
    {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot) :
    ∀ address, owned address → final.cpu.data.dmem.get? address=data.dmem.get? address := by
  intro address member
  have memory := result.frame.memory
  change final.cpu.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8
    (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0) at memory
  rw [memory]
  exact Mem.get?_storeInt_of_ne _ _ _ 8 _ (separate address member)

theorem TextLatinPrefixResult.restoredFrame {owned : BitVec 64 → Prop} {data : MachineData}
    {base : Int64} {offset pointer counter : UInt64} {world : OutputWorld}
    {final : WorldState ProcessWorld} (savedRbx savedRbp : UInt64)
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot) :
    StringFrame owned
      {data with regs := {data.regs with
        rsp := data.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}}
      {final.cpu.data with regs := {final.cpu.data.regs with
        rsp := final.cpu.data.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}} := by
  refine ⟨⟨rfl,result.frame.vectors,?_,rfl,rfl,
    result.frame.r12,result.frame.r13,result.frame.r14,result.frame.r15⟩,result.memoryFrame separate⟩
  have stack : final.cpu.data.regs.rsp=data.regs.rsp := result.frame.stack
  change final.cpu.data.regs.rsp+16+8+8+8=data.regs.rsp+16+8+8+8
  rw [stack]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinCursor.rebase
#print axioms Mochi.Machine.Mread.TextLatinCompleteResult.rebase
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.memoryFrame
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.restoredFrame
