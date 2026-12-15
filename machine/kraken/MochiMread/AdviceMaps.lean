import MochiMread.AdviceDiscard

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Readable physical mapping descriptors at every live opened-table slot. -/
structure PutSliceAdviceMaps (memory : DataMem) (base : Int64) (count : Nat) : Prop where
  bounded : count≤24
  countWord : Mem.loadInt memory (base+2119560).toBitVec 8=some (count : Int)
  descriptors : ∀ index, index<count → ∃ (descriptor address length : UInt64),
    Mem.loadInt memory ((base+2119584).toBitVec+BitVec.ofNat 64 index*8#64) 8=
      some (descriptor.toNat : Int) ∧
    Mem.loadInt memory descriptor.toBitVec 8=some (address.toNat : Int) ∧
    Mem.loadInt memory (descriptor.toBitVec+8#64) 8=some (length.toNat : Int)

/-- Each advisory reply retains the native mapping-loop index, all ordinary bytes and saved slots. -/
theorem put_slice_advice_reply_frame (data : MachineData) (result : Return)
    (rcx r11 : UInt64) (flags : StatusFlags) :
    (finish data result rcx r11 flags).dmem=data.dmem ∧
    (finish data result rcx r11 flags).zmms=data.zmms ∧
    (finish data result rcx r11 flags).regs.r10=data.regs.r10 ∧
    (finish data result rcx r11 flags).regs.rbp=data.regs.rbp ∧
    (finish data result rcx r11 flags).regs.rdx=data.regs.rdx ∧
    (finish data result rcx r11 flags).regs.r8=data.regs.r8 ∧
    (finish data result rcx r11 flags).regs.r9=data.regs.r9 ∧
    (finish data result rcx r11 flags).regs.rsp=data.regs.rsp ∧
    (finish data result rcx r11 flags).regs.r14=data.regs.r14 ∧
    (finish data result rcx r11 flags).regs.r15=data.regs.r15 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Indexed native address arithmetic selects exactly the represented table word. -/
theorem put_slice_advice_slot_address (data : MachineData) (base : Int64) (index : Nat)
    (table : data.regs.rbp=(base+2119584).toUInt64)
    (cursor : data.regs.r10.toNat=index) :
    data.regs.rbp.toBitVec+data.regs.r10.toBitVec*8#64=
      (base+2119584).toBitVec+BitVec.ofNat 64 index*8#64 := by
  rw [table,Int64.toBitVec_toUInt64]
  have indexBits : data.regs.r10.toBitVec=BitVec.ofNat 64 index := by
    rw [←cursor]
    simp
  rw [indexBits]

end Mochi.Machine.Mread
