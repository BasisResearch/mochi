import MochiMread.TextAdviceMaps

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Values retained across every descriptor visit and every admitted advisory reply. -/
structure TextAdviceFrame (data current : MachineData) : Prop where
  memory : current.dmem=data.dmem
  vectors : current.zmms=data.zmms
  stack : current.regs.rsp=data.regs.rsp
  rbp : current.regs.rbp=data.regs.rbp
  r9 : current.regs.r9=data.regs.r9
  r12 : current.regs.r12=data.regs.r12
  r13 : current.regs.r13=data.regs.r13
  r14 : current.regs.r14=data.regs.r14
  r15 : current.regs.r15=data.regs.r15

theorem TextAdviceFrame.refl (data : MachineData) : TextAdviceFrame data data :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem TextAdviceFrame.finish (data current : MachineData)
    (frame : TextAdviceFrame data current) (result : Return)
    (rcx r11 : UInt64) (flags : StatusFlags) :
    TextAdviceFrame data (Syscall.finish current result rcx r11 flags) :=
  ⟨frame.memory,frame.vectors,frame.stack,frame.rbp,frame.r9,frame.r12,
   frame.r13,frame.r14,frame.r15⟩

structure TextAdviceLoop (data : MachineData) (base : Int64) (index : Nat)
    (current : MachineData) : Prop where
  frame : TextAdviceFrame data current
  table : current.regs.rbx=(base+2118016).toUInt64
  advice : current.regs.rdx=4
  cursor : current.regs.r8.toNat=index

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextAdviceFrame.refl
#print axioms Mochi.Machine.Mread.TextAdviceFrame.finish
