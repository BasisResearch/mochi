import MochiMread.AdviceMaps
import MochiMread.AdviceReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Live registers and physical bytes retained throughout the native advice loop. -/
structure PutSliceAdviceFrame (data current : MachineData) : Prop where
  memory : current.dmem=data.dmem
  vectors : current.zmms=data.zmms
  stack : current.regs.rsp=data.regs.rsp
  r8 : current.regs.r8=data.regs.r8
  r9 : current.regs.r9=data.regs.r9
  r14 : current.regs.r14=data.regs.r14
  r15 : current.regs.r15=data.regs.r15

/-- Native advice begins with its full live register and byte frame. -/
theorem PutSliceAdviceFrame.refl (data : MachineData) : PutSliceAdviceFrame data data :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Any native syscall return frame retains every live advice-loop value. -/
theorem PutSliceAdviceFrame.finish (data current : MachineData)
    (frame : PutSliceAdviceFrame data current) (result : Return)
    (rcx r11 : UInt64) (flags : StatusFlags) :
    PutSliceAdviceFrame data (Syscall.finish current result rcx r11 flags) :=
  ⟨frame.memory,frame.vectors,frame.stack,frame.r8,frame.r9,frame.r14,frame.r15⟩

/-- A completed advice loop retains the sufficient pre-POP caller frame. -/
theorem PutSliceAdviceFrame.pop_frame (data initial current : MachineData)
    (frame : PutSliceAdviceFrame initial current) (original : PutSlicePopFrame data initial) :
    PutSlicePopFrame data current :=
  ⟨frame.vectors.trans original.vectors,frame.stack.trans original.stack,
   frame.r14.trans original.r14,frame.r15.trans original.r15⟩

/-- Current physical table position at the actual first descriptor-load instruction. -/
structure PutSliceAdviceLoop (data : MachineData) (base : Int64) (index : Nat)
    (current : MachineData) : Prop where
  frame : PutSliceAdviceFrame data current
  table : current.regs.rbp=(base+2119584).toUInt64
  advice : current.regs.rdx=4
  cursor : current.regs.r10.toNat=index

end Mochi.Machine.Mread
