import MochiMread.TextSlicePrologueFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The escaped raw slice resources are represented before the native span writes its scratch results. -/
def textEscapedRawData (data : MachineData) (base : Int64) (size pointer : UInt64)
    (offset length : Nat) : MachineData :=
  {data with
    dmem := (textEscapedCallData data base).dmem
    regs := {data.regs with
      rdi := pointer, rsi := size, rdx := UInt64.ofNat offset,
      rcx := UInt64.ofNat length, r9 := UInt64.ofNat length}}

/-- Empty-slice resources transfer across the actual selected heap frame and decoded arguments. -/
theorem PutSliceZeroInputs.heapFrame {owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {counter : UInt64} (inputs : PutSliceZeroInputs owned before base stop counter)
    (frame : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address)
    (stack : after.regs.rsp=before.regs.rsp) (size : after.regs.rsi=before.regs.rsi)
    (offset : after.regs.rdx=before.regs.rdx) (length : after.regs.rcx=before.regs.rcx)
    (slots : PutSliceStackWords after 4) : PutSliceZeroInputs owned after base stop counter := by
  constructor
  case code => exact bytesAt_frame frame inputs.codeOwned inputs.code
  case codeOwned => exact inputs.codeOwned
  case counterOwned => exact inputs.counterOwned
  case stackOwned => simpa only [stack] using inputs.stackOwned
  case separate => simpa only [stack] using inputs.separate
  case slots => exact slots
  case returnWord =>
    rw [stack,loadInt_frame _ 8 frame inputs.stackOwned]
    exact inputs.returnWord
  case counterWord =>
    rw [loadInt_frame _ 8 frame inputs.counterOwned]
    exact inputs.counterWord
  case counterBound => exact inputs.counterBound
  case empty => simpa only [length] using inputs.empty
  case offsetBound => simpa only [offset,size] using inputs.offsetBound
  case outside => exact inputs.outside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.PutSliceZeroInputs.heapFrame
