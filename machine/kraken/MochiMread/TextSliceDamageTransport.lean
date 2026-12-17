import MochiMread.TextDamageStableFrame
import MochiMread.TextSliceDamageWorld
import MochiMread.PutSliceDamageSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Rejected-slice physical resources retain their meaning with equal RAM and registers and arbitrary flags. -/
theorem PutSliceDamageInputs.congr {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {pending : ByteArray} (inputs : PutSliceDamageInputs retained owned before base pending)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    PutSliceDamageInputs retained owned after base pending := by
  have projectedStack : (putSliceDamageProjection after).regs.rsp=(putSliceDamageProjection before).regs.rsp := by
    simp only [putSliceDamageProjection,registers]
  constructor
  case code => simpa only [memory] using inputs.code
  case codeOwned => exact inputs.codeOwned
  case slots => simpa only [PutSliceStackWords,memory,registers] using inputs.slots
  case invalid => simpa only [registers] using inputs.invalid
  case handler =>
    apply DamagedInitialResources.stackFrame owned (putSliceDamageProjection before)
      (putSliceDamageProjection after) (base-1104) pending inputs.handler
    · intro address member
      change after.dmem.get? address=before.dmem.get? address
      rw [memory]
    · exact projectedStack
  case handlerOwned =>
    intro address member
    exact inputs.handlerOwned address ((damaged_initial_read_stack projectedStack).mp member)
  case separate => simpa only [registers] using inputs.separate

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.PutSliceDamageInputs.congr
