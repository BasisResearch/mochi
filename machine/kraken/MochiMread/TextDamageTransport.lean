import MochiMread.TextLatinRejectedRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem TextDamageResources.congr {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {pending : ByteArray} (inputs : TextDamageResources owned before base pending)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    TextDamageResources owned after base pending := by
  have projectedRegisters : (spanDamageProjection after).regs=(spanDamageProjection before).regs := by
    simp only [spanDamageProjection,registers]
  constructor
  case code => simpa only [memory] using inputs.code
  case slot => simpa only [memory,registers] using inputs.slot
  case handler =>
    apply DamagedInitialResources.stackFrame owned (spanDamageProjection before) (spanDamageProjection after)
      (base+Int64.ofInt (-2672)) pending inputs.handler
    · intro address member
      change after.dmem.get? address=before.dmem.get? address
      rw [memory]
    · exact congrArg (fun regs => regs.rsp) projectedRegisters
  case separate =>
    intro address member index inside
    have previous : DamagedInitialRead owned (spanDamageProjection before)
        (base+Int64.ofInt (-2672)) address :=
      (damaged_initial_read_registers projectedRegisters).mp member
    simpa only [registers] using inputs.separate address previous index inside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextDamageResources.congr
