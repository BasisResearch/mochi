import MochiMread.TextSpanValidWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem damaged_initial_read_registers {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {address : BitVec 64} (registers : after.regs=before.regs) :
    DamagedInitialRead owned after base address ↔ DamagedInitialRead owned before base address := by
  simp only [DamagedInitialRead,ErrorInitialRead,damaged_die3_arguments,registers]

/-- Every original escaped-span and diagnostic resource admits arbitrary native flags with the same RAM and registers. -/
theorem SpanWorldInputs.congr {retained owned : BitVec 64 → Prop} {tables : Mochi.Disk.R2.Read.T}
    {payload : UInt64} {before after : MachineData} {base stop : Int64} {pending : ByteArray}
    (inputs : SpanWorldInputs retained owned tables payload before base stop pending)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    SpanWorldInputs retained owned tables payload after base stop pending := by
  constructor
  case mapped => simpa only [memory,registers] using inputs.mapped
  case code => simpa only [memory,registers] using inputs.code
  case helper => simpa only [memory,registers] using inputs.helper
  case codeOwned => simpa only [memory,registers] using inputs.codeOwned
  case helperOwned => simpa only [memory,registers] using inputs.helperOwned
  case stackOwned => simpa only [memory,registers] using inputs.stackOwned
  case structureOwned => simpa only [memory,registers] using inputs.structureOwned
  case payloadOwned => simpa only [memory,registers] using inputs.payloadOwned
  case slotDisjoint => simpa only [memory,registers] using inputs.slotDisjoint
  case offsetDisjoint => simpa only [memory,registers] using inputs.offsetDisjoint
  case lengthDisjoint => simpa only [memory,registers] using inputs.lengthDisjoint
  case outputDisjoint => simpa only [memory,registers] using inputs.outputDisjoint
  case offsetSlotDisjoint => simpa only [memory,registers] using inputs.offsetSlotDisjoint
  case lengthSlotDisjoint => simpa only [memory,registers] using inputs.lengthSlotDisjoint
  case outside => simpa only [memory,registers] using inputs.outside
  case helperOutside => simpa only [memory,registers] using inputs.helperOutside
  case offsetWritable => simpa only [memory,registers] using inputs.offsetWritable
  case lengthWritable => simpa only [memory,registers] using inputs.lengthWritable
  case slot => simpa only [memory,registers] using inputs.slot
  case returnWord => simpa only [memory,registers] using inputs.returnWord
  case escaped => simpa only [memory,registers] using inputs.escaped
  case handler =>
    apply DamagedInitialResources.stackFrame owned (spanDamageProjection before)
      (spanDamageProjection after) (base+Int64.ofInt (-704)) pending inputs.handler
    · intro address member
      change after.dmem.get? address=before.dmem.get? address
      rw [memory]
    · change after.regs.rsp-8=before.regs.rsp-8
      rw [registers]
  case handlerOwned =>
    intro address member
    apply inputs.handlerOwned address
    apply (damaged_initial_read_registers (owned := owned)
      (before := spanDamageProjection before) (after := spanDamageProjection after)
      (base := base+Int64.ofInt (-704)) (address := address) (by
        simp only [spanDamageProjection,registers])).mp
    exact member

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.damaged_initial_read_registers
#print axioms Mochi.Machine.Mread.SpanWorldInputs.congr
