import MochiMread.StringPending
import MochiMread.StringFullBuffer
import MochiMread.StringCapacityWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- Stable caller resources and explicit Linux admission for the whole string helper. -/
structure StringResources (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) : Prop where
  code : BytesAt caller.dmem base.toBitVec putStringBytes
  codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  stackOwned : ∀ index, index < 8 → owned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  bufferDisjoint : ∀ address, owned address → ∀ index, index < 65536 →
    address ≠ (base+2121648).toBitVec+BitVec.ofNat 64 index
  countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
    address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index
  returnWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset < 148 → base+Int64.ofNat offset ≠ stop
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [99,144] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The native nonempty source position and exact pending buffer at the capacity guard. -/
structure StringLoopInput (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (text : List UInt8) (payload : ByteArray) (current : MachineData) : Prop where
  pending : StringPending owned caller base payload current
  source : BytesAt current.dmem current.regs.r8.toBitVec (text++[0])
  sourceOwned : ∀ index, index < (text++[0]).length →
    owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index)
  count : current.regs.rdx.toNat=payload.size
  descriptor : current.regs.rdi=1
  buffer : current.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec
  character : current.regs.r9.toBitVec.take 8=(text.headD 0).toBitVec

/-- A returning call realizes the complete logical output. A failed call emits an exact prefix. -/
def StringResult (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (stderr : ByteArray) (expected : List UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧ final.world.output.stderr=stderr ∧
    (∃ value, ByteReturn owned caller value final.cpu) ∧ final.cpu.data.zmms=caller.zmms ∧
    ∃ pending : ByteArray, pending.size ≤ 65536 ∧
      Mem.loadInt final.cpu.data.dmem (base+2121616).toBitVec 8=some (pending.size : Int) ∧
      BytesAt final.cpu.data.dmem (base+2121648).toBitVec pending.toList ∧
      final.world.output.stdout.toList++pending.toList=expected) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=stderr ∧
    List.IsPrefix final.world.output.stdout.toList expected)

/-- The selected code bytes retain their quotation throughout every buffered insertion. -/
theorem StringResources.currentCode {owned : BitVec 64 → Prop} {caller current : MachineData}
    {base stop : Int64} (resources : StringResources owned caller base stop)
    (frame : StringFrame owned caller current) : BytesAt current.dmem base.toBitVec putStringBytes :=
  bytesAt_frame frame.memory resources.codeOwned resources.code

/-- Selected return-stack bytes retain the original return address throughout the loop. -/
theorem StringResources.currentReturn {owned : BitVec 64 → Prop} {caller current : MachineData}
    {base stop : Int64} (resources : StringResources owned caller base stop)
    (frame : StringFrame owned caller current) :
    Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt := by
  rw [frame.registers.stack]
  have unchanged : Mem.loadInt current.dmem caller.regs.rsp.toBitVec 8=
      Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 := by
    apply Mem.loadInt_congr
    intro index bounded
    exact frame.memory _ (resources.stackOwned index bounded)
  rw [unchanged]
  exact resources.returnWord

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringResources.currentCode
#print axioms Mochi.Machine.Mread.StringResources.currentReturn
