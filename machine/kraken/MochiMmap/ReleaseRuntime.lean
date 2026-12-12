import MochiMmap.ByteReturn
import MochiMmap.RuntimeEngine

namespace Mochi.Machine.Mmap

/-- A supplied successful Linux munmap call revokes the represented payload
RAM and returns through the System V caller frame. Availability supplies a
valid live mapping, executable runtime code, termination and ordinary stack.
The protected frame is explicitly separate from the removed byte range. -/
def MunmapContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int),
    available d → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (∀ p, owned p → ∀ j, j < d.regs.rsi.toNat →
      p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j) →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧
      ByteReturn owned d t.data.regs.rax.toUInt8 t ∧
      ∀ j, j < d.regs.rsi.toNat →
        t.data.dmem.get? (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) = none)

/-- A supplied standard free call releases its exact pointer argument under
the declared allocator effect and preserves the selected System V frame.
Availability supplies valid allocation ownership, executable runtime code,
termination and ordinary return-stack RAM. The effect can describe the
trusted allocator's internal release state. -/
def FreeContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int),
    available d → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧
      ByteReturn owned d t.data.regs.rax.toUInt8 t ∧ freed d.regs.rdi t)

end Mochi.Machine.Mmap
