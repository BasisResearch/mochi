import MochiMmap.EqCall
import MochiMmap.ByteReturn

namespace Mochi.Machine.Mmap

/-- The standard memcmp result is observed as a signed C int through its low
32 bits. Zero denotes equality of the supplied byte ranges. -/
structure MemcmpReturn (owned : BitVec 64 → Prop) (d : MachineData)
    (same : Prop) (t : MachineState) : Prop where
  zero : t.data.regs.rax.toBitVec.take 32 = 0#32 ↔ same
  memory : ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p
  stack : t.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec+8
  rbx : t.data.regs.rbx = d.regs.rbx
  rbp : t.data.regs.rbp = d.regs.rbp
  r12 : t.data.regs.r12 = d.regs.r12
  r13 : t.data.regs.r13 = d.regs.r13
  r14 : t.data.regs.r14 = d.regs.r14
  r15 : t.data.regs.r15 = d.regs.r15

/-- A supplied libc contract over concrete RAM ranges, independent of the mmap
shim. The environment supplies the linked implementation and its finite
execution. Stack alignment follows the System V x86-64 ABI. -/
def MemcmpContract (owned : BitVec 64 → Prop) (available : DataMem → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int) (left right : Nat → UInt8),
    available d.dmem → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (∀ j, j < d.regs.rdx.toNat →
      Mem.loadInt d.dmem (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some (left j).toNat ∧
      Mem.loadInt d.dmem (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (right j).toNat) →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧
      MemcmpReturn owned d (∀ j, j < d.regs.rdx.toNat → left j = right j) t)

end Mochi.Machine.Mmap
