import MochiMmap.RuntimeEngine

namespace Mochi.Machine.Mmap

/-- The standard memcpy result, exact copied bytes and System V return frame.
The caller selects the protected memory around its fresh destination. -/
structure MemcpyReturn (owned : BitVec 64 → Prop) (d : MachineData)
    (source : Nat → UInt8) (t : MachineState) : Prop where
  result : t.data.regs.rax = d.regs.rdi
  copied : ∀ j, j < d.regs.rdx.toNat → Mem.loadInt t.data.dmem
    (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some (source j).toNat
  memory : ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p
  stack : t.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec+8
  rbx : t.data.regs.rbx = d.regs.rbx
  rbp : t.data.regs.rbp = d.regs.rbp
  r12 : t.data.regs.r12 = d.regs.r12
  r13 : t.data.regs.r13 = d.regs.r13
  r14 : t.data.regs.r14 = d.regs.r14
  r15 : t.data.regs.r15 = d.regs.r15

/-- A supplied standard-libc contract over valid disjoint source/destination
RAM ranges. Availability includes executable runtime code, writable destination,
valid stack and termination of the linked implementation. -/
def MemcpyContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int) (source : Nat → UInt8),
    available d → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (∀ j, j < d.regs.rdx.toNat → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (source j).toNat) →
    (∀ j, j < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some old) →
    (∀ i, i < d.regs.rdx.toNat → ∀ j, j < d.regs.rdx.toNat →
      d.regs.rsi.toBitVec+BitVec.ofNat 64 i ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j) →
    (∀ p, owned p → ∀ j, j < d.regs.rdx.toNat → p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j) →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧ MemcpyReturn owned d source t)

end Mochi.Machine.Mmap
