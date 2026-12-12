import MochiMmap.Size
import MochiMmap.U64Loop

namespace Mochi.Machine.Mmap

/-- The supplied Lean-runtime Nat interpretation. The heap interpretation is
functional, scalar tags are exact, and large Nats are live MPZ objects. -/
structure NatABI where
  value : DataMem → UInt64 → Nat → Prop
  unique : ∀ mem ptr n k, value mem ptr n → value mem ptr k → n = k
  scalar : ∀ mem ptr n, n < 2^63 → (value mem ptr n ↔ ptr.toNat = 2*n+1)
  large : ∀ mem ptr n, 2^63 ≤ n → value mem ptr n →
    ptr.toNat % 2 = 0 ∧ Mem.loadInt mem (ptr.toBitVec + 7#64) 1 = some 250

/-- The scalar part of this ABI is the existing Nat argument representation. -/
theorem NatABI.scalar_eq (abi : NatABI) (mem : DataMem) (ptr : UInt64) (n : Nat)
    (hn : n < 2^63) : abi.value mem ptr n = NatArgument n ptr := by
  apply propext
  simpa only [NatArgument, hn, ↓reduceIte] using abi.scalar mem ptr n hn

/-- Caller-selected owned memory and the System V registers survive a return.
Runtime allocation may add memory and use its private heap and call stack. -/
structure NatReturn (abi : NatABI) (owned : BitVec 64 → Prop)
    (d : MachineData) (n : Nat) (t : MachineState) : Prop where
  value : abi.value t.data.dmem t.data.regs.rax n
  memory : ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p
  stack : t.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec + 8
  rbx : t.data.regs.rbx = d.regs.rbx
  rbp : t.data.regs.rbp = d.regs.rbp
  r12 : t.data.regs.r12 = d.regs.r12
  r13 : t.data.regs.r13 = d.regs.r13
  r14 : t.data.regs.r14 = d.regs.r14
  r15 : t.data.regs.r15 = d.regs.r15

theorem NatReturn.ofScalar (abi : NatABI) (owned : BitVec 64 → Prop)
    {d : MachineData} {n : Nat} {t : MachineState} (hn : n < 2^63)
    (h : U8Result d (n.toUInt64+n.toUInt64+1) t) : NatReturn abi owned d n t := by
  rcases h with ⟨ha, hm, _, hs, hb, hp, h12, h13, h14, h15⟩
  refine ⟨?_, ?_, hs, hb, hp, h12, h13, h14, h15⟩
  · apply (abi.scalar t.data.dmem t.data.regs.rax n hn).mpr
    rw [ha]
    simpa only [NatArgument, hn, ↓reduceIte] using boxed_size n hn
  · intro p _
    rw [hm]

theorem NatReturn.frame {abi : NatABI} {owned : BitVec 64 → Prop}
    {d e : MachineData} {n : Nat} {t : MachineState}
    (hf : WordFrame d e) (h : NatReturn abi owned e n t) : NatReturn abi owned d n t := by
  refine ⟨h.value, ?_, ?_, h.rbx.trans hf.rbx, h.rbp.trans hf.rbp,
    h.r12.trans hf.r12, h.r13.trans hf.r13, h.r14.trans hf.r14, h.r15.trans hf.r15⟩
  · intro p hp
    simpa only [hf.memory] using h.memory p hp
  · simpa only [hf.stack] using h.stack

/-- A contract for the standard Lean runtime routine, supplied under the runtime
ABI and allocation-resource assumptions. `Effects.All` requires completion of
its finite summary and accounts for every allowed outcome and flag choice. -/
def Uint64NatContract (abi : NatABI) (owned : BitVec 64 → Prop)
    (available : DataMem → Prop) (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (stop : Int64), available d.dmem → d.regs.rsp.toNat % 16 = 8 →
    2^63 ≤ d.regs.rdi.toNat →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt →
    (runtime ⟨d, entry⟩).All
      (fun t => t.pc = stop ∧ NatReturn abi owned d d.regs.rdi.toNat t)

end Mochi.Machine.Mmap
