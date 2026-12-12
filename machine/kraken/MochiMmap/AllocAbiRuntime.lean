import MochiMmap.AllocRuntime

namespace Mochi.Machine.Mmap

/-- Successful allocation also preserves the caller's later CALL/spill RAM
and keeps its aligned heap block separate from both scratch stack slots. -/
structure AllocAbiReturn (owned : BitVec 64 → Prop) (d : MachineData) (t : MachineState) : Prop
    extends AllocReturn owned d t where
  aligned : t.data.regs.rax.toNat % 8 = 0
  nonnull : t.data.regs.rax ≠ 0
  callSlot : ∃ word : Int, Mem.loadInt t.data.dmem (t.data.regs.rsp.toBitVec-8#64) 8 = some word
  spillSlot : ∃ word : Int, Mem.loadInt t.data.dmem (t.data.regs.rsp.toBitVec+8#64) 8 = some word
  heapCallSeparate : ∀ i, i < 8 → ∀ j, j < d.regs.rdi.toNat →
    t.data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 j
  heapSpillSeparate : ∀ i, i < 8 → ∀ j, j < d.regs.rdi.toNat →
    t.data.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 j

/-- The supplied allocator ABI includes aligned object pointers and liveness
of the caller's subsequent scratch slots, alongside the earlier raw contract. -/
def AllocAbiContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int),
    available d → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧ AllocAbiReturn owned d t)

end Mochi.Machine.Mmap
