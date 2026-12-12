import MochiMmap.RuntimeEngine

namespace Mochi.Machine.Mmap

/-- Successful raw allocation provides the requested writable block and the
System V return frame, preserving caller-selected pre-existing bytes. -/
structure AllocReturn (owned : BitVec 64 → Prop) (d : MachineData) (t : MachineState) : Prop where
  storage : ∀ offset width : Nat, offset+width ≤ d.regs.rdi.toNat → ∃ word : Int,
    Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+BitVec.ofNat 64 offset) width = some word
  fresh : ∀ p, owned p → ∀ j, j < d.regs.rdi.toNat → p ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 j
  memory : ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p
  stack : t.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec+8
  rbx : t.data.regs.rbx = d.regs.rbx
  rbp : t.data.regs.rbp = d.regs.rbp
  r12 : t.data.regs.r12 = d.regs.r12
  r13 : t.data.regs.r13 = d.regs.r13
  r14 : t.data.regs.r14 = d.regs.r14
  r15 : t.data.regs.r15 = d.regs.r15

/-- A supplied Lean raw allocator contract. Availability includes successful
allocation, writable ordinary heap RAM, executable runtime code and valid stack.
The complete encoded return word and System V alignment are explicit inputs. -/
def AllocContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int),
    available d → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧ AllocReturn owned d t)

end Mochi.Machine.Mmap
