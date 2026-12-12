import MochiMmap.AllocAbiProof
import MochiMmap.CallSpill
import MochiMmap.HeaderMeta

namespace Mochi.Machine.Mmap

/-- The successful allocator's fresh block is separate from the selected old
bytes and both complete later scratch stack slots. -/
theorem AllocAbiReturn.fresh_scratch {owned : BitVec 64 → Prop} {d : MachineData} {t : MachineState}
    (h : AllocAbiReturn owned d t) :
    ∀ p, (owned p ∨
      (∃ i, i < 8 ∧ p = t.data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) ∨
      (∃ i, i < 8 ∧ p = t.data.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)) →
      ∀ j, j < d.regs.rdi.toNat → p ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 j := by
  intro p hp j hj
  rcases hp with hp | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact h.fresh p hp j hj
  · exact h.heapCallSeparate i hi j hj
  · exact h.heapSpillSeparate i hi j hj

/-- Every prefix byte is separate from a following in-range tail byte. -/
theorem prefix_tail_disjoint (base : BitVec 64) (keptBytes tailBytes : Nat)
    (hfit : keptBytes+tailBytes ≤ 2^64) :
    ∀ i, i < keptBytes → ∀ j, j < tailBytes →
      base+BitVec.ofNat 64 i ≠ base+BitVec.ofNat 64 keptBytes+BitVec.ofNat 64 j := by
  intro i hi j hj
  have haddr : base+BitVec.ofNat 64 keptBytes+BitVec.ofNat 64 j =
      base+BitVec.ofNat 64 (keptBytes+j) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [haddr]
  exact offset_address_ne base i (keptBytes+j) (by omega) (by omega) (by omega)

/-- The old frame, initialized/copied object prefix and pointer spill survive
the real memcpy CALL's eight-byte return-word write. -/
theorem runtime_owner_call_separate (owned : BitVec 64 → Prop) (sp pointer : BitVec 64)
    (keptBytes bytes : Nat) (hprefix : keptBytes ≤ bytes)
    (hold : ∀ p, owned p → ∀ i, i < 8 → p ≠ sp-8#64+BitVec.ofNat 64 i)
    (hheap : ∀ i, i < 8 → ∀ j, j < bytes →
      sp-8#64+BitVec.ofNat 64 i ≠ pointer+BitVec.ofNat 64 j) :
    ∀ p, (owned p ∨ (∃ j, j < keptBytes ∧ p = pointer+BitVec.ofNat 64 j) ∨
      (∃ j, j < 8 ∧ p = sp+8#64+BitVec.ofNat 64 j)) →
      ∀ i, i < 8 → p ≠ sp-8#64+BitVec.ofNat 64 i := by
  intro p hp i hi
  rcases hp with hp | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact hold p hp i hi
  · exact (hheap i hi j (by omega)).symm
  · exact (call_spill_disjoint sp i j hi hj).symm

end Mochi.Machine.Mmap
