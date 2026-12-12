import MochiMmap.AllocRuntime

namespace Mochi.Machine.Mmap

/-- A raw block of at least 24 bytes supplies all three complete header slots. -/
theorem AllocReturn.header_slots {owned : BitVec 64 → Prop} {d : MachineData} {t : MachineState}
    (h : AllocReturn owned d t) (hsize : 24 ≤ d.regs.rdi.toNat) :
    (∃ count : Int, Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some count) ∧
    (∃ tag : Int, Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 2 = some tag) ∧
    (∃ words : Int, Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+8#64) 16 = some words) := by
  refine ⟨?_,h.storage 6 2 (by omega),h.storage 8 16 (by omega)⟩
  simpa only [BitVec.add_zero] using h.storage 0 4 (by omega)

/-- The complete allocated header is separate from every protected old byte. -/
theorem AllocReturn.fresh_header {owned : BitVec 64 → Prop} {d : MachineData} {t : MachineState}
    (h : AllocReturn owned d t) (hsize : 24 ≤ d.regs.rdi.toNat) :
    ∀ p, owned p → ∀ j, j < 24 → p ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 j := by
  intro p hp j hj
  exact h.fresh p hp j (by omega)

end Mochi.Machine.Mmap
