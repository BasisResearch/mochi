import MochiMmap.Stack

namespace Mochi.Machine.Mmap

/-- The helper's complete later CALL and output-pointer spill slots are disjoint. -/
theorem call_spill_disjoint (sp : BitVec 64) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    sp-8#64+BitVec.ofNat 64 i ≠ sp+8#64+BitVec.ofNat 64 j := by
  have h := stack_words_disjoint (sp+56#64) 64 48 i j (by decide) (by decide)
    hi hj (by decide)
  have ha : (sp+56#64)-64#64 = sp-8#64 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have hb : (sp+56#64)-48#64 = sp+8#64 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  simpa only [ha,hb] using h

end Mochi.Machine.Mmap
