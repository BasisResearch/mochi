import MochiMmap.EqMemcmp
import MochiMmap.EqHeaderSpec

namespace Mochi.Machine.Mmap

theorem forall_range_split (P : Nat → Prop) (len k : Nat) (hk : k ≤ len) :
    (∀ j, j < len → P j) ↔ (∀ j, j < k → P j) ∧ (∀ j, j < len-k → P (k+j)) := by
  constructor
  · intro h
    constructor
    · intro j hj
      exact h j (by omega)
    · intro j hj
      exact h (k+j) (by omega)
  · rintro ⟨hprefix,hsuffix⟩ j hj
    by_cases h : j < k
    · exact hprefix j h
    · have hr := hsuffix (j-k) (by omega)
      simpa only [Nat.add_sub_cancel' (show k ≤ j by omega)] using hr

theorem forall_range_suffix (P : Nat → Prop) (len k : Nat) (hk : k ≤ len)
    (hp : ∀ j, j < k → P j) :
    (∀ j, j < len → P j) ↔ ∀ j, j < len-k → P (k+j) := by
  rw [forall_range_split P len k hk]
  exact and_iff_right hp

theorem load_byte_frame {before after : DataMem} (p : BitVec 64)
    (h : after.get? p = before.get? p) : Mem.loadInt after p 1 = Mem.loadInt before p 1 := by
  simp only [Mem.loadInt_one, h]

end Mochi.Machine.Mmap
