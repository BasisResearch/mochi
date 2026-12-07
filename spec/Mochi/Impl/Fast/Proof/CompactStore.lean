import Mochi.Impl.Fast.Proof.StoreInv
import Mochi.Impl.Fast.Proof.Compact

/-!
# Fast compaction on the store (C11)

* `anc_trans`: on a store with the bookkeeping invariant (`FState.Inv`, which
  every reachable fast state has), ancestor sets are transitive (`AncTrans`).
  By induction on the size of the ancestor set: an ancestor `d` of `c` that is
  a dependency has `anc d ⊆ anc c` and `d ∉ anc d`, so a strictly smaller set.
* `horizon_behind_inv`: `horizon_behind` without the `AncTrans` hypothesis on
  such a store.
-/

namespace Mochi.Impl.Fast

open Mochi.Lines

theorem nset_nodup (s : NSet) : s.toList.Nodup :=
  (Std.TreeSet.distinct_toList (t := s)).imp fun h e => h (by rw [e]; exact Nat.compare_eq_eq.2 rfl)

theorem nset_len_lt {s t : NSet} {d : Nat} (hd : d ∈ t) (hdn : d ∉ s) (hst : ∀ x ∈ s, x ∈ t) :
    s.toList.length < t.toList.length := by
  have hn : (d :: s.toList).Nodup :=
    List.nodup_cons.2 ⟨fun h => hdn (Std.TreeSet.mem_toList.1 h), nset_nodup s⟩
  have hsub : d :: s.toList ⊆ t.toList := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Std.TreeSet.mem_toList.2 hd
    · exact Std.TreeSet.mem_toList.2 (hst x (Std.TreeSet.mem_toList.1 hx))
  exact hn.length_le_of_subset hsub

theorem FState.Inv.anc_trans {st : FState} (I : st.Inv) : AncTrans st.env := by
  have key : ∀ n c, (st.env.anc.getD c {}).toList.length ≤ n → ∀ a ∈ st.env.anc.getD c {},
      ∀ b ∈ st.env.anc.getD a {}, b ∈ st.env.anc.getD c {} := by
    intro n
    induction n with
    | zero =>
      intro c hn a ha
      have : (st.env.anc.getD c {}).toList = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
      exact absurd (Std.TreeSet.mem_toList.2 ha) (by rw [this]; exact List.not_mem_nil)
    | succ n ih =>
      intro c hn a ha b hb
      have hc : st.changes.contains c = true := by
        cases h : st.changes.contains c
        · exact absurd ha (I.ancNone c a h)
        · rfl
      obtain ⟨o, ho⟩ : ∃ o, st.changes[c]? = some o := by
        cases h : st.changes[c]? with
        | none => rw [Std.HashMap.contains_eq_isSome_getElem?, h] at hc; cases hc
        | some o => exact ⟨o, rfl⟩
      obtain ⟨d, hd, had⟩ := (I.ancEq c o ho a).1 ha
      have hsub : ∀ x ∈ st.env.anc.getD d {}, x ∈ st.env.anc.getD c {} :=
        fun x hx => (I.ancEq c o ho x).2 ⟨d, hd, .inr hx⟩
      rcases had with rfl | had
      · exact hsub b hb
      · have hdc : a ∈ st.env.anc.getD c {} := ha
        have hdmem : d ∈ st.env.anc.getD c {} := (I.ancEq c o ho d).2 ⟨d, hd, .inl rfl⟩
        have hlt := nset_len_lt hdmem (I.ancIrr d) hsub
        exact hsub b (ih d (by omega) a had b hb)
  intro c a ha b hb
  rw [Std.TreeSet.contains_iff_mem] at ha hb ⊢
  exact key _ c (Nat.le_refl _) a ha b hb

/-- `horizon_behind` on a store with the bookkeeping invariant. -/
theorem horizon_behind_inv {st : FState} (I : st.Inv) (ex : COp → Op) (ops more : List Op) (h : ChangeId)
    (hh : Hist (ops ++ more)) (hm : Models st.env ex (ops ++ more))
    (hmore : ∀ o ∈ more, ∃ c, st.env.ops[o.id]? = some c ∧ (st.env.anc.getD c.chg {}).contains h = true) :
    ∀ x ∈ compactable st.env h (canonF st.env ops), Dead ops x ∧ Behind ops more x :=
  LP.horizon_behind st.env ex ops more h hh hm I.anc_trans hmore

end Mochi.Impl.Fast
