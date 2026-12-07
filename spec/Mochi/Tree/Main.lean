import Mochi.Tree.Proof

/-!
# The main theorem: the candidate graph is exactly the tree specification

For every well-formed history, the Pijul-style candidate graph is clean and
flattens to `t` iff every serial explanation of the history (any
happens-before-respecting order of the ops on the tombstone map) yields `t`,
and `t` is a tree.

Checked by brute force before stating (`tools/tree_check.py` on forked valid
histories; `tools/tree_wild.py` on histories that ignore `ValidOn`). Proved
from the helpers in `Proof.lean`. Only the order facts of `Hist` are used
(unique ids, `past` transitive, irreflexive and pointing backwards), not
`ValidOn` or the authors' views.
-/

namespace Mochi.Tree

theorem tree_iff_spec {ops : List Op} (h : Hist ops) (t : Tree) :
    TreeDenotes ops t ↔ SpecDenotes ops t := by
  open Proof in
  constructor
  · rintro ⟨hzf, -, flat, hzd, hdup, hnc⟩
    -- every alive candidate's target is `t f`
    have hdet : ∀ f x, Alive ops f x → x = t f := by
      intro f x hx
      cases x with
      | none =>
        cases htf : t f with
        | none => rfl
        | some l => exact absurd ((flat f l).1 htf) (hzf f l hx)
      | some l => exact ((flat f l).2 hx).symm
    have hall : ∀ t', Exec ops t' → t' = t := by
      intro t' he
      funext f
      rcases exec_alive h he f with ⟨hno, hn⟩ | ha
      · rw [hn]
        cases htf : t f with
        | none => rfl
        | some l =>
          obtain ⟨m, hm, hi, -⟩ := alive_iff.1 ((flat f l).1 htf)
          exact absurd hi (hno m hm)
      · exact hdet f _ ha
    have hex : Exec ops (run ops State.empty).live :=
      ⟨ops, List.Perm.refl _, respects_iff.2 (hist_basic h).2.2.1, rfl⟩
    have hmem : ∀ g l, Alive ops g (some l) → g ∈ ops.map Op.inode := by
      intro g l ha
      obtain ⟨m, hm, hi, -⟩ := alive_iff.1 ha
      exact List.mem_map.2 ⟨m, hm, hi⟩
    refine ⟨hall _ hex ▸ hex, hall, ?_, ?_⟩
    · intro f l hf
      refine rooted_of flat (fun f d n hfd => ?_) hnc _ (ops.map Op.inode) f (Nat.le_refl _)
        ⟨l, hf⟩ ?_
      · obtain ⟨l', hl'⟩ := hzd f d n ((flat _ _).1 hfd)
        exact ⟨l', (flat _ _).2 hl'⟩
      · rintro g (rfl | hg)
        · exact hmem g l ((flat _ _).1 hf)
        · obtain ⟨c, n, hc⟩ := reach_last hg
          obtain ⟨l', hl'⟩ := hzd c g n hc
          exact hmem g l' hl'
    · intro f g l hf hg
      exact hdup f g l ((flat _ _).1 hf) ((flat _ _).1 hg)
  · rintro ⟨he, huniq, hroot, hdup⟩
    have hdet : ∀ f x, Alive ops f x → x = t f := by
      intro f x hx
      obtain ⟨t', he', ht'⟩ := alive_exec h hx
      rw [← huniq t' he', ht']
    have flat : ∀ f l, t f = some l ↔ Alive ops f (some l) := by
      intro f l
      constructor
      · intro htf
        rcases exec_alive h he f with ⟨-, hn⟩ | ha
        · rw [hn] at htf; cases htf
        · rw [htf] at ha; exact ha
      · intro ha; exact (hdet f _ ha).symm
    refine ⟨fun f l h₁ h₂ => ?_, fun f l₁ l₂ h₁ h₂ => ?_, flat, ?_, ?_, ?_⟩
    · have := (hdet f _ h₁).trans (hdet f _ h₂).symm
      cases this
    · have := (hdet f _ h₁).trans (hdet f _ h₂).symm
      exact Option.some.inj this
    · intro f d n ha
      have hf := (flat _ _).2 ha
      cases hroot f _ hf with
      | inode hf' hr =>
        rw [hf] at hf'
        cases hf'
        cases hr with
        | inode hd _ => exact ⟨_, (flat _ _).1 hd⟩
    · intro f g l hf hg
      exact hdup f g l ((flat _ _).2 hf) ((flat _ _).2 hg)
    · intro f hc
      obtain ⟨d, n, hal, -⟩ := reach_head hc
      exact rooted_acyclic flat (hroot f _ ((flat _ _).2 hal)) f rfl hc

#print axioms tree_iff_spec

end Mochi.Tree
