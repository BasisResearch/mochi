import Mochi.Lines.Lemmas

/-!
# The main theorem: graggles are exactly the specification

For every well-formed history, the Pijul graggle is clean and flattens to
`d` iff there is no deletion conflict and every serial explanation of the
history (any happens-before-respecting order, any placement of each insert
between its context lines) yields `d`.

Checked by brute force before stating (`tools/nd_check.py`, `nd_stress.py`:
>6,000 forked histories, 0 mismatches). Proved here from the lemmas in
`Lemmas.lean`.
-/

namespace Mochi.Lines

theorem graggle_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    GraggleDenotes ops d ↔ SpecDenotes ops d := by
  constructor
  · intro hg
    obtain ⟨hgz, hmem, hnd, hpw, _⟩ := hg
    have hz : zombie ops = false := by rw [← zombie_iff h]; exact hgz
    refine ⟨hz, exec_exists h ⟨hgz, hmem, hnd, hpw, ‹_›⟩, ?_⟩
    intro d' he'
    obtain ⟨hnd', hmem', hpw', _⟩ := exec_sound h he'
    symm
    apply eq_of_pairwise hnd hnd' _ hpw hpw'
    intro x
    rw [hmem, hmem', alive_iff_live h hz]
  · rintro ⟨hz, he, huniq⟩
    obtain ⟨hnd, hmem, hpw, hirr⟩ := exec_sound h he
    refine ⟨by rw [zombie_iff h]; exact hz, ?_, hnd, ?_, ?_⟩
    · intro x; rw [hmem, alive_iff_live h hz]
    · apply pairwise_of_adjacent (R := fun a b => Reach ops (.atom a) (.atom b))
        (fun _ _ _ h₁ h₂ => Reach.trans h₁ h₂)
      intro p s a b hd
      apply Classical.byContradiction
      intro hab
      have hba : ¬ Reach ops (.atom b) (.atom a) := by
        rw [hd] at hpw
        have := List.pairwise_append.1 hpw
        exact (List.pairwise_cons.1 this.2.1).1 b (List.mem_cons_self ..)
      have hsw := exec_swap h hz (hd ▸ he) hab hba
      have := huniq _ hsw
      rw [hd] at this hnd
      have hne : a ≠ b := by
        intro e; subst e
        have := (List.nodup_append.1 hnd).2.1
        exact (List.nodup_cons.1 this).1 (List.mem_cons_self ..)
      simp at this
      exact hne this.1.symm
    · intro x hx
      exact hirr x ((hmem x).2 ((alive_iff_live h hz x).1 hx))

end Mochi.Lines
