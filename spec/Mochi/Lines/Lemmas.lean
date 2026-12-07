import Mochi.Lines.Graggle
import Mochi.Lines.Proof.Sound
import Mochi.Lines.Proof.Zombie
import Mochi.Lines.Proof.Swap
import Mochi.Lines.Proof.Exists

/-!
# Lemmas for the main theorem

Each was brute-force checked on >6,000 forked histories (`tools/lemmas_check.py`).
`Exec ops` is *not* the set of all linear extensions in general (two crossing
deletes can leave live lines unordered with no serial explanation at all), so
the proof goes through soundness, existence for clean graggles, and swaps.
-/

namespace Mochi.Lines

/-- A line is live: inserted, and no op deletes it. -/
def Live (ops : List Op) (x : OpId) : Prop :=
  x ∈ inserted ops ∧ ∀ o ∈ ops, o.raw ≠ .del x

/-- `d` lists the live lines once each, never puts a line after one it
reaches, and no live line reaches itself. -/
def LinExt (ops : List Op) (d : Doc) : Prop :=
  d.Nodup ∧ (∀ x, x ∈ d ↔ Live ops x) ∧
  d.Pairwise (fun a b => ¬ Reach ops (.atom b) (.atom a)) ∧
  (∀ x ∈ d, ¬ Reach ops (.atom x) (.atom x))

/-! ## Deletion conflicts -/

theorem zombie_iff {ops : List Op} (h : Hist ops) : graggleZombie ops = zombie ops := by
  open Proof in
  apply Bool.eq_iff_iff.2
  rw [graggleZombie_true, zombie_true]
  constructor
  · rintro ⟨x, -, ⟨e₁, he₁, hd₁⟩, e₂, he₂, hd₂⟩
    obtain ⟨hdst₁, -, -⟩ := mem_incoming he₁
    obtain ⟨q, hq, hqr, -⟩ := (dead_iff hdst₁).1 hd₁
    obtain ⟨hdst₂, hc, hk⟩ := mem_incoming he₂
    rcases hk with ⟨hid, -⟩ | ⟨u, hr⟩
    · have hd : e₂.dead ops = true :=
        (dead_iff hdst₂).2 ⟨q, hq, hqr, hid ▸ (del_saw_ins h q hq x hqr).1⟩
      rw [hd] at hd₂; cases hd₂
    · refine ⟨x, ⟨q, hq, hqr⟩, e₂.creator, hc, u, hr, fun hn => ?_⟩
      rw [(dead_iff hdst₂).2 hn] at hd₂; cases hd₂
  · rintro ⟨x, ⟨o, ho, hr⟩, p, hp, u, hpr, hn⟩
    obtain ⟨hpast, hins⟩ := del_saw_ins h o ho x hr
    obtain ⟨i, hi, hid, u', v', hir⟩ := mem_inserted.1 hins
    refine ⟨x, hins, ⟨_, mem_incoming_of (own_edge_mem hi hir) (by rw [hid]), ?_⟩,
      ⟨_, mem_incoming_of (down_edge_mem hp hpr) rfl, ?_⟩⟩
    · exact (dead_iff (by rw [hid])).2 ⟨o, ho, hr, hid ▸ hpast⟩
    · cases hd : Edge.dead ops ⟨.atom p.id, .atom x, p⟩
      · rfl
      · exact absurd ((dead_iff rfl).1 hd) hn

theorem alive_iff_live {ops : List Op} (h : Hist ops) (hz : zombie ops = false) (x : OpId) :
    alive ops x = true ↔ Live ops x := by
  open Proof in
  unfold alive Live
  rw [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true]
  constructor
  · rintro ⟨hins, hall⟩
    refine ⟨hins, fun q hq hqr => ?_⟩
    obtain ⟨i, hi, hid, u, v, hir⟩ := mem_inserted.1 hins
    have he := mem_incoming_of (own_edge_mem hi hir) (by rw [hid] : Anchor.atom i.id = .atom x)
    have hd := (dead_iff (e := ⟨u, .atom i.id, i⟩) (by rw [hid])).2 ⟨q, hq, hqr, hid ▸ (del_saw_ins h q hq x hqr).1⟩
    have := hall _ he
    rw [hd] at this; cases this
  · rintro ⟨hins, hno⟩
    refine ⟨hins, fun e he => ?_⟩
    cases hd : e.dead ops
    · rfl
    · obtain ⟨q, hq, hqr, -⟩ := (dead_iff (mem_incoming he).1).1 hd
      exact absurd hqr (hno q hq)

/-! ## L2: soundness of serial explanations (tombstone invariant) -/

theorem exec_sound {ops : List Op} (h : Hist ops) {d : Doc} (he : Exec ops d) :
    LinExt ops d :=
  Sound.exec_sound_parts he

/-! ## L5: adjacent incomparable lines can be swapped -/

set_option linter.unusedVariables false in
theorem exec_swap {ops : List Op} (h : Hist ops) (hz : zombie ops = false)
    {p s : Doc} {a b : OpId} (he : Exec ops (p ++ a :: b :: s))
    (hab : ¬ Reach ops (.atom a) (.atom b)) (hba : ¬ Reach ops (.atom b) (.atom a)) :
    Exec ops (p ++ b :: a :: s) :=
  -- Same schedule, reordered final state (`Proof/Swap.lean`); `h`, `hz`, `hba` are not needed.
  SwapProof.exec_swap_core he hab

/-! ## Order lemmas (no history needed) -/

/-- Two duplicate-free listings of the same elements, one ordered by `R` and
the other never against `R`, are equal. -/
theorem eq_of_pairwise {α} {R : α → α → Prop} {l₁ l₂ : List α}
    (n₁ : l₁.Nodup) (n₂ : l₂.Nodup) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂)
    (h₁ : l₁.Pairwise R) (h₂ : l₂.Pairwise (fun a b => ¬ R b a)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hm y).2 (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons x xs ih =>
    cases l₂ with
    | nil => exact absurd ((hm x).1 (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons y ys =>
      have hxy : x = y := by
        apply Classical.byContradiction
        intro hne
        have hy : y ∈ xs := by
          rcases List.mem_cons.1 ((hm y).2 (List.mem_cons_self ..)) with h | h
          · exact absurd h.symm hne
          · exact h
        have hx : x ∈ ys := by
          rcases List.mem_cons.1 ((hm x).1 (List.mem_cons_self ..)) with h | h
          · exact absurd h hne
          · exact h
        exact (List.pairwise_cons.1 h₂).1 x hx ((List.pairwise_cons.1 h₁).1 y hy)
      subst hxy
      congr 1
      apply ih (List.nodup_cons.1 n₁).2 (List.nodup_cons.1 n₂).2 _
        (List.pairwise_cons.1 h₁).2 (List.pairwise_cons.1 h₂).2
      intro z
      constructor
      · intro hz
        have hzx : z ≠ x := fun e => (List.nodup_cons.1 n₁).1 (e ▸ hz)
        rcases List.mem_cons.1 ((hm z).1 (List.mem_cons_of_mem _ hz)) with h | h
        · exact absurd h hzx
        · exact h
      · intro hz
        have hzx : z ≠ x := fun e => (List.nodup_cons.1 n₂).1 (e ▸ hz)
        rcases List.mem_cons.1 ((hm z).2 (List.mem_cons_of_mem _ hz)) with h | h
        · exact absurd h hzx
        · exact h

/-- If every adjacent pair is related by a transitive `R`, all ordered pairs are. -/
theorem pairwise_of_adjacent {α} {R : α → α → Prop} (ht : ∀ a b c, R a b → R b c → R a c)
    {l : List α} (h : ∀ p s (a b : α), l = p ++ a :: b :: s → R a b) : l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have hr : rest.Pairwise R := ih (fun p s x y e => h (a :: p) s x y (by rw [e]; rfl))
    refine List.pairwise_cons.2 ⟨?_, hr⟩
    cases rest with
    | nil => intro b hb; exact absurd hb List.not_mem_nil
    | cons c rest' =>
      have hac : R a c := h [] rest' a c rfl
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hac
      · exact ht _ _ _ hac ((List.pairwise_cons.1 hr).1 b hb')


/-! ## L4: a clean graggle is serially explainable

(After the order lemmas, which it uses.) Running the history in its own order
always succeeds (`Proof/Exists.lean`); soundness and uniqueness of the linear
extension then force the result to be `g`. -/

theorem exec_exists {ops : List Op} (h : Hist ops) {g : Doc} (hg : GraggleDenotes ops g) :
    Exec ops g := by
  open Proof in
  obtain ⟨s, hrun, -⟩ := hist_run h
  have he : Exec ops s.live :=
    ⟨ops, List.Perm.refl _, respects_of_pairwise (hist_basic h).2.2.1, s, hrun, rfl⟩
  obtain ⟨hgz, hmem, hnd, hpw, -⟩ := hg
  have hz : zombie ops = false := by rw [← zombie_iff h]; exact hgz
  obtain ⟨hnd', hmem', hpw', -⟩ := exec_sound h he
  have hgs : g = s.live :=
    eq_of_pairwise hnd hnd' (fun x => by rw [hmem, hmem', alive_iff_live h hz]) hpw hpw'
  rw [hgs]; exact he

end Mochi.Lines
