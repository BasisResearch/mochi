import Mochi.Impl.Agent.Reach
import Mochi.Impl.LinesFlatten
import Mochi.Impl.TreeSnap
import Mochi.Impl.Repo

/-!
# C13: deciding `Clean` exactly, on every snapshot

The landing engine's `Backend.clean` must decide the spec's `Kind.Clean` of
the content of *every* change set, not only of well-formed histories, because
`Backend.rep_add` adds arbitrary changes. `flatten` is sound everywhere but
complete only on well-formed histories (`flatten_complete` needs `Hist`). So:

* `cleanBrute ops` decides `Clean (Store.render ops)` for every op list, from
  the definition: no zombie, no live line reaches itself, and any two live
  lines are ordered by reachability (`cleanBrute_iff`). It is slow (cubic and
  worse) and is a fallback only.
* `cleanL s` runs `flatten`'s serial placement first. When that run ranks
  the graph (always, on a well-formed history: `placeRun_hist`), `flatten`
  is complete (`flatten_complete_ranked`) and its answer is used; otherwise
  `cleanBrute` decides. `cleanL_iff`: exact on every snapshot with `Inv`.
* `cleanT s`: the tree's `flatten` is complete without assumptions
  (`TreeK.flatten_complete`), so `cleanT_iff` is exact outright.
-/

namespace Mochi.Impl.Agent

open Mochi.Lines Mochi.Impl.LinesS

/-! ## Reachability in a graggle -/

def pairs (ops : List Op) : List (Anchor × Anchor) := (edges ops).map fun e => (e.src, e.dst)

theorem reach_iff_path (ops : List Op) (a b : Anchor) : Reach ops a b ↔ Path' (pairs ops) a b := by
  constructor
  · intro h
    induction h with
    | edge he => exact .edge (List.mem_map_of_mem he)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro h
    induction h with
    | edge he =>
      obtain ⟨e, he', hx⟩ := List.mem_map.1 he
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .edge he'
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

def reachL (ops : List Op) (a b : Anchor) : Bool := reachB (pairs ops) a b

theorem reachL_iff (ops : List Op) (a b : Anchor) : reachL ops a b = true ↔ Reach ops a b :=
  (reachB_iff _ a b).trans (reach_iff_path ops a b).symm

/-! ## Sorting by a strict total order -/

/-- A finite set with a strict total order can be listed in that order. -/
theorem exists_sorted {β : Type} (R : β → β → Prop) (trans : ∀ a b c, R a b → R b c → R a c) :
    ∀ (L : List β), L.Nodup → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b ∨ R b a) →
      ∃ d : List β, d.Perm L ∧ d.Pairwise R
  | [], _, _ => ⟨[], List.Perm.refl _, List.Pairwise.nil⟩
  | x :: L, hnd, htot => by
    classical
    obtain ⟨d, hp, hs⟩ := exists_sorted R trans L (List.nodup_cons.1 hnd).2
      (fun a ha b hb => htot a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have hxL : x ∉ L := (List.nodup_cons.1 hnd).1
    have hxd : x ∉ d := fun h => hxL (hp.subset h)
    refine ⟨d.filter (fun y => decide (R y x)) ++ x :: d.filter (fun y => !decide (R y x)), ?_, ?_⟩
    · have h1 : (d.filter (fun y => decide (R y x)) ++ x :: d.filter (fun y => !decide (R y x))).Perm
          (x :: (d.filter (fun y => decide (R y x)) ++ d.filter (fun y => !decide (R y x)))) :=
        List.perm_middle
      exact h1.trans (List.Perm.cons _ ((List.filter_append_perm _ d).trans hp))
    · rw [List.pairwise_append]
      refine ⟨hs.filter _, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, hs.filter _⟩
        have hzd := (List.mem_filter.1 hz).1
        have hnr : ¬ R z x := by simpa using (List.mem_filter.1 hz).2
        have hne : x ≠ z := fun h => hxd (h ▸ hzd)
        rcases htot x (List.mem_cons_self ..) z (List.mem_cons_of_mem _ (hp.subset hzd)) hne with h | h
        · exact h
        · exact absurd h hnr
      · intro y hy z hz
        have hyx : R y x := by simpa using (List.mem_filter.1 hy).2
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hyx
        · have hzd := (List.mem_filter.1 hz).1
          have hnr : ¬ R z x := by simpa using (List.mem_filter.1 hz).2
          have hne : x ≠ z := fun h => hxd (h ▸ hzd)
          rcases htot x (List.mem_cons_self ..) z (List.mem_cons_of_mem _ (hp.subset hzd)) hne with h | h
          · exact trans _ _ _ hyx h
          · exact absurd h hnr

theorem pairwise_total {β : Type} {R : β → β → Prop} :
    ∀ {d : List β}, d.Pairwise R → ∀ a ∈ d, ∀ b ∈ d, a ≠ b → R a b ∨ R b a
  | [], _, _, h, _, _, _ => absurd h List.not_mem_nil
  | x :: d, hp, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact .inl (hp.1 b h2)
    · subst h2; exact .inr (hp.1 a h1)
    · exact pairwise_total hp.2 a h1 b h2 hne

/-! ## The brute-force decision -/

def liveOf (ops : List Op) : List OpId := ((inserted ops).filter (alive ops)).eraseDups

/-- `Clean` from its definition, for any op list. -/
def cleanBrute (ops : List Op) : Bool :=
  let live := liveOf ops
  !graggleZombie ops && live.all (fun a => !reachL ops (.atom a) (.atom a)) &&
    live.all fun a => live.all fun b => a == b || reachL ops (.atom a) (.atom b) || reachL ops (.atom b) (.atom a)

theorem mem_liveOf {ops : List Op} {x : OpId} : x ∈ liveOf ops ↔ alive ops x = true := by
  unfold liveOf
  rw [List.mem_eraseDups, List.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold alive at h
    exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).1

theorem cleanBrute_iff (ops : List Op) : cleanBrute ops = true ↔ ∃ d, GraggleDenotes ops d := by
  unfold cleanBrute
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨⟨hz, hirr⟩, htot⟩
    have hirr' : ∀ a ∈ liveOf ops, ¬ Reach ops (.atom a) (.atom a) := fun a ha h =>
      absurd ((reachL_iff _ _ _).2 h) (by simp [hirr a ha])
    obtain ⟨d, hp, hs⟩ := exists_sorted (fun a b => Reach ops (.atom a) (.atom b))
      (fun _ _ _ h₁ h₂ => .trans h₁ h₂) (liveOf ops) (TreeK.FlattenProof.nodup_eraseDups' _)
      (fun a ha b hb hne => by
        rcases htot a ha b hb with (h | h) | h
        · exact absurd h hne
        · exact .inl ((reachL_iff _ _ _).1 h)
        · exact .inr ((reachL_iff _ _ _).1 h))
    refine ⟨d, hz, fun x => ?_, hp.nodup_iff.2 (TreeK.FlattenProof.nodup_eraseDups' _), hs, fun x hx => ?_⟩
    · rw [hp.mem_iff, mem_liveOf]
    · exact hirr' x (mem_liveOf.2 hx)
  · rintro ⟨d, hz, hmem, hnd, hpw, hirr⟩
    refine ⟨⟨hz, fun a ha => ?_⟩, fun a ha b hb => ?_⟩
    · have := hirr a (mem_liveOf.1 ha)
      cases h : reachL ops (.atom a) (.atom a)
      · rfl
      · exact absurd ((reachL_iff _ _ _).1 h) this
    · by_cases hab : a = b
      · exact .inl (.inl hab)
      · have had := (hmem a).2 (mem_liveOf.1 ha)
        have hbd := (hmem b).2 (mem_liveOf.1 hb)
        rcases pairwise_total hpw a had b hbd hab with h | h
        · exact .inl (.inr ((reachL_iff _ _ _).2 h))
        · exact .inr ((reachL_iff _ _ _).2 h)

/-- The brute force decides `Clean` of the set-defined graggle. -/
theorem cleanBrute_clean (ops : List Op) : cleanBrute ops = true ↔ (Store.render ops).Clean := by
  rw [cleanBrute_iff]
  exact exists_congr fun d => (Store.denotes_iff ops d).symm

/-! ## Lines: the fast path with an exact fallback -/

/-- `flatten`'s serial placement ranks the graph and covers its vertices. -/
def rankedRun (s : LSnap) : Bool :=
  match placeRun s.ops [] with
  | none => false
  | some st => ranked s.g st.full && s.g.verts.all (st.ids.contains ·)

def cleanL (s : LSnap) : Bool := if rankedRun s then (flatten s).isSome else cleanBrute s.ops

/-- `flatten` is complete whenever its serial run ranks the graph (the
`Hist` assumption of `flatten_complete` is only used to get that). -/
theorem flatten_complete_ranked {s : LSnap} (hi : LSnap.Inv s) (hr : rankedRun s = true) {d : Doc}
    (hd : s.g.Denotes d) : flatten s = some d := by
  obtain ⟨hz, hmem, hnd, hpw, -⟩ := hd
  unfold rankedRun at hr
  cases hst : placeRun s.ops [] with
  | none => rw [hst] at hr; cases hr
  | some st =>
  rw [hst] at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨hrk, hverts⟩ := hr
  have hfn := (ranked_iff.1 hrk).1
  have hal : ∀ x, s.g.alive x = true → x ∈ st.ids := by
    intro x h
    have hx : s.g.verts.contains x = true := by
      unfold Incr.G.alive at h; exact (Bool.and_eq_true _ _ ▸ h).1
    exact List.contains_iff_mem.1 (List.all_eq_true.1 hverts x (List.contains_iff_mem.1 hx))
  have hd' : st.ids.filter s.g.alive = d := by
    refine (eq_of_pairwise (R := fun a b => s.g.Reach (.atom a) (.atom b)) hnd
      ((ids_nodup_of_full hfn).filter _) ?_ hpw ?_).symm
    · intro x
      rw [hmem, List.mem_filter]
      exact ⟨fun h => ⟨hal x h, h⟩, fun h => h.2⟩
    · refine List.pairwise_iff_forall_sublist.2 fun {a b} hab hba => ?_
      have hS : [a, b].Sublist st.ids := hab.trans List.filter_sublist
      have hF : [Anchor.atom a, .atom b].Sublist st.full := by
        unfold State.full
        exact ((hS.map Anchor.atom).trans (List.sublist_append_left _ _)).cons _
      have := Sound.idxOf_lt_of_sublist hfn hF
      have := (reach_ranked hrk hba).2.2
      omega
  unfold flatten
  rw [if_neg (by simp [hz]), hst]
  simp only
  rw [hd', if_pos]
  simp only [hrk, hverts, Bool.and_self, Bool.true_and]
  exact chainOK_of (hpw.imp fun h => segReach_complete hrk h)

/-- `cleanL` decides `Clean` of the snapshot's Level A view, on every snapshot. -/
theorem cleanL_iff {s : LSnap} (hi : LSnap.Inv s) : cleanL s = true ↔ (LSnap.abs s).Clean := by
  unfold cleanL
  split
  · next hr =>
    constructor
    · intro h
      cases hf : flatten s with
      | none => rw [hf] at h; cases h
      | some d => exact ⟨d, (LSnap.denotes_iff hi d).1 (flatten_sound hf)⟩
    · rintro ⟨d, hd⟩
      rw [flatten_complete_ranked hi hr ((LSnap.denotes_iff hi d).2 hd)]
      rfl
  · exact cleanBrute_clean s.ops

/-! ## Trees -/

def cleanT (s : TreeK.TSnap) : Bool := (TreeK.flatten s).isSome

theorem cleanT_iff (s : TreeK.TSnap) : cleanT s = true ↔ s.abs.Clean := by
  unfold cleanT TreeK.TSnap.abs
  constructor
  · intro h
    cases hf : TreeK.flatten s with
    | none => rw [hf] at h; cases h
    | some t => exact ⟨_, (TreeK.denotes_iff _ _).2 (TreeK.flatten_sound hf).1⟩
  · rintro ⟨tr, htr⟩
    obtain ⟨t, hf, -⟩ := TreeK.flatten_complete ((TreeK.denotes_iff _ _).1 htr)
    rw [hf]; rfl

end Mochi.Impl.Agent
