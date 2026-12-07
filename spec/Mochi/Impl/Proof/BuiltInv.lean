import Mochi.Impl.Proof.BuiltBase

/-!
# The invariant of stores built by `mochi`

`Good s`: change ids are unique; line op ids are unique across the store at
each key and below `nextId`; every file key written is below `nextId`; the
head's line ops come from landed changes, and each is in the snapshot of a
frontier change; the head's and every landed change's line histories are
well formed; and every submitted, not landed change was made on a view
inside the merge of its dependencies' snapshots (`pend`), which `hist_merge`
turns into a well-formed history when it lands.
-/

namespace Mochi.Impl.BuiltInv

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli Mochi.Impl.BuiltBase Mochi.Impl.EStore

def front (s : EStore) : List ChangeId :=
  s.repo.main.filter fun i => !s.repo.landed.any (·.deps.contains i)

theorem frontier_eq (st : State) : st.frontier = front st.store := rfl

theorem mem_front {s : EStore} {j : ChangeId} :
    j ∈ front s ↔ j ∈ s.repo.main ∧ ∀ c ∈ s.repo.store, c.id ∈ s.repo.main → j ∉ c.deps := by
  unfold front Repo.landed
  simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc hm hj => by simpa using h2 c ⟨hc, by simpa using hm⟩ hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    simpa using h2 c hc.1 (by simpa using hc.2)

structure Good (s : EStore) : Prop where
  run : EStore.Run init s
  snodup : (s.repo.store.map (·.id)).Nodup
  uniq : ∀ c₁ ∈ s.repo.store, ∀ c₂ ∈ s.repo.store, ∀ p, ∀ o₁ ∈ lopsAt c₁ p, ∀ o₂ ∈ lopsAt c₂ p,
    o₁.id = o₂.id → c₁.id = c₂.id ∧ o₁ = o₂
  nodupL : ∀ c ∈ s.repo.store, ∀ p, ((lopsAt c p).map (·.id)).Nodup
  keyB : ∀ c ∈ s.repo.store, ∀ f, ∀ o ∈ lopsAt c (fileKey f), f < nidOf s.repo.store
  depsM : ∀ c ∈ s.repo.store, ∀ d ∈ c.deps, d ∈ s.repo.main
  headL : ∀ k ks, ∀ o ∈ (s.head.get (k :: ks)).asLines.ops,
    ∃ c ∈ s.repo.store, c.id ∈ s.repo.main ∧ o ∈ lopsAt c (k :: ks)
  headT : ∀ o ∈ (s.head.get []).asTree.ops, ∃ c ∈ s.repo.store, o ∈ topsAt c
  cover : ∀ k ks, ∀ o ∈ (s.head.get (k :: ks)).asLines.ops,
    ∃ j ∈ front s, o ∈ (s.snapAt j (k :: ks)).asLines.ops
  snapInv : ∀ i p, (s.snapAt i p).asLines.Inv
  histH : ∀ f, Lines.Hist (s.head.get (fileKey f)).asLines.ops
  histS : ∀ i ∈ s.repo.main, ∀ f, Lines.Hist (s.snapAt i (fileKey f)).asLines.ops
  pend : ∀ c ∈ s.repo.store, c.id ∉ s.repo.main → ∀ f, ∃ V : List Lines.Op,
    Lines.Hist (V ++ lopsAt c (fileKey f)) ∧
      ∀ o ∈ V, o ∈ (s.mergeSnaps (fileKey f) c.deps).asLines.ops

theorem good_init : Good init where
  run := .refl _
  snodup := List.nodup_nil
  uniq _ h := absurd h List.not_mem_nil
  nodupL _ h := absurd h List.not_mem_nil
  keyB _ h := absurd h List.not_mem_nil
  depsM _ h := absurd h List.not_mem_nil
  headL _ _ _ h := absurd h List.not_mem_nil
  headT _ h := absurd h List.not_mem_nil
  cover _ _ _ h := absurd h List.not_mem_nil
  snapInv _ p := by cases p <;> exact LSnap.inv_empty
  histH _ := Lines.Hist.nil
  histS _ h := absurd h List.not_mem_nil
  pend _ h := absurd h List.not_mem_nil

section
variable {s : EStore} (G : Good s)
include G

theorem Good.sinv : SInv s := sinv_run G.run sinv_init

theorem Good.mainIn : MainIn s := run_main G.run (fun _ h => absurd h List.not_mem_nil)

/-- Two ops at the same line key in snapshots of the store are equal when their ids are. -/
theorem Good.snap_eq {k : String} {ks : List String} {i j : ChangeId} {a b : Lines.Op}
    (ha : a ∈ (s.snapAt i (k :: ks)).asLines.ops) (hb : b ∈ (s.snapAt j (k :: ks)).asLines.ops)
    (he : a.id = b.id) : a = b := by
  obtain ⟨c₁, hc₁, _, ha'⟩ := G.headL k ks a (G.sinv.subL i _ a ha)
  obtain ⟨c₂, hc₂, _, hb'⟩ := G.headL k ks b (G.sinv.subL j _ b hb)
  exact (G.uniq c₁ hc₁ c₂ hc₂ _ a ha' b hb' he).2

/-- The ops of a not landed change are new to the head. -/
theorem Good.fresh_head {c : Change R} (hc : c ∈ s.repo.store) (hn : c.id ∉ s.repo.main)
    (k : String) (ks : List String) :
    ∀ o ∈ lopsAt c (k :: ks), o.id ∉ (s.head.get (k :: ks)).asLines.ops.map (·.id) := by
  intro o ho hm
  obtain ⟨o', ho', he⟩ := List.mem_map.1 hm
  obtain ⟨c', hc', hm', ho''⟩ := G.headL k ks o' ho'
  have := (G.uniq c hc c' hc' _ o ho o' ho'' he.symm).1
  exact hn (this ▸ hm')

end

/-! ## Submitting a change -/

def addC (s : EStore) (c : Change R) : EStore :=
  { s with repo := { s.repo with store := s.repo.store ++ [c] } }

theorem submit_eq {s s' : EStore} {c : Change R} (h : s.submit c = some s') :
    c.id ∉ s.repo.store.map (·.id) ∧ s' = addC s c := by
  unfold submit at h
  split at h
  · cases h
  · cases h; exact ⟨‹_›, rfl⟩

theorem front_addC {s : EStore} {c : Change R} (hn : c.id ∉ s.repo.main) :
    front (addC s c) = front s := by
  have : (addC s c).repo.landed = s.repo.landed := by
    show (s.repo.store ++ [c]).filter (fun c => c.id ∈ s.repo.main) = s.repo.store.filter _
    rw [List.filter_append]
    have : [c].filter (fun c => decide (c.id ∈ s.repo.main)) = [] := by simp [hn]
    rw [this, List.append_nil]
  unfold front
  rw [this]; rfl

theorem mergeSnaps_addC (s : EStore) (c : Change R) (p : Path) :
    ∀ ds, (addC s c).mergeSnaps p ds = s.mergeSnaps p ds
  | [] => rfl
  | d :: ds => by
    show RC.join p _ _ = RC.join p _ _
    rw [mergeSnaps_addC s c p ds]; rfl

theorem good_submit {s s' : EStore} (G : Good s) {c : Change R} (hs : s.submit c = some s')
    (hdeps : ∀ d ∈ c.deps, d ∈ s.repo.main)
    (hge : ∀ p, ∀ o ∈ lopsAt c p, nidOf s.repo.store ≤ o.id)
    (hnd : ∀ p, ((lopsAt c p).map (·.id)).Nodup)
    (hkey : ∀ f, ∀ o ∈ lopsAt c (fileKey f), f < nidOf s.repo.store ∨ ∃ q ∈ topsAt c, q.id = f)
    (hpend : ∀ f, ∃ V : List Lines.Op, Lines.Hist (V ++ lopsAt c (fileKey f)) ∧
      ∀ o ∈ V, o ∈ (s.mergeSnaps (fileKey f) c.deps).asLines.ops) : Good s' := by
  obtain ⟨hfresh, rfl⟩ := submit_eq hs
  have hnm : c.id ∉ s.repo.main := fun h => hfresh (G.mainIn _ h)
  have hmono := nidOf_mono s.repo.store c
  have mem : ∀ {x}, x ∈ (addC s c).repo.store ↔ x ∈ s.repo.store ∨ x = c := by
    intro x; simp [addC]
  refine ⟨run_snoc G.run (.submit _ hs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, G.snapInv, G.histH,
    G.histS, ?_⟩
  · show ((s.repo.store ++ [c]).map (·.id)).Nodup
    rw [List.map_append]
    exact SnapList.nodup_append' G.snodup (by simp) (fun a ha hb => hfresh (by simp at hb; exact hb ▸ ha))
  · intro c₁ hc₁ c₂ hc₂ p o₁ ho₁ o₂ ho₂ he
    rcases mem.1 hc₁ with h₁ | h₁ <;> rcases mem.1 hc₂ with h₂ | h₂
    · exact G.uniq c₁ h₁ c₂ h₂ p o₁ ho₁ o₂ ho₂ he
    · subst h₂
      have x1 := lines_lt (S := s.repo.store) h₁ ho₁; have x2 := hge p o₂ ho₂
      rw [he] at x1; exact absurd x2 (Nat.not_le_of_lt x1)
    · subst h₁
      have x1 := lines_lt (S := s.repo.store) h₂ ho₂; have x2 := hge p o₁ ho₁
      rw [← he] at x1; exact absurd x2 (Nat.not_le_of_lt x1)
    · subst h₁ h₂
      exact ⟨rfl, Proof.eq_of_id_eq (hnd p) ho₁ ho₂ he⟩
  · intro c' hc' p
    rcases mem.1 hc' with hc' | rfl
    · exact G.nodupL c' hc' p
    · exact hnd p
  · intro c' hc' f o ho
    show f < nidOf (s.repo.store ++ [c])
    rcases mem.1 hc' with hc' | rfl
    · exact Nat.lt_of_lt_of_le (G.keyB c' hc' f o ho) hmono
    · rcases hkey f o ho with h | ⟨q, hq, rfl⟩
      · exact Nat.lt_of_lt_of_le h hmono
      · exact (tree_lt (S := s.repo.store ++ [c']) (by simp) hq).1
  · intro c' hc' d hd
    rcases mem.1 hc' with hc' | rfl
    · exact G.depsM c' hc' d hd
    · exact hdeps d hd
  · intro k ks o ho
    obtain ⟨c', hc', h1, h2⟩ := G.headL k ks o ho
    exact ⟨c', mem.2 (.inl hc'), h1, h2⟩
  · intro o ho
    obtain ⟨c', hc', h2⟩ := G.headT o ho
    exact ⟨c', mem.2 (.inl hc'), h2⟩
  · intro k ks o ho
    rw [front_addC hnm]
    exact G.cover k ks o ho
  · intro c' hc' hn f
    rw [mergeSnaps_addC]
    rcases mem.1 hc' with hc' | rfl
    · exact G.pend c' hc' hn f
    · exact hpend f

/-! ## Landing a change -/

theorem land_eq {s s' : EStore} {i : ChangeId} (h : s.land i = some s') :
    ∃ c ∈ s.repo.store, c.id ∉ s.repo.main ∧ (∀ d ∈ c.deps, d ∈ s.repo.main) ∧ s' = s.landC c := by
  unfold land at h
  split at h
  · cases h
  · next c hc =>
    split at h
    · next hcond => cases h; exact ⟨c, List.mem_of_find?_eq_some hc, hcond.1, hcond.2, rfl⟩
    · cases h

theorem good_land {s s' : EStore} (G : Good s) {i : ChangeId} (hl : s.land i = some s') : Good s' := by
  obtain ⟨c, hc, hn, hdeps, rfl⟩ := land_eq hl
  have I := G.sinv
  have hsnap : ∀ j ∈ s.repo.main, ∀ p, (s.landC c).snapAt j p = s.snapAt j p := by
    intro j hj p
    rw [landC_snapAt, ite_eq_right fun (h : j = c.id) => hn (h ▸ hj)]
  have hsnapc : ∀ p, (s.landC c).snapAt c.id p = (s.newSnap c).get p := by
    intro p; rw [landC_snapAt, ite_eq_left rfl]
  have hmain : ∀ {j}, j ∈ (s.landC c).repo.main ↔ j ∈ s.repo.main ∨ j = c.id := by
    intro j; show j ∈ s.repo.main ++ [c.id] ↔ _; simp
  have heqc : ∀ c' ∈ s.repo.store, c'.id = c.id → c' = c :=
    fun c' hc' he => SnapList.nodup_map_inj G.snodup hc' hc he
  -- the frontier after landing
  have hf1 : ∀ j ∈ front s, j ∉ c.deps → j ∈ front (s.landC c) := by
    intro j hj hjd
    obtain ⟨h1, h2⟩ := mem_front.1 hj
    refine mem_front.2 ⟨hmain.2 (.inl h1), fun c' hc' hm' => ?_⟩
    rcases hmain.1 hm' with hm' | hm'
    · exact h2 c' hc' hm'
    · rw [heqc c' hc' hm']; exact hjd
  have hf2 : c.id ∈ front (s.landC c) := by
    refine mem_front.2 ⟨hmain.2 (.inr rfl), fun c' hc' _ hd => hn (G.depsM c' hc' _ hd)⟩
  -- the merged snapshot is inside the head
  have hMH : ∀ k ks, ∀ o ∈ (s.mergeSnaps (k :: ks) c.deps).asLines.ops,
      o ∈ (s.head.get (k :: ks)).asLines.ops :=
    fun k ks => (mergeSnaps_sub I (k :: ks) c.deps).2
  -- the histories at a file key
  have key : ∀ k ks, Lines.Hist (s.mergeSnaps (k :: ks) c.deps).asLines.ops →
      (∃ V : List Lines.Op, Lines.Hist (V ++ lopsAt c (k :: ks)) ∧
        ∀ o ∈ V, o ∈ (s.mergeSnaps (k :: ks) c.deps).asLines.ops) →
      Lines.Hist (s.head.get (k :: ks)).asLines.ops →
      Lines.Hist ((s.landC c).head.get (k :: ks)).asLines.ops ∧
        Lines.Hist ((s.newSnap c).get (k :: ks)).asLines.ops := by
    intro k ks hMhist ⟨V, hVC, hVM⟩ hHd
    have hCnd := G.nodupL c hc (k :: ks)
    have hCfH := G.fresh_head hc hn k ks
    have hCfM : ∀ o ∈ lopsAt c (k :: ks),
        o.id ∉ (s.mergeSnaps (k :: ks) c.deps).asLines.ops.map (·.id) :=
      fun o ho hm => by
        obtain ⟨o', ho', he⟩ := List.mem_map.1 hm
        exact hCfH o ho (he ▸ List.mem_map_of_mem (hMH _ _ o' ho'))
    have hNS : ((s.newSnap c).get (k :: ks)).asLines.ops =
        (s.mergeSnaps (k :: ks) c.deps).asLines.ops ++ lopsAt c (k :: ks) := by
      rw [newSnap_lines, lapply_ops_filter _ _ (nodup_of_ids hCnd), filter_fresh hCfM]
    have hS := Proof.hist_merge hMhist hVC hVM hCfM
    refine ⟨?_, hNS ▸ hS⟩
    have hnd : ((s.newSnap c).get (k :: ks)).asLines.ops.Nodup := by
      rw [hNS]; exact nodup_of_ids (Proof.ids_nodup_of_hist hS)
    rcases landC_head_ops hnd with h | h
    · rw [h, hNS, List.filter_append, filter_sub (hMH _ _), List.nil_append, filter_fresh hCfH]
      exact Proof.hist_merge hHd hVC (fun o ho => hMH _ _ o (hVM o ho)) hCfH
    · rw [h]; exact Lines.Hist.nil
  have hH : ∀ f, Lines.Hist ((s.landC c).head.get (fileKey f)).asLines.ops ∧
      Lines.Hist ((s.newSnap c).get (fileKey f)).asLines.ops := fun f =>
    key "f" [toString f]
      (hist_mergeSnaps c.deps (fun d hd => G.histS d (hdeps d hd) f)
        (fun a b ⟨_, _, ha⟩ ⟨_, _, hb⟩ e => G.snap_eq ha hb e))
      (G.pend c hc hn f) (G.histH f)
  refine ⟨run_snoc G.run (.land _ hl), G.snodup, G.uniq, G.nodupL, G.keyB,
    fun c' hc' d hd => hmain.2 (.inl (G.depsM c' hc' d hd)), ?_, ?_, ?_, ?_, fun f => (hH f).1, ?_, ?_⟩
  · intro k ks o ho
    rcases mem_landC_head.1 ho with ho | ho
    · obtain ⟨c', hc', h1, h2⟩ := G.headL k ks o ho
      exact ⟨c', hc', hmain.2 (.inl h1), h2⟩
    · rcases mem_newSnap.1 ho with ho | ho
      · obtain ⟨c', hc', h1, h2⟩ := G.headL k ks o (hMH k ks o ho)
        exact ⟨c', hc', hmain.2 (.inl h1), h2⟩
      · exact ⟨c, hc, hmain.2 (.inr rfl), ho⟩
  · intro o ho
    rcases mem_landC_headT ho with ho | ho | ho
    · exact G.headT o ho
    · exact G.headT o ((mergeSnaps_sub I [] c.deps).1 o ho)
    · exact ⟨c, hc, ho⟩
  · intro k ks o ho
    have hnew : ∀ o ∈ ((s.newSnap c).get (k :: ks)).asLines.ops,
        ∃ j ∈ front (s.landC c), o ∈ ((s.landC c).snapAt j (k :: ks)).asLines.ops :=
      fun o ho => ⟨c.id, hf2, by rw [hsnapc]; exact ho⟩
    rcases mem_landC_head.1 ho with ho | ho
    · obtain ⟨j, hj, hoj⟩ := G.cover k ks o ho
      by_cases hjd : j ∈ c.deps
      · exact hnew o (mem_newSnap.2 (.inl (mem_mergeSnaps.2 ⟨j, hjd, hoj⟩)))
      · refine ⟨j, hf1 j hj hjd, ?_⟩
        rw [hsnap j (mem_front.1 hj).1]; exact hoj
    · exact hnew o ho
  · intro j p
    rw [landC_snapAt]
    split
    · rw [newSnap_get]
      split
      · cases p with
        | nil => exact LSnap.inv_empty
        | cons k ks => exact LSnap.inv_apply _ (inv_mergeSnaps G.snapInv _ _)
      · cases p <;> exact LSnap.inv_empty
    · exact G.snapInv j p
  · intro j hj f
    rcases hmain.1 hj with hj | rfl
    · rw [hsnap j hj]; exact G.histS j hj f
    · rw [hsnapc]; exact (hH f).2
  · intro c' hc' hn' f
    have hn'' : c'.id ∉ s.repo.main := fun h => hn' (hmain.2 (.inl h))
    obtain ⟨V, hVC, hVM⟩ := G.pend c' hc' hn'' f
    refine ⟨V, hVC, fun o ho => ?_⟩
    obtain ⟨d, hd, hod⟩ := mem_mergeSnaps.1 (hVM o ho)
    refine mem_mergeSnaps.2 ⟨d, hd, ?_⟩
    rw [hsnap d (G.depsM c' hc' d hd)]; exact hod

end Mochi.Impl.BuiltInv
