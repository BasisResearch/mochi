import Mochi.Impl.Agent.DeclS1
import Mochi.Impl.Agent.DeclBlocks
import Mochi.Impl.Agent.Cli
import Mochi.Impl.Proof.BuiltInv
import Mochi.Impl.Proof.SnapshotMain

/-!
# C14 P5: what `land` reads is `DeclS1Span`'s `S`, on stores `mochi` builds

`Cli.spanOf` reads a declaration's span off the ops of the change's past at
the file key, in store order (`pastOps`). This file proves:

* `mem_snap_past`: on every store reachable by the store protocol, the ops of
  a landed change's snapshot at a line key are exactly `pastOps` (the ops of
  the change and of every change in its past). The snapshot is a well-formed
  history (`Good.histS`), and its flattening is the change's document.
* `declS1_mem`: `DeclS1Span` for any `S` given as a set of ops (no order).
* `land_declS1`: on a `Good` store, for a landed change `c` and a file `f`:
  if no op of `main` outside `pastOps` deletes or anchors on a line of
  `spanSafe (pastOps ...) X` (what `land` checks), the block `X` of `c`'s
  document is the same block of `main`'s.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.LinesS Mochi.Impl.BuiltInv Mochi.Impl.BuiltBase Mochi.Impl.EStore

/-- The ops of `c` and its past at key `p`, in store order: what `spanOf` reads. -/
def pastOps (S : List (Change R)) (c : Change R) (p : Path) : List Lines.Op :=
  (S.filter fun d => d.id == c.id || reachB (depPairs S) c.id d.id).flatMap fun d => lopsAt d p

theorem mem_pastOps {S : List (Change R)} {c : Change R} {p : Path} {o : Lines.Op} :
    o ∈ pastOps S c p ↔ ∃ e ∈ S, (e.id = c.id ∨ InPast S c.id e.id) ∧ o ∈ lopsAt e p := by
  unfold pastOps
  simp only [List.mem_flatMap, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, h⟩, ho⟩
    refine ⟨e, he, ?_, ho⟩
    rcases h with h | h
    · exact .inl h
    · exact .inr ((inPast_iff_path _ _ _).2 ((reachB_iff _ _ _).1 h))
  · rintro ⟨e, he, h, ho⟩
    refine ⟨e, ⟨he, ?_⟩, ho⟩
    rcases h with h | h
    · exact .inl h
    · exact .inr ((reachB_iff _ _ _).2 ((inPast_iff_path _ _ _).1 h))

/-! ## Facts about `InPast` -/

theorem inPast_first {S : List (Change R)} {x y : ChangeId} (h : InPast S x y) :
    ∃ c ∈ S, c.id = x ∧ ∃ d ∈ c.deps, d = y ∨ InPast S d y := by
  induction h with
  | dep hc hd => exact ⟨_, hc, rfl, _, hd, .inl rfl⟩
  | trans _ h₂ ih₁ _ =>
    obtain ⟨c, hc, hx, d, hd, h⟩ := ih₁
    refine ⟨c, hc, hx, d, hd, .inr ?_⟩
    rcases h with rfl | h
    · exact h₂
    · exact .trans h h₂

theorem inPast_append {S : List (Change R)} (T : List (Change R)) {x y : ChangeId} (h : InPast S x y) :
    InPast (S ++ T) x y := by
  induction h with
  | dep hc hd => exact .dep (List.mem_append_left _ hc) hd
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-! ## The invariant -/

/-- On every store the protocol reaches: change ids are unique, `main` names
changes of the store, a landed change's dependencies are landed, and a landed
change's snapshot at a line key holds exactly the ops of it and its past. -/
structure PastInv (s : EStore) : Prop where
  nd : (s.repo.store.map (·.id)).Nodup
  mainIn : ∀ i ∈ s.repo.main, ∃ c ∈ s.repo.store, c.id = i
  depsL : ∀ c ∈ s.repo.store, c.id ∈ s.repo.main → ∀ d ∈ c.deps, d ∈ s.repo.main
  snap : ∀ c ∈ s.repo.store, c.id ∈ s.repo.main → ∀ k ks o,
    o ∈ (s.snapAt c.id (k :: ks)).asLines.ops ↔
      ∃ e ∈ s.repo.store, (e.id = c.id ∨ InPast s.repo.store c.id e.id) ∧ o ∈ lopsAt e (k :: ks)

theorem pastInv_init : PastInv init where
  nd := List.nodup_nil
  mainIn _ h := absurd h List.not_mem_nil
  depsL _ h := absurd h List.not_mem_nil
  snap _ h := absurd h List.not_mem_nil

theorem ds_eq_of_id {S : List (Change R)} (hn : (S.map (·.id)).Nodup) {a b : Change R} (ha : a ∈ S)
    (hb : b ∈ S) (he : a.id = b.id) : a = b := by
  induction S with
  | nil => cases ha
  | cons x S ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · exact absurd (by rw [← h1, he]; exact List.mem_map_of_mem (f := (·.id)) h2) hn.1
    · exact absurd (by rw [← h2, ← he]; exact List.mem_map_of_mem (f := (·.id)) h1) hn.1
    · exact ih hn.2 h1 h2

section
variable {s : EStore} (I : PastInv s)
include I

theorem PastInv.inPast_main {x y : ChangeId} (h : InPast s.repo.store x y) (hx : x ∈ s.repo.main) :
    y ∈ s.repo.main := by
  induction h with
  | dep hc hd => exact I.depsL _ hc hx _ hd
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hx)

theorem PastInv.submit {c' : Change R} (hf : c'.id ∉ s.repo.store.map (·.id)) :
    PastInv { s with repo := { s.repo with store := s.repo.store ++ [c'] } } := by
  have hcm : c'.id ∉ s.repo.main := fun h => by
    obtain ⟨c, hc, he⟩ := I.mainIn _ h
    exact hf (he ▸ List.mem_map_of_mem hc)
  have old : ∀ c ∈ s.repo.store ++ [c'], c.id ∈ s.repo.main → c ∈ s.repo.store := by
    intro c hc hm
    rcases List.mem_append.1 hc with hc | hc
    · exact hc
    · rw [List.mem_singleton.1 hc] at hm; exact absurd hm hcm
  -- paths from landed changes stay in the old store
  have drop : ∀ {x y}, InPast (s.repo.store ++ [c']) x y → x ∈ s.repo.main →
      InPast s.repo.store x y ∧ y ∈ s.repo.main := by
    intro x y h hx
    induction h with
    | dep hc hd =>
      have hc' := old _ hc hx
      exact ⟨.dep hc' hd, I.depsL _ hc' hx _ hd⟩
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨h₁, hb⟩ := ih₁ hx
      obtain ⟨h₂, hd⟩ := ih₂ hb
      exact ⟨.trans h₁ h₂, hd⟩
  refine ⟨?_, fun i hi => ?_, fun c hc hm => I.depsL c (old c hc hm) hm, fun c hc hm k ks o => ?_⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨I.nd, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb e => hf (by
      rw [List.map_singleton, List.mem_singleton] at hb; rw [← hb, ← e]; exact ha)⟩
  · obtain ⟨c, hc, he⟩ := I.mainIn i hi
    exact ⟨c, List.mem_append_left _ hc, he⟩
  · have hc' := old c hc hm
    show o ∈ (s.snapAt c.id (k :: ks)).asLines.ops ↔ _
    rw [I.snap c hc' hm k ks o]
    constructor
    · rintro ⟨e, he, h, ho⟩
      exact ⟨e, List.mem_append_left _ he, h.imp id (inPast_append _), ho⟩
    · rintro ⟨e, he, h, ho⟩
      have hem : e.id ∈ s.repo.main := by
        rcases h with h | h
        · rw [h]; exact hm
        · exact (drop h hm).2
      refine ⟨e, old e he hem, ?_, ho⟩
      rcases h with h | h
      · exact .inl h
      · exact .inr (drop h hm).1

theorem PastInv.land {c : Change R} (hc : c ∈ s.repo.store) (hn : c.id ∉ s.repo.main)
    (hd : ∀ d ∈ c.deps, d ∈ s.repo.main) : PastInv (s.landC c) := by
  have hS : (s.landC c).repo.store = s.repo.store := rfl
  have hM : (s.landC c).repo.main = s.repo.main ++ [c.id] := rfl
  have memM : ∀ i, i ∈ (s.landC c).repo.main ↔ i ∈ s.repo.main ∨ i = c.id := by
    intro i; rw [hM, List.mem_append, List.mem_singleton]
  refine ⟨I.nd, fun i hi => ?_, fun e he hm d hde => ?_, fun e he hm k ks o => ?_⟩
  · rcases (memM i).1 hi with hi | rfl
    · exact I.mainIn i hi
    · exact ⟨c, hc, rfl⟩
  · rw [hS] at he
    refine (memM d).2 (.inl ?_)
    rcases (memM e.id).1 hm with hm | hm
    · exact I.depsL e he hm d hde
    · rw [ds_eq_of_id I.nd he hc hm] at hde; exact hd d hde
  · rw [hS] at he ⊢
    rw [landC_snapAt]
    by_cases hec : e.id = c.id
    · rw [if_pos hec, mem_newSnap, mem_mergeSnaps]
      have hce : e = c := ds_eq_of_id I.nd he hc hec
      subst hce
      constructor
      · rintro (⟨d, hdd, ho⟩ | ho)
        · obtain ⟨g, hg, hgd⟩ := I.mainIn d (hd d hdd)
          rw [← hgd, I.snap g hg (hgd ▸ hd d hdd) k ks o] at ho
          obtain ⟨g', hg', h, ho⟩ := ho
          refine ⟨g', hg', .inr ?_, ho⟩
          have e1 : InPast s.repo.store e.id g.id := hgd ▸ .dep he hdd
          rcases h with h | h
          · exact h ▸ e1
          · exact .trans e1 h
        · exact ⟨e, he, .inl rfl, ho⟩
      · rintro ⟨g, hg, h, ho⟩
        rcases h with h | h
        · exact .inr (ds_eq_of_id I.nd hg he h ▸ ho)
        · obtain ⟨c₀, hc₀, hc₀e, d, hdd, hd'⟩ := inPast_first h
          rw [ds_eq_of_id I.nd hc₀ he hc₀e] at hdd
          left
          refine ⟨d, hdd, ?_⟩
          obtain ⟨g', hg', hgd⟩ := I.mainIn d (hd d hdd)
          rw [← hgd, I.snap g' hg' (hgd ▸ hd d hdd) k ks o]
          refine ⟨g, hg, ?_, ho⟩
          rcases hd' with rfl | hd'
          · exact .inl hgd.symm
          · exact .inr (hgd ▸ hd')
    · rw [if_neg hec]
      have hm' : e.id ∈ s.repo.main := ((memM e.id).1 hm).resolve_right hec
      exact I.snap e he hm' k ks o

end

theorem pastInv_run {a b : EStore} (h : EStore.Run a b) (I : PastInv a) : PastInv b := by
  induction h with
  | refl => exact I
  | step st _ ih =>
    apply ih
    cases st with
    | submit c h =>
      unfold EStore.submit at h
      split at h
      · cases h
      · next hf => cases h; exact I.submit hf
    | land i h =>
      unfold EStore.land at h
      split at h
      · cases h
      · next c hfind =>
        split at h
        · next hcond =>
          cases h
          have hc : c ∈ _ := List.mem_of_find?_eq_some hfind
          exact I.land hc hcond.1 hcond.2
        · cases h

/-- **A landed change's snapshot holds exactly the ops `spanOf` reads.** -/
theorem mem_snap_past {s : EStore} (h : EStore.Run init s) {c : Change R} (hc : c ∈ s.repo.store)
    (hm : c.id ∈ s.repo.main) (k : String) (ks : List String) (o : Lines.Op) :
    o ∈ (s.snapAt c.id (k :: ks)).asLines.ops ↔ o ∈ pastOps s.repo.store c (k :: ks) := by
  rw [(pastInv_run h pastInv_init).snap c hc hm k ks o, mem_pastOps]

/-! ## `spanOf` reads `pastOps` -/

/-- `spanOf` is `spanSafe` of `pastOps` at the file the path names in the
change's view (or the ids themselves when the path is no live file there). -/
theorem spanOf_cases (st : Fast.FState) (c : Change R) (p : List String) (ids : List Nat) :
    spanOf st c p ids = ids ∨ ∃ f, spanOf st c p ids = spanSafe (pastOps (storeOf st) c (fileKey f)) ids := by
  unfold spanOf
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · next f _ _ => exact .inr ⟨f, rfl⟩

/-! ## `DeclS1` with `S` given as a set of ops -/

/-- `DeclS1Span` for any `S` given by its ops (a nodup list in any order). -/
theorem declS1_mem (H S : List Lines.Op) (d d' : Lines.Doc) (X : List Lines.OpId) (hH : Lines.Hist H)
    (hsub : ∀ o ∈ S, o ∈ H) (hnd : S.Nodup) (hdc : ∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S)
    (hSd : Lines.SpecDenotes S d) (hHd : Lines.SpecDenotes H d') (hX : X ≠ [])
    (hXi : ∃ i, X = (d.drop i).take X.length)
    (hU : ∀ o ∈ H, o ∉ S → ∀ y, InSpan S X y → y ∉ opAtoms o) : SameBlock d d' X := by
  let S' := H.filter fun o => decide (o ∈ S)
  have hm : ∀ o, o ∈ S' ↔ o ∈ S := fun o => by
    simp only [S', List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub o h, h⟩⟩
  have hnd' : S'.Nodup := (nodup_of_map (Mochi.Lines.Proof.hist_basic hH).1).sublist List.filter_sublist
  have perm : S'.Perm S := (List.perm_ext_iff_of_nodup hnd' hnd).2 hm
  refine declS1Span H S' d d' X hH List.filter_sublist (fun o ho p hp hpo => (hm p).2 (hdc o ((hm o).1 ho) p hp hpo))
    ((Mochi.Impl.Proof.specDenotes_perm perm d).2 hSd) hHd hX hXi ?_
  exact fun o ho hoS y hy => hU o ho (fun h => hoS ((hm o).2 h)) y (inSpan_congr hm hy)

/-! ## On stores `mochi` builds -/

/-- **`land`'s check gives declaration-level S1.** On a store built by
`mochi` (`Good`), for a landed change `c` and file `f` with document `d` in
`c`'s snapshot and `d'` on `main`: if no op of `main` outside `c`'s past
deletes or anchors on a line of `spanSafe (pastOps ...) X` (the span `land`
reads, `spanOf_cases`), then the block `X` of `d` is the same block of `d'`. -/
theorem land_declS1 {s : EStore} (G : Good s) {c : Change R} (hc : c ∈ s.repo.store)
    (hm : c.id ∈ s.repo.main) (f : Nat) {d d' : Lines.Doc}
    (hd : flatten (s.snapAt c.id (fileKey f)).asLines = some d)
    (hd' : flatten (s.head.get (fileKey f)).asLines = some d') {X : List Lines.OpId} (hX : X ≠ [])
    (hXi : ∃ i, X = (d.drop i).take X.length)
    (hU : ∀ o ∈ (s.head.get (fileKey f)).asLines.ops, o ∉ pastOps s.repo.store c (fileKey f) →
      ∀ y ∈ spanSafe (pastOps s.repo.store c (fileKey f)) X, y ∉ opAtoms o) :
    SameBlock d d' X := by
  have hH := G.histH f
  have hS := G.histS c.id hm f
  have memS : ∀ o, o ∈ (s.snapAt c.id (fileKey f)).asLines.ops ↔ o ∈ pastOps s.repo.store c (fileKey f) :=
    fun o => mem_snap_past G.run hc hm "f" [toString f] o
  have hidsH := (Mochi.Lines.Proof.hist_basic hH).1
  refine declS1_mem _ _ d d' X hH (G.sinv.subL c.id (fileKey f)) (nodup_of_map (Mochi.Lines.Proof.hist_basic hS).1)
    ?_ ((flatten_spec (G.snapInv c.id _) hS d).1 hd) ((flatten_spec (G.sinv.inv _) hH d').1 hd') hX hXi ?_
  · intro o ho p hp hpo
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 ((Mochi.Lines.Proof.hist_basic hS).2.1 o ho p.id hpo)
    have : q = p := Mochi.Impl.Proof.eq_of_id_eq hidsH (G.sinv.subL c.id _ q hq) hp hqe
    exact this ▸ hq
  · intro o ho hoS y hy
    exact hU o ho (fun h => hoS ((memS o).2 h)) y (spanSafe_covers memS hy)

/-- An op of a change's line edits at a file is among the atoms it touched. -/
theorem opAtoms_touched {c : Change R} {k : String} {ks : List String} {o : Lines.Op}
    (ho : o ∈ lopsAt c (k :: ks)) {y : Nat} (hy : y ∈ opAtoms o) : y ∈ touched c := by
  obtain ⟨op, he, rfl⟩ := mem_opsAt_edit ho
  unfold touched
  exact List.mem_flatMap.2 ⟨_, he, hy⟩

/-- **Not decl-stale gives declaration-level S1.** On a store built by
`mochi`, let `c` be landed and `M'` hold every other landed change (what
`land` passes the engine: `main` without `c`). If the declaration read set `R'`
covers the span `land` reads for the block `X` of `c`'s document of file `f`
(`spanSafe (pastOps ...) X`, `spanOf_cases`) and the landing is not
decl-stale on `R'` (`declFlags_ok`: no `Flag.stale`), then `X` is the same
block on `main`. -/
theorem land_declS1_of_not_stale {s : EStore} (G : Good s) {c : Change R} (hc : c ∈ s.repo.store)
    (hm : c.id ∈ s.repo.main) {M' : List ChangeId} (hM : ∀ i ∈ s.repo.main, i ≠ c.id → i ∈ M')
    (f : Nat) {d d' : Lines.Doc}
    (hd : flatten (s.snapAt c.id (fileKey f)).asLines = some d)
    (hd' : flatten (s.head.get (fileKey f)).asLines = some d') {X : List Lines.OpId} (hX : X ≠ [])
    (hXi : ∃ i, X = (d.drop i).take X.length) {R' : List Nat}
    (hR : ∀ y ∈ spanSafe (pastOps s.repo.store c (fileKey f)) X, y ∈ R')
    (hns : ¬ DeclStale s.repo.store M' c R') : SameBlock d d' X := by
  refine land_declS1 G hc hm f hd hd' hX hXi fun o ho hop y hy hyo => hns ?_
  obtain ⟨c', hc', hcm, ho'⟩ := G.headL "f" [toString f] o ho
  have hne : c'.id ≠ c.id := fun h => hop (mem_pastOps.2 ⟨c', hc', .inl h, ho'⟩)
  have hnp : ¬ InPast s.repo.store c.id c'.id := fun h => hop (mem_pastOps.2 ⟨c', hc', .inr h, ho'⟩)
  exact ⟨c', Store.mem_landed.2 ⟨hc', hM _ hcm hne⟩, hnp, hne, y, hR y hy, opAtoms_touched ho' hyo⟩

/-! ## The fast store `land` reads is the reference store -/

/-- `spanOf` reads the reference store's changes. -/
theorem storeOf_srel {st : Fast.FState} {s : EStore} (hr : st.SRel s) : storeOf st = s.repo.store := by
  show storeOfF st = _
  rw [storeOfF_eq, hr.store]; rfl

/-- The fast flattening of a change's view of a file is the reference
snapshot's flattening, the document `land_declS1` speaks of. -/
theorem snapDoc_srel {st : Fast.FState} (I : st.Inv) {s : EStore} (hr : st.SRel s) (i : ChangeId) (f : Nat) :
    Fast.FL.flatten (st.changeView i).env ((st.changeView i).get (fileKey f)).asLines =
      flatten (s.snapAt i (fileKey f)).asLines := by
  obtain ⟨⟨hcan, _⟩, hreg⟩ := I.snap_fok i (fileKey f)
  have hex := I.exOK hreg
  show Fast.FL.flatten st.env (st.snapAt i (fileKey f)).asLines = _
  rw [Fast.flatten_eq hcan hex, hr.snap]
  rfl

/-- A declaration the provider reports for a file of a change's view is a
block of the change's document of that file (`DeclBlocks.lean`), on the
reference store. -/
theorem decl_block_srel {prov : List String → List (Nat × Bytes) → List Mochi.Search.Decl}
    (hp : DeclsContiguous prov) {st : Fast.FState} (I : st.Inv) {s : EStore} (hr : st.SRel s)
    {c : ChangeId} {f : Nat} {ls : List (Nat × Bytes)} (h : (st.changeView c).fileLines f = some ls)
    {p : List String} {D : Mochi.Search.Decl} (hD : D ∈ prov p ls) :
    ∃ d, flatten (s.snapAt c (fileKey f)).asLines = some d ∧ D.ids ≠ [] ∧
      ∃ i, D.ids = (d.drop i).take D.ids.length := by
  obtain ⟨d, hd, hne, hi⟩ := decl_block hp h hD
  rw [snapDoc_srel I hr] at hd
  exact ⟨d, hd, hne, hi⟩

/-- **End to end.** On a store built by `mochi` (`Good`, simulated by the
fast store `land` reads), let `c` be landed, `M'` every other landed change,
and `D` a declaration the provider (`DeclsContiguous`, e.g. C9's
`fileDecls`) reports in file `f` of `c`'s view. If the read set covers the
span `land` reads for `D` at `f` and the landing is not decl-stale on it,
then `D`'s lines are the same block on `main` as in `c`'s document. -/
theorem decl_same_block {prov : List String → List (Nat × Bytes) → List Mochi.Search.Decl}
    (hp : DeclsContiguous prov) {s : EStore} (G : Good s) {st : Fast.FState} (I : st.Inv)
    (hr : st.SRel s) {c : Change R} (hc : c ∈ s.repo.store) (hm : c.id ∈ s.repo.main)
    {M' : List ChangeId} (hM : ∀ i ∈ s.repo.main, i ≠ c.id → i ∈ M')
    {f : Nat} {ls : List (Nat × Bytes)} (hls : (st.changeView c.id).fileLines f = some ls)
    {p : List String} {D : Mochi.Search.Decl} (hD : D ∈ prov p ls) {d' : Lines.Doc}
    (hd' : flatten (s.head.get (fileKey f)).asLines = some d') {R' : List Nat}
    (hR : ∀ y ∈ spanSafe (pastOps (storeOf st) c (fileKey f)) D.ids, y ∈ R')
    (hns : ¬ DeclStale (storeOf st) M' c R') :
    ∃ d, flatten (s.snapAt c.id (fileKey f)).asLines = some d ∧ SameBlock d d' D.ids := by
  obtain ⟨d, hd, hne, hi⟩ := decl_block_srel hp I hr hls hD
  rw [storeOf_srel hr] at hR hns
  exact ⟨d, hd, land_declS1_of_not_stale G hc hm hM f hd hd' hne hi hR hns⟩

/-! ## The path names one file, so `spanOf` and the provider read the same one -/

/-- **Paths are unique among a clean tree's live files.** -/
theorem liveFiles_path_unique {s : TreeK.TSnap} {t : List (Tree.Inode × Tree.Loc)}
    (ht : TreeK.flatten s = some t) (ops : List Tree.Op) {x y : Tree.Inode × List String}
    (hx : x ∈ liveFiles ops t) (hy : y ∈ liveFiles ops t) (he : x.2 = y.2) : x = y := by
  obtain ⟨-, -, -, px⟩ := SnapMain.mem_liveFiles.1 hx
  obtain ⟨-, -, -, py⟩ := SnapMain.mem_liveFiles.1 hy
  rw [he] at px
  have hf := SnapTree.pathOf_inj (TreeK.flatten_sound ht).2 (SnapMain.flatten_parts ht).2 px py
  exact Prod.ext hf he

/-- `spanOf` at a live file's path reads that file's past. -/
theorem spanOf_file {st : Fast.FState} {c : Change R} {t : List (Tree.Inode × Tree.Loc)}
    (ht : TreeK.flatten ⟨((st.changeView c.id).get treePath).treeOps.toList⟩ = some t)
    {f : Tree.Inode} {p : List String}
    (hf : (f, p) ∈ liveFiles ((st.changeView c.id).get treePath).treeOps.toList t) (ids : List Nat) :
    spanOf st c p ids = spanSafe (pastOps (storeOf st) c (fileKey f)) ids := by
  unfold spanOf
  dsimp only
  rw [ht]
  dsimp only
  cases hfind : (liveFiles ((st.changeView c.id).get treePath).treeOps.toList t).find? (·.2 == p) with
  | none =>
    exact absurd (List.find?_eq_none.1 hfind (f, p) hf) (by simp)
  | some x =>
    have hx := List.mem_of_find?_eq_some hfind
    have hxp : x.2 = p := by simpa using List.find?_some hfind
    have := liveFiles_path_unique ht _ hx hf hxp
    subst this
    rfl

/-- **`land`'s decl-stale check gives declaration-level S1, end to end.** On
a store built by `mochi` (`Good`), simulated by the fast store `land` reads,
let `c` be landed and `D` a declaration of C9's index of `c`'s view (as
`declReads` reads it). If the read set `R'` covers `spanOf st c D.path D.ids`
(the span `declReads` puts in it) and the landing is not decl-stale on it
against every other landed change (the `M'` `land` passes), then `D` lies in
a file `f` whose document in `c`'s snapshot is `d`, and wherever `main`'s
file is clean, `D`'s lines are the same block of it. -/
theorem land_decl_same_block {s : EStore} (G : Good s) {st : Fast.FState} (I : st.Inv)
    (hr : st.SRel s) {c : Change R} (hc : c ∈ s.repo.store) (hm : c.id ∈ s.repo.main)
    {D : Mochi.Search.Decl} (hD : D ∈ (Mochi.Search.fastSource st (st.changeView c.id)).decls)
    {R' : List Nat} (hR : ∀ y ∈ spanOf st c D.path D.ids, y ∈ R')
    (hns : ¬ DeclStale (storeOf st) ((mainOf st).filter (· != c.id)) c R') :
    ∃ f d, flatten (s.snapAt c.id (fileKey f)).asLines = some d ∧
      ∀ d', flatten (s.head.get (fileKey f)).asLines = some d' → SameBlock d d' D.ids := by
  unfold Mochi.Search.Source.decls at hD
  obtain ⟨⟨p, ls⟩, hfile, hD⟩ := List.mem_flatMap.1 hD
  simp only at hD
  split at hD
  case isFalse => cases hD
  change (p, ls) ∈ Mochi.Search.fastFiles (st.changeView c.id) at hfile
  unfold Mochi.Search.fastFiles at hfile
  dsimp only at hfile
  cases ht : TreeK.flatten ⟨((st.changeView c.id).get treePath).treeOps.toList⟩ with
  | none => rw [ht] at hfile; cases hfile
  | some t =>
    rw [ht] at hfile
    obtain ⟨⟨f, p0⟩, hlive, hfl⟩ := List.mem_filterMap.1 hfile
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfl
    obtain ⟨ls', hls, rfl, rfl⟩ := hfl
    have hpath : D.path = p0 := fileDecls_path hD
    rw [hpath, spanOf_file ht hlive] at hR
    rw [storeOf_srel hr] at hR hns
    obtain ⟨d, hd, hne, hi⟩ := decl_block_srel fileDecls_contiguous I hr hls hD
    refine ⟨f, d, hd, fun d' hd' => land_declS1_of_not_stale G hc hm ?_ f hd hd' hne hi hR hns⟩
    intro i hi hic
    rw [hr.main] at hi
    exact List.mem_filter.2 ⟨hi, by simpa using hic⟩

end Mochi.Impl.Agent
