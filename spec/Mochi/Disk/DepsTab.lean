import Mochi.Disk.IxSearch
import Mochi.Disk.Reads

/-!
# C27 S1 M4: dependencies and the past, from mapped tables

Two table files: the span table (one row per change in store order: id, start,
count, in the index's 3-cell format, so `lookupM` finds a row by binary search)
and the dependency table (every change's dependency ids, end to end). A
change's dependencies are `count` cells read from `start`: no object is decoded.

* `lookupM_eq`: `lookupM` on an index file is `find?` on its entries.
* `depsAtM_eq`: the dependencies read through the two tables are those of the
  list they were written from.
* `depsAtM_load`: written from the store's index (`depsList`), they are
  `depsOf st` of the loaded state, and `pastM_load`: the past of a change
  through the mapped tables is `pastOf (depsOf st) st.storeOrder` (so, with the
  order check, `reachB` by `inPastD_eq`).
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec Mochi.Impl.Agent

/-! ## `lookupM` on any index file -/

theorem lookupM_eq {xm : Mmap} {ix : List (ChangeId × Nat × Nat)} (hx : xm.model = encIx ix)
    (hf : Fits (ixCells ix)) (hn : (ixCells ix).length < 256 ^ 8) (i : ChangeId) :
    lookupM xm i = (ix.find? (·.1 == i)).map (·.2) := by
  have hne : tabMagic ≠ tabMagicS := by unfold tabMagicS; omega
  have hcnt : xm.u64 8 / 3 = ix.length := by
    unfold Mmap.u64; rw [hx]; unfold encIx; rw [encTM_count _ hn, ixCells_length]; omega
  have hcell : ∀ c (hc : c < (ixCells ix).length), cellM xm c = (ixCells ix)[c] := by
    intro c hc; unfold cellM Mmap.u64; rw [hx]; unfold encIx; exact encTM_cell _ hf hc
  have H : ∀ m (hm : m < ix.length), cellM xm (3 * m) = ix[m].1 ∧
      cellM xm (3 * m + 1) = ix[m].2.1 ∧ cellM xm (3 * m + 2) = ix[m].2.2 := by
    intro m hm
    have hl := ixCells_length ix
    obtain ⟨g1, g2, g3⟩ := ixCells_get ix m hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g1)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g2)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g3)
  unfold lookupM
  simp only [hcnt]
  have hm0 : xm.u64 0 = if strictIdsB ix then tabMagicS else tabMagic := by
    unfold Mmap.u64; rw [hx]; unfold encIx
    split
    · exact encTM_magic _ (by unfold tabMagicS tabMagic; decide) _
    · exact encTM_magic _ (by unfold tabMagic; decide) _
  rw [hm0]
  by_cases hs : strictIdsB ix = true
  · simp only [hs, ↓reduceIte, BEq.rfl]
    exact bsearch_eq (cellM xm) i ix (strictIdsB_sound ix hs) H _ 0 _ (Nat.le_refl _) (by omega)
      (fun k _ hk => absurd hk (Nat.not_lt_zero _)) (fun k hk hk2 => absurd hk (by omega))
  · have hb : (tabMagic == tabMagicS) = false := by simpa using hne
    simp only [hs, Bool.false_eq_true, ↓reduceIte, hb]
    exact scanIx_eq (cellM xm) i ix 0 (by simpa using H)

/-! ## Spans -/

/-- One row per list: its id, where its ids start in the flat table, how many. -/
def spanRows : Nat → List (ChangeId × List ChangeId) → List (ChangeId × Nat × Nat)
  | _, [] => []
  | s, (i, ds) :: L => (i, s, ds.length) :: spanRows (s + ds.length) L

/-- All the lists, end to end. -/
def flatDeps (L : List (ChangeId × List ChangeId)) : List Nat := L.flatMap (·.2)

/-- The first list with id `i`, with where it starts. -/
def findSpan : Nat → List (ChangeId × List ChangeId) → ChangeId → Option (Nat × List ChangeId)
  | _, [], _ => none
  | s, (j, ds) :: L, i => if j == i then some (s, ds) else findSpan (s + ds.length) L i

theorem spanRows_find (i : ChangeId) : ∀ (s : Nat) (L : List (ChangeId × List ChangeId)),
    ((spanRows s L).find? (·.1 == i)).map (·.2) = (findSpan s L i).map (fun p => (p.1, p.2.length))
  | _, [] => rfl
  | s, (j, ds) :: L => by
    simp only [spanRows, findSpan, List.find?_cons]
    cases j == i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact spanRows_find i _ L
    · rfl

theorem findSpan_find (i : ChangeId) : ∀ (s : Nat) (L : List (ChangeId × List ChangeId)),
    (findSpan s L i).map (·.2) = (L.find? (·.1 == i)).map (·.2)
  | _, [] => rfl
  | s, (j, ds) :: L => by
    simp only [findSpan, List.find?_cons]
    cases j == i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact findSpan_find i _ L
    · rfl

theorem findSpan_cells (i : ChangeId) : ∀ (s0 : Nat) (L : List (ChangeId × List ChangeId)) (s : Nat)
    (ds : List ChangeId), findSpan s0 L i = some (s, ds) →
      s0 ≤ s ∧ ∀ j (hj : j < ds.length), (flatDeps L)[s - s0 + j]? = some ds[j]
  | _, [], _, _, h => by cases h
  | s0, (k, ks) :: L, s, ds, h => by
    simp only [findSpan] at h
    split at h
    · cases h
      refine ⟨Nat.le_refl _, fun j hj => ?_⟩
      simp only [flatDeps, List.flatMap_cons, Nat.sub_self, Nat.zero_add]
      rw [List.getElem?_append_left hj]
      exact List.getElem?_eq_getElem hj
    · obtain ⟨h1, h2⟩ := findSpan_cells i _ L s ds h
      refine ⟨by omega, fun j hj => ?_⟩
      have := h2 j hj
      simp only [flatDeps, List.flatMap_cons] at this ⊢
      rw [List.getElem?_append_right (by omega)]
      rw [show s - s0 + j - ks.length = s - (s0 + ks.length) + j by omega]
      exact this

/-! ## Reading the two tables -/

/-- `n` cells from `s`. -/
def readSpan (ex : Mmap) (s n : Nat) : List Nat := (List.range n).map fun j => cellM ex (s + j)

/-- **A change's dependencies**, through the span and dependency tables. -/
def depsAtM (dx ex : Mmap) (i : ChangeId) : List ChangeId :=
  match lookupM dx i with
  | some (s, n) => readSpan ex s n
  | none => []

theorem depsAtM_eq {dx ex : Mmap} {L : List (ChangeId × List ChangeId)}
    (hd : dx.model = encIx (spanRows 0 L)) (he : ex.model = encTM tabMagic (flatDeps L))
    (hfd : Fits (ixCells (spanRows 0 L))) (hnd : (ixCells (spanRows 0 L)).length < 256 ^ 8)
    (hfe : Fits (flatDeps L)) (i : ChangeId) :
    depsAtM dx ex i = ((L.find? (·.1 == i)).map (·.2)).getD [] := by
  unfold depsAtM
  rw [lookupM_eq hd hfd hnd, spanRows_find, ← findSpan_find i 0 L]
  cases hfs : findSpan 0 L i with
  | none => rfl
  | some p =>
    obtain ⟨s, ds⟩ := p
    obtain ⟨-, hc⟩ := findSpan_cells i 0 L s ds hfs
    simp only [Option.map_some, Option.getD_some]
    unfold readSpan
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have h1 := hc j hj2
    rw [Nat.sub_zero] at h1
    have hlt : s + j < (flatDeps L).length := by
      rcases Nat.lt_or_ge (s + j) (flatDeps L).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h1; cases h1
    unfold cellM Mmap.u64
    rw [he, encTM_cell _ hfe hlt]
    exact Option.some_inj.1 ((List.getElem?_eq_getElem hlt).symm.trans h1)

/-! ## Written from the store -/

/-- Each index entry's id and dependencies (its object decoded once, when the
tables are written). -/
def depsList (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) : List (ChangeId × List ChangeId) :=
  ix.filterMap fun e => (objAt ob e.2.1 e.2.2).map fun o => (e.1, o.deps)

theorem depsList_find (ob : ByteArray) (i : ChangeId) : ∀ ix : List (ChangeId × Nat × Nat),
    (∀ e ∈ ix, (objAt ob e.2.1 e.2.2).isSome) →
      (((depsList ob ix).find? (·.1 == i)).map (·.2)).getD [] = depsD ob ix i
  | [], _ => rfl
  | e :: ix, h => by
    have ih := depsList_find ob i ix (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h e List.mem_cons_self)
    unfold depsD changeAt at ih ⊢
    simp only [depsList, List.filterMap_cons, ho, Option.map_some, List.find?_cons] at ih ⊢
    cases e.1 == i
    · simpa using ih
    · simp [ho]

theorem ixWith_decodes (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) :
    ∀ rs : List (Record Cli.Hash), ∀ e ∈ ixWith ob L rs, (objAt ob e.2.1 e.2.2).isSome
  | [], e, he => by cases he
  | r :: rs, e, he => by
    unfold ixWith at he
    simp only [List.filterMap_cons] at he
    have ih := ixWith_decodes ob L rs
    unfold ixWith at ih
    cases r with
    | land c => exact ih e he
    | submit h =>
      simp only at he
      cases hl : L.find? (·.1 == h) with
      | none => rw [hl] at he; exact ih e he
      | some x =>
        rw [hl] at he
        cases ho : objAt ob x.2.1 x.2.2 with
        | none => simp only [Option.bind_some, ho, Option.map_none] at he; exact ih e he
        | some o =>
          simp only [Option.bind_some, ho, Option.map_some] at he
          rcases List.mem_cons.1 he with rfl | he
          · simp [ho]
          · exact ih e he

/-- **The dependencies through the mapped tables are the loaded state's.** -/
theorem depsAtM_load {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st)
    {dx ex : Mmap} (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb)))) :
    depsAtM dx ex = depsOf st := by
  funext i
  rw [depsAtM_eq hd he hfd hnd hfe, depsList_find, depsD_eq h]
  exact ixWith_decodes ob _ _

/-- The store order through the mapped index. -/
def orderM (xm : Mmap) : List ChangeId := (List.range (xm.u64 8 / 3)).map fun k => cellM xm (3 * k)

theorem orderM_eq {xm : Mmap} {ix : List (ChangeId × Nat × Nat)} (hx : xm.model = encIx ix)
    (hf : Fits (ixCells ix)) (hn : (ixCells ix).length < 256 ^ 8) : orderM xm = orderD ix := by
  have hcnt : xm.u64 8 / 3 = ix.length := by
    unfold Mmap.u64; rw [hx]; unfold encIx; rw [encTM_count _ hn, ixCells_length]; omega
  unfold orderM orderD
  rw [hcnt]
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.getElem_map, List.getElem_range]
  have hl := ixCells_length ix
  have hk : k < ix.length := by simpa using hk1
  obtain ⟨g1, -, -⟩ := ixCells_get ix k hk
  unfold cellM Mmap.u64
  rw [hx]; unfold encIx
  rw [encTM_cell _ hf (by omega)]
  exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g1)

/-- **The past of a change through the mapped tables** is the loaded state's. -/
theorem pastM_load {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st)
    {xm dx ex : Mmap} (hx : xm.model = encIx (ixL ob lb)) (hf : Fits (ixCells (ixL ob lb)))
    (hn : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb)))) (a : ChangeId) :
    pastOf (depsAtM dx ex) (orderM xm) a = pastOf (depsOf st) st.storeOrder.toList a := by
  rw [depsAtM_load h hd he hfd hnd hfe, orderM_eq hx hf hn, storeOrder_eqD h]

end Mochi.Disk
