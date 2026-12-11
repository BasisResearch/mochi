import Mochi.Forge.HeadDiskEq5
import Mochi.Forge.DiffDiskM
import Mochi.Disk.HeadAt

/-!
# C16-R-disk S2: `head-disk`'s reads from the mapped store

The reads `mochi forge head-disk` builds from the store's files (the mapped objects and index,
the deps table, `prep`'s writers and owners, the ancestor bit rows) satisfy `HeadOK` and `InOK`,
so it prints the start of `site --lines`' head line (`headDisk_prefix`). One hypothesis remains:
the head at each line key is the fold of its writers (`HF`: C27-S3's `headFold_eq`).
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site Mochi.Disk

/-- The dependency edges from the store order and each change's deps are the store's. -/
theorem edges_eq {st : FState} (I : st.Inv) :
    st.storeOrder.toList.flatMap (fun i => (depsOf st i).map (i, ·)) = Fold.depEdges (Forge.Thin.storeOfT st) := by
  unfold Fold.depEdges Forge.Thin.storeOfT
  have : ∀ L : List ChangeId, (∀ c ∈ L, c ∈ st.storeOrder.toList) →
      L.flatMap (fun i => (depsOf st i).map (i, ·)) =
        (L.filterMap fun c => st.changes[c]?.map Forge.Thin.expandT).flatMap fun c => c.deps.map (c.id, ·) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons c L ih =>
      rw [List.flatMap_cons, List.filterMap_cons, ih fun d hd => hL d (List.mem_cons_of_mem _ hd)]
      obtain ⟨o, ho⟩ := some_of_order I (hL c (List.mem_cons_self ..))
      rw [ho]
      simp only [Option.map_some, List.flatMap_cons]
      have hid : (Forge.Thin.expandT o).id = c := I.chgId c o ho
      unfold depsOf
      rw [ho, hid]; rfl
  exact this _ fun _ h => h

theorem getD_of_not_key {m : Std.HashMap Path (List ChangeId)} {p : Path} (h : p ∉ m.toList.map (·.1)) :
    m.getD p [] = [] := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases hm : m[p]? with
  | none => rfl
  | some v =>
    exfalso; apply h
    exact List.mem_map.2 ⟨(p, v), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hm, rfl⟩

/-- **`head-disk`'s reads satisfy `HeadOK` and `InOK`.** -/
theorem headOK_mmap {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true)
    (HF : ∀ k ks, st.head.get (k :: ks) = headFold st (k :: ks)) :
    let P := prep ob lb
    let L := orderM xm
    let pos := posMap L
    let H : HeadV := ⟨changeAtMS om xm, L, P.main, fun p => P.W.getD p [],
      pastBits (ancRows (depsAtM dx ex) (fun d => pos[d]?) L) (fun d => pos[d]?), P.own.rows⟩
    let X := headInD (changeAtMS om xm) L (depsAtM dx ex) P.main (P.W.toList.map (·.1))
    HeadOK st H (diskV om xm dx ex P.W P.own.rows) X.mt ∧ InOK st H X := by
  intro P L pos H X
  have D := diskOK hl I ho hx hfx hnx hd he hfd hnd hfe hc
  have hL : L = st.storeOrder.toList := (orderM_eq hx hfx hnx).trans (storeOrder_eqD hl)
  have hdeps : depsAtM dx ex = depsOf st := depsAtM_load hl hd he hfd hnd hfe
  have hk : ordOK st = true := by
    unfold checksOK at hc
    simp only [Bool.and_eq_true] at hc
    have hord := hc.2
    unfold ordOK
    rw [hdeps, orderM_eq hx hfx hnx, storeOrder_eqD hl] at hord
    exact hord
  have hl' : FState.load ob.toList lb.toList = .ok st := by rw [← loadB_eq]; exact hl
  have hg : ∀ i, changeAtMS om xm i = st.changes[i]? := D.get
  have hmain : P.main = st.main.toList := main_eqD hl
  have hX := headInD_ok I hg (depsAtM dx ex) P.main (P.W.toList.map (·.1))
  rw [← hL] at hX
  refine ⟨⟨I, hk, D, rfl, hmain, ?_, ?_, HF, load_tree hl', texts_own hl' I D.mono, hX.2.2⟩,
    ⟨hL, hX.1.trans (by rw [hL]), ?_, ?_, hX.2.1, ?_⟩⟩
  · intro p; exact D.ws p
  · intro a ha
    funext b
    show pastBits _ _ a b = _
    have hnd' : L.Nodup := by rw [hL]; exact I.ordNodup
    have hord' : ∀ j (hj : j < L.length), ∀ d ∈ depsOf st L[j], d ∈ L.take j := by
      have := ordOK_hord hk; simp only [← hL] at this; exact this
    have ha' : a ∈ L := by rw [hL]; exact ha
    show pastBits (ancRows (depsAtM dx ex) (fun d => pos[d]?) L) (fun d => pos[d]?) a b = _
    rw [hdeps, pastBits_eq hnd' hord' (fun d k => posMap_spec hnd' d k) ha' b, hL]
  · show L.flatMap (fun i => (depsAtM dx ex i).map (i, ·)) = _
    rw [hdeps, hL, edges_eq I]
  · intro i
    show (Std.HashSet.ofList P.main).contains i = _
    rw [hmain, Std.HashSet.contains_ofList]
    simp
  · intro p hp
    exact getD_of_not_key hp

/-- **What `mochi forge head-disk` prints starts `site --lines`' head line** (the line
`siteLinesG_eq` prints first, for any rows and flags): the bundle, the history and the emptied
diffs, from the store's files with the checks it makes passing. -/
theorem headDisk_prefix {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true)
    (HF : ∀ k ks, st.head.get (k :: ks) = headFold st (k :: ks))
    (cap capT : Nat) (h : DiffL → DiffL) (fl : Option (List (ChangeId × List Flag))) :
    let P := prep ob lb
    let L := orderM xm
    let pos := posMap L
    let H : HeadV := ⟨changeAtMS om xm, L, P.main, fun p => P.W.getD p [],
      pastBits (ancRows (depsAtM dx ex) (fun d => pos[d]?) L) (fun d => pos[d]?), P.own.rows⟩
    let X := headInD (changeAtMS om xm) L (depsAtM dx ex) P.main (P.W.toList.map (·.1))
    ∃ rest, lineS (setDiffs [] (siteJTH h st fl)) =
      headStrD H (diskV om xm dx ex P.W P.own.rows) X cap capT ++ rest := by
  intro P L pos H X
  obtain ⟨K, J⟩ := headOK_mmap hl I ho hx hfx hnx hd he hfd hnd hfe hc HF
  exact headStrD_prefix K J cap capT h fl

end Mochi.Forge.HeadRun
