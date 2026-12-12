import Mochi.Forge.LandDiskEq
import Mochi.Forge.HeadDiskM
import Mochi.Forge.DiffDiskB

/-!
# C16-R-disk S4: `site-disk`'s head line from the mapped store

What `mochi forge site-disk [--no-flags] --lines` prints first is `site [--no-flags] --lines`'
first line (`siteDisk_head`), whenever it prints: it refuses a store with a conflicted live file
and, without `--no-flags`, a store with no kept flags table of its own. The lines after it are
`diffs-disk`'s (`Forge.Site.diffsM_eq`), with the paths from the same head tree.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site Mochi.Disk

/-- The live files' paths from the head tree are the site's. -/
theorem pm_treeH {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt) :
    ((TreeK.flatten ⟨treeH H⟩).map (liveFiles (treeH H))).map pathMap =
      (files (srcWith st (Forge.Thin.storeOfT st))).map pathMap := by
  congr 1
  rw [← files_treeH K (srcWith st (Forge.Thin.storeOfT st)) rfl (fun _ => none)]
  unfold Repo.files
  cases TreeK.flatten ⟨treeH H⟩ <;> rfl

/-- **`site-disk`'s head line is `site --lines`' first line**, from the store's files with the
checks it makes passing, the flags from the kept table as `flagsK` reads it. -/
theorem siteDisk_head {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true)
    (HF : ∀ k ks, st.head.get (k :: ks) = headFold st (k :: ks))
    (cap capT : Nat) (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String)
    (hflags : (tabForM lb.toList (prep ob lb).main kept).isSome ∨ noFlags = true) (s : String) :
    let P := prep ob lb
    let L := orderM xm
    let pos := posMap L
    let H : HeadV := ⟨changeAtMS om xm, L, P.main, fun p => P.W.getD p [],
      pastBits (ancRows (depsAtM dx ex) (fun d => pos[d]?) L) (fun d => pos[d]?), P.own.rows⟩
    let X := headInD (changeAtMS om xm) L (depsAtM dx ex) P.main (P.W.toList.map (·.1))
    let T := HeadTree.treeDB H.get H.pb (mainW H [])
    let pm := ((TreeK.flatten ⟨T⟩).map (liveFiles T)).map pathMap
    let fl := (tabForM lb.toList P.main kept).map (landT P.main)
    headAll H (diskV om xm dx ex P.W P.own.rows) X cap capT (tlD H T pm fl) = some s →
      s = lineS (setDiffs [] (siteJTH h st (flagsK noFlags lb.toList st kept))) := by
  intro P L pos H X T pm fl hs
  obtain ⟨K, JI⟩ := headOK_mmap hl I ho hx hfx hnx hd he hfd hnd hfe hc HF
  have hm : P.main = mainOf st := main_eqD hl
  have hfl : fl = flagsK noFlags lb.toList st kept := by
    show (tabForM lb.toList P.main kept).map (landT P.main) = _
    unfold flagsK
    rw [tabFor_M, ← hm]
    cases ht : tabForM lb.toList P.main kept with
    | some rows => rfl
    | none =>
      rw [ht] at hflags
      simp only [Option.isSome_none, Bool.false_eq_true, false_or] at hflags
      simp [hflags]
  have htl : tlD H T pm fl = tlSpec st (flagsK noFlags lb.toList st kept) := by
    rw [← hfl]
    exact tlD_eq K JI.ord pm (pm_treeH K) fl
  rw [htl] at hs
  exact headAll_line K JI cap capT h _ s hs

/-- **`site-disk`'s diff lines are the site's**: the pass with the past as the ancestor bits
with each page's change decoded once (`diffsDCP`) is `diffsDC` (`diffsDCP_eq`, `diffsDCB_eq`), whose pages
are the site's (`diffsMC_eq`). -/
theorem siteDisk_diffs {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    {om xm dx ex : Mmap} (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb))
    (hfx : Fits (ixCells (ixL ob lb))) (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8)
    (hd : dx.model = encIx (spanRows 0 (depsList ob (ixL ob lb))))
    (he : ex.model = encTM tabMagic (flatDeps (depsList ob (ixL ob lb))))
    (hfd : Fits (ixCells (spanRows 0 (depsList ob (ixL ob lb)))))
    (hnd : (ixCells (spanRows 0 (depsList ob (ixL ob lb)))).length < 256 ^ 8)
    (hfe : Fits (flatDeps (depsList ob (ixL ob lb))))
    (hc : checksOK (prep ob lb) xm dx ex = true)
    (fl : Option (List (ChangeId × List Flag))) (pm : Option (Std.HashMap Nat (List String)))
    (hpm : pm = (files (srcWith st (Forge.Thin.storeOfT st))).map pathMap) (cap capT capP : Nat) :
    let L := orderM xm
    let pos := posMap L
    let pb := pastBits (ancRows (depsAtM dx ex) (fun d => pos[d]?) L) (fun d => pos[d]?)
    diffsDCP (diskV om xm dx ex (prep ob lb).W (prep ob lb).own.rows) pb pm cap capT capP L
        (Std.HashSet.ofList (prep ob lb).main).contains =
      diffsOf (siteJTH (hunkRows 3) st fl) := by
  intro L pos pb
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
  have hpb : ∀ i o, (diskV om xm dx ex (prep ob lb).W (prep ob lb).own.rows).get i = some o →
      pb o.id = ((diskV om xm dx ex (prep ob lb).W (prep ob lb).own.rows).past o.id).contains := by
    intro i o hg
    have hgi : st.changes[i]? = some o := by rw [← D.get i]; exact hg
    have hid : o.id = i := I.chgId i o hgi
    have hiL : i ∈ L := by
      rw [hL]; exact (I.ordMem i).2 (by simp [Std.HashMap.contains_eq_isSome_getElem?, hgi])
    rw [hid]
    funext b
    have hnd' : L.Nodup := by rw [hL]; exact I.ordNodup
    have hord' : ∀ j (hj : j < L.length), ∀ d ∈ depsAtM dx ex L[j], d ∈ L.take j := by
      have := ordOK_hord hk; rw [hdeps]; simp only [← hL] at this; exact this
    show pastBits _ _ i b = (pastOf (depsAtM dx ex) (orderM xm) i).contains b
    exact pastBits_eq hnd' hord' (fun d k => posMap_spec hnd' d k) hiL b
  rw [diffsDCP_eq _ D.sorted pb hpb, diffsDCB_eq _ pb hpb]
  exact diffsMC_eq hl I ho hx hfx hnx hd he hfd hnd hfe hc fl pm hpm cap capT capP

end Mochi.Forge.HeadRun
