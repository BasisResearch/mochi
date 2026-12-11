import Mochi.Forge.LandDiskEq
import Mochi.Forge.HeadDiskM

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

end Mochi.Forge.HeadRun
