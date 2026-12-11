import Mochi.Forge.HeadDiskM
import Mochi.Remote.HistoriesP

/-!
# C16-R-disk S3: every path's full history from the store's files

`mochi forge histories-path-disk` prints `histories-path`'s answer (`Views.historiesP`) from
`head-disk`'s reads: the change rows (`changesD`), the head tree from its writers (`treeDB`,
whose ops are the head's with pasts cut, which `filesEver` never reads) and its live files.
`histPD_eq`: it is `HistoriesPR.text`'s answer.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site Mochi.Disk

/-- `histories-path`'s answer from the reads. -/
def histPD (H : HeadV) (X : HeadIn) : String :=
  let chs := changesD H.get H.ord X.merges X.E X.mainS
  let T := HeadTree.treeDB H.get H.pb (mainW H [])
  let fs := ((TreeK.flatten ⟨T⟩).map (liveFiles T)).getD []
  Wire.encode (.histories (Remote.Flat.historiesPIx ⟨0, 0, chs, fs, .empty⟩ T)) ++ "\n"

theorem placeOp_cut (R : Std.HashMap Nat (List Nat)) (o : Tree.Op) :
    Views.placeOp (HeadTree.cut R o) = Views.placeOp o := rfl

theorem everPaths_cut (R : Std.HashMap Nat (List Nat)) (ops : List Tree.Op) :
    ∀ n p, Views.everPaths (ops.map (HeadTree.cut R)) n p = Views.everPaths ops n p
  | _, .root => by simp [Views.everPaths]
  | 0, .inode _ => by simp [Views.everPaths]
  | n + 1, .inode d => by
    simp only [Views.everPaths, List.filterMap_map, Function.comp_def, placeOp_cut]
    congr 1; funext x
    rw [everPaths_cut R ops n x.1]

theorem filesEver_cut (R : Std.HashMap Nat (List Nat)) (ops : List Tree.Op) :
    Views.filesEver (ops.map (HeadTree.cut R)) = Views.filesEver ops := by
  unfold Views.filesEver
  simp only [List.filterMap_map, Function.comp_def, List.length_map, everPaths_cut]
  rfl

/-- **`histories-path-disk` prints `histories-path`'s answer** (`HistoriesPR.text_eq`:
`Views.historiesP`), from the store's reads. -/
theorem histPD_eq {st : FState} {H : HeadV} {V : DiskV} {X : HeadIn} (K : HeadOK st H V X.mt)
    (J : InOK st H X) : histPD H X = Wire.encode (.histories (Views.historiesP (Thin.srcOfT st))) ++ "\n" := by
  have hsrc : Thin.srcOfT st = srcWith st (Forge.Thin.storeOfT st) := rfl
  rw [hsrc]
  have hT : (TreeK.flatten ⟨treeH H⟩).map (liveFiles (treeH H)) = Repo.files (srcWith st (Forge.Thin.storeOfT st)) := by
    rw [← files_treeH K (srcWith st (Forge.Thin.storeOfT st)) rfl (fun _ => none)]
    unfold Repo.files
    cases TreeK.flatten ⟨treeH H⟩ <;> rfl
  have hops : Views.filesEver (treeH H) = Views.filesEver (srcWith st (Forge.Thin.storeOfT st)).tree := by
    unfold treeH
    rw [HeadTree.treeDB_eq K.inv (hg K) H.pb K.tree (mainW_eq K.inv H K.main K.ws []), filesEver_cut]
    rfl
  unfold histPD
  simp only []
  rw [show HeadTree.treeDB H.get H.pb (mainW H []) = treeH H from rfl, hT]
  rw [J.ord, J.merges, J.E, changesD_eq K.inv (hg K) X.mainS J.mainS _ rfl (srcWith st (Forge.Thin.storeOfT st)) rfl rfl]
  congr 3
  unfold Remote.Flat.historiesPIx Views.historiesP Views.allPaths Views.historyP
  simp only [Remote.Flat.historyPK_eq, Views.filesEverM_eq, hops]

/-- **`histories-path-disk` from the mapped store** prints `histories-path`'s answer. -/
theorem histDisk_eq {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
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
    histPD H X = Wire.encode (.histories (Views.historiesP (Thin.srcOfT st))) ++ "\n" := by
  intro P L pos H X
  obtain ⟨K, J⟩ := headOK_mmap hl I ho hx hfx hnx hd he hfd hnd hfe hc HF
  exact histPD_eq K J

end Mochi.Forge.HeadRun
