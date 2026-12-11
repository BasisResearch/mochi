import Mochi.Forge.HeadDiskEq3

/-!
# C16-R-disk S2: `head-disk`'s string from the site's parts

`headStrD` (what `mochi forge head-disk` prints) is `headSpec`: the same string built from the
site's source `srcWith st (storeOfT st)`'s own answers.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site

/-- The head line up to its diffs, from the site's parts. -/
def headSpec (st : FState) : String :=
  let src := srcWith st (Forge.Thin.storeOfT st)
  let fs := (Repo.files src).getD []
  let hist := fs.map fun (f, p) => Json.J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOf (Forge.Thin.storeOfT st) (mainOf st) f).map .num))]
  "{\"bundle\":{\"changes\":" ++ Json.encF (.arr ((Repo.changes src).map Wire.changeJ)) "" ++
    ",\"files\":" ++ Json.encF (Wire.optJ (fun fs => .arr (fs.map Wire.fileJ)) (Mochi.Forge.Api.filesOut src)) "" ++
    ",\"conflicts\":" ++ Json.encF (.arr ((Mochi.Forge.Api.conflictsOut src).map Wire.conflictJ)) "" ++
    ",\"blames\":[" ++ ",".intercalate (fs.map (blameS src)) ++ "]" ++
    ",\"dirs\":" ++ Json.encF (.arr ((Mochi.Forge.Api.dirsOut src).map Wire.dirJ)) "" ++
    "},\"history\":" ++ Json.encF (.arr hist) "" ++ ",\"diffs\":[],"

/-- What `head-disk`'s other inputs must be. -/
structure InOK (st : FState) (H : HeadV) (X : HeadIn) : Prop where
  ord : H.ord = st.storeOrder.toList
  merges : X.merges = mergesD H.get st.storeOrder.toList
  E : X.E = Fold.depEdges (Forge.Thin.storeOfT st)
  mainS : ∀ i, X.mainS.contains i = decide (i ∈ st.main.toList)
  nid : X.nid = BuiltBase.nidOf (Forge.Thin.storeOfT st)
  wkeys : ∀ p, p ∉ X.wkeys → H.ws p = []

theorem headStrD_eq {st : FState} {H : HeadV} {V : DiskV} {X : HeadIn} (K : HeadOK st H V X.mt)
    (J : InOK st H X) (cap capT : Nat) : headStrD H V X cap capT = headSpec st := by
  have hT : (TreeK.flatten ⟨treeH H⟩).map (liveFiles (treeH H)) = Repo.files (srcWith st (Forge.Thin.storeOfT st)) := by
    rw [← files_treeH K (srcWith st (Forge.Thin.storeOfT st)) rfl (fun _ => none)]
    unfold Repo.files
    cases TreeK.flatten ⟨treeH H⟩ <;> rfl
  obtain ⟨_, hbl, hcl⟩ := files_fold K cap capT ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD [])
    ⟨⟨{}, {}, 0, {}⟩, {}, #[]⟩ empty_ok
  dsimp only at hbl hcl
  unfold headStrD headSpec
  simp only []
  rw [show HeadTree.treeDB H.get H.pb (mainW H []) = treeH H from rfl, hT]
  generalize List.foldl (fileStep H V X.mt cap capT) ⟨⟨{}, {}, 0, {}⟩, {}, #[]⟩
    ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []) = A at hbl hcl ⊢
  have hbl' : A.blames.toList = ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []).map
      (blameS (srcWith st (Forge.Thin.storeOfT st))) := by rw [hbl]; simp
  obtain ⟨hfo, hdo⟩ := out_congr
    ⟨[], [], fun f => if A.clean.getD f true then some [] else none, treeH H, fun _ => none⟩
    (srcWith st (Forge.Thin.storeOfT st)) (files_treeH K _ rfl _) (by
      intro f hf
      rw [files_treeH K (srcWith st (Forge.Thin.storeOfT st)) rfl] at hf
      show (if A.clean.getD f true then some ([] : Lines.Doc) else none).isSome = _
      rw [hcl, clean_getD (fun f => ((srcWith st (Forge.Thin.storeOfT st)).doc f).isSome)]
      simp only [hf, ite_true]
      cases (srcWith st (Forge.Thin.storeOfT st)).doc f <;> rfl)
  rw [hfo, hdo, hbl', hcl, confD_eq K X J.nid J.wkeys]
  rw [J.ord, J.merges, J.E, changesD_eq K.inv (hg K) X.mainS J.mainS _ rfl (srcWith st (Forge.Thin.storeOfT st)) rfl rfl]
  have hh : ∀ f, mainW H (fileKey f) = historyOf (Forge.Thin.storeOfT st) (mainOf st) f :=
    history_eq K.inv H K.main K.ws
  simp only [hh]

end Mochi.Forge.HeadRun
