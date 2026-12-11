import Mochi.Forge.HeadDiskEq
import Mochi.Disk.TextOwn

/-!
# C16-R-disk S2: `head-disk`'s pass over the live files

`fileStep` keeps its caches sound, and for each live file appends the site's encoded blame
and records whether the site's document is clean.
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site

/-- The site's encoded blame of a live file. -/
def blameS (src : Src) (fp : Nat × List String) : String :=
  Json.encF (Wire.blameJ (Mochi.Impl.Cli.pathStr fp.2, fp.1,
    (blame src fp.1).map (·.map (Mochi.Forge.Api.hunkOut src.text)))) ""

/-- What `head-disk` needs of a loaded state and its reads. -/
structure HeadOK (st : FState) (H : HeadV) (V : DiskV) (mt : ChangeId → Meta) : Prop where
  inv : st.Inv
  ord : ordOK st = true
  disk : DiskOK st V
  get : H.get = V.get
  main : H.main = st.main.toList
  ws : ∀ p, H.ws p = (writersIx st).getD p []
  pb : ∀ a ∈ st.storeOrder.toList, H.pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains
  head : ∀ k ks, st.head.get (k :: ks) = Mochi.Disk.headFold st (k :: ks)
  tree : st.head.get [] = Mochi.Disk.headFold st []
  texts : ∀ x, st.texts[x]? = Mochi.Disk.textOwn (fun c => st.changes[c]?) (Mochi.Disk.ownRows (LogF.objsOf st)) x
  mt : ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → mt c = o.info

section
variable {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt)
include K

theorem hg : ∀ i, H.get i = st.changes[i]? := fun i => by rw [K.get]; exact K.disk.get i

/-- A live file's document through the group cache is the site's. -/
theorem docH_doc {c : CacheS} (hc : CacheOK V c) (f : Nat) :
    (docH H (HeadDisk.getG c.g H.get "f" [toString f]) f (mainW H (fileKey f))).2 =
      (srcWith st (Forge.Thin.storeOfT st)).doc f := by
  have hW := mainW_eq K.inv H K.main K.ws (fileKey f)
  generalize mainW H (fileKey f) = W at hW ⊢
  have hs : HeadDisk.SameAt H.get (HeadDisk.getG c.g H.get "f" [toString f]) ["f", toString f] W :=
    HeadDisk.sameAt_getG (by rw [K.get]; exact hc.1) "f" [toString f] _
  show HeadDisk.docAtB _ H.pb (fileKey f) _ = _
  rw [show fileKey f = ["f", toString f] from rfl, ← HeadDisk.docAtB_congr H.pb hs,
    HeadDisk.docAtB_eq K.inv K.ord (hg K) K.pb (K.head _ _) hW]
  rfl

/-- The environment through the group cache is the one from the store's objects. -/
theorem docH_env {c : CacheS} (hc : CacheOK V c) (f : Nat) :
    (docH H (HeadDisk.getG c.g H.get "f" [toString f]) f (mainW H (fileKey f))).1 =
      HeadDisk.envOfB H.get H.pb (fileKey f) (mainW H (fileKey f)) := by
  generalize mainW H (fileKey f) = W
  have hs : HeadDisk.SameAt H.get (HeadDisk.getG c.g H.get "f" [toString f]) ["f", toString f] W :=
    HeadDisk.sameAt_getG (by rw [K.get]; exact hc.1) "f" [toString f] _
  show HeadDisk.envOfB _ H.pb (fileKey f) _ = _
  rw [show fileKey f = ["f", toString f] from rfl, ← HeadDisk.envOfB_congr H.pb hs]

/-- Texts through a sound cache are the site's. -/
theorem txC_text {c : CacheS} (hc : CacheOK V c) (x : Nat) :
    (txC V c x).map (·.toList) = (srcWith st (Forge.Thin.storeOfT st)).text x := by
  rw [txC_eq hc K.disk.sorted, K.disk.own]
  have hG : V.get = fun i => st.changes[i]? := funext K.disk.get
  rw [hG, ← K.texts]
  rfl

omit K in
theorem fillSteps_ok (cap : Nat) : ∀ (W : List ChangeId) (c : CacheS), CacheOK V c →
    CacheOK V (W.foldl (fillStep V cap) c)
  | [], _, h => h
  | i :: W, c, h => fillSteps_ok cap W _ (fillStep_ok V cap c h i)

omit K in
theorem fillTs_ok : ∀ (l : List ChangeId) (c : CacheS), CacheOK V c → CacheOK V (l.foldl (fillT V) c)
  | [], _, h => h
  | i :: l, c, h => fillTs_ok l _ (fillT_ok V c h i)

/-- **One live file**: the caches stay sound, its blame is the site's, its cleanness the site's. -/
theorem fileStep_ok (cap capT : Nat) (a : FileAcc) (ha : CacheOK V a.c) (fp : Nat × List String) :
    let a' := fileStep H V mt cap capT a fp
    CacheOK V a'.c ∧ a'.blames = a.blames.push (blameS (srcWith st (Forge.Thin.storeOfT st)) fp) ∧
      a'.clean = a.clean.insert fp.1 ((srcWith st (Forge.Thin.storeOfT st)).doc fp.1).isSome := by
  obtain ⟨f, path⟩ := fp
  simp only [fileStep]
  have h1 := fillSteps_ok cap (mainW H (fileKey f)) a.c ha
  generalize List.foldl (fillStep V cap) a.c (mainW H (fileKey f)) = c1 at h1 ⊢
  rw [docH_env K h1 f, docH_doc K h1 f]
  have h2 : CacheOK V (if capT ≤ c1.tn then clearT c1 else c1) := by
    split
    · exact clearT_ok V c1 h1
    · exact h1
  generalize (if capT ≤ c1.tn then clearT c1 else c1) = c2 at h2 ⊢
  have h3 := fillTs_ok (((srcWith st (Forge.Thin.storeOfT st)).doc f |>.getD []).filterMap
    (Mochi.Disk.ownerOfA V.own) |>.eraseDups) c2 h2
  generalize List.foldl (fillT V) c2 _ = c3 at h3 ⊢
  refine ⟨h3, ?_, rfl⟩
  have hmW := mainW_eq K.inv H K.main K.ws (fileKey f)
  rw [blameH_eq K.inv (hg K) H.pb mt K.mt (srcWith st (Forge.Thin.storeOfT st)) rfl rfl _
    (txC_text K h3) f _ hmW _ rfl]
  rfl

omit K in
theorem empty_ok : CacheOK V ⟨{}, {}, 0, {}⟩ :=
  ⟨fun i g h => by simp at h, fun i m h => by simp at h, fun p L t h => by simp at h⟩

/-- **The pass over the live files**: its blames are the site's, and it records each file's
cleanness as the site's. -/
theorem files_fold (cap capT : Nat) : ∀ (fs : List (Nat × List String)) (a : FileAcc), CacheOK V a.c →
    let a' := fs.foldl (fileStep H V mt cap capT) a
    CacheOK V a'.c ∧ a'.blames.toList = a.blames.toList ++ fs.map (blameS (srcWith st (Forge.Thin.storeOfT st))) ∧
      a'.clean = fs.foldl (fun m fp => m.insert fp.1 ((srcWith st (Forge.Thin.storeOfT st)).doc fp.1).isSome) a.clean
  | [], a, h => ⟨h, by simp, rfl⟩
  | fp :: fs, a, h => by
    obtain ⟨h1, h2, h3⟩ := fileStep_ok K cap capT a h fp
    obtain ⟨r1, r2, r3⟩ := files_fold cap capT fs _ h1
    refine ⟨r1, ?_, ?_⟩
    · rw [List.foldl_cons, r2, h2]; simp
    · rw [List.foldl_cons, r3, h3]; rfl

omit K in
theorem clean_getD (d : Nat → Bool) : ∀ (fs : List (Nat × List String)) (m : Std.HashMap Nat Bool) (f : Nat),
    (fs.foldl (fun m fp => m.insert fp.1 (d fp.1)) m).getD f true =
      if f ∈ fs.map (·.1) then d f else m.getD f true
  | [], _, _ => by simp
  | fp :: fs, m, f => by
    rw [List.foldl_cons, clean_getD d fs]
    by_cases h : f ∈ fs.map (·.1)
    · simp [h]
    · simp only [h, ite_false, List.map_cons, List.mem_cons, Std.HashMap.getD_insert]
      by_cases e : fp.1 = f
      · subst e; simp
      · have : (fp.1 == f) = false := by simpa using e
        simp [this, Ne.symm e, h]

/-- The head tree from its writers. -/
def treeH (H : HeadV) : List Tree.Op := HeadTree.treeDB H.get H.pb (mainW H [])

/-- **The live files from the tree key's writers are the site's** (`Repo.files`). -/
theorem files_treeH (src : Src) (hs : src.tree = (st.head.get []).treeOps.toList) (doc : Nat → Option Lines.Doc) :
    Repo.files ⟨[], [], doc, treeH H, fun _ => none⟩ = Repo.files src := by
  rw [HeadTree.files_treeDB K.inv K.ord (hg K) K.pb K.tree (mainW_eq K.inv H K.main K.ws []) src hs]
  rfl

omit K in
/-- `filesOut` and `dirsOut` read the documents only through whether the live files are clean. -/
theorem out_congr (src src' : Src) (hf : Repo.files src = Repo.files src')
    (hd : ∀ f ∈ ((Repo.files src).getD []).map (·.1), (src.doc f).isSome = (src'.doc f).isSome) :
    Mochi.Forge.Api.filesOut src = Mochi.Forge.Api.filesOut src' ∧
      Mochi.Forge.Api.dirsOut src = Mochi.Forge.Api.dirsOut src' := by
  constructor
  · unfold Mochi.Forge.Api.filesOut
    rw [← hf]
    cases h : Repo.files src with
    | none => rfl
    | some fs =>
      simp only [Option.map_some]
      congr 1
      apply List.map_congr_left
      intro ⟨f, p⟩ hm
      rw [hd f (by rw [h]; exact List.mem_map_of_mem hm)]
  · unfold Mochi.Forge.Api.dirsOut Views.entries
    rw [← hf]
    cases h : Repo.files src with
    | none => rfl
    | some fs =>
      simp only [Option.getD_some, Option.map_some]
      apply List.map_congr_left
      intro d _
      congr 2
      apply List.map_congr_left
      intro x _
      unfold Views.entryOf
      split
      · rfl
      · cases hy : fs.find? fun y => y.2 == d ++ [x.1] with
        | none => rfl
        | some y =>
          simp only []
          rw [hd y.1 (by rw [h]; exact List.mem_map_of_mem (List.mem_of_find?_eq_some hy))]

end

end Mochi.Forge.HeadRun
