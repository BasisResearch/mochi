import Mochi.Remote.Histories

/-!
# The bundle from the read indexes (C27-R)

`bundle` (the change list, files, conflicts, every live file's blame and every directory's entries)
built the whole thin store and its owner index and flattened every file (Cove: refused at 30 s).
`bundleG` reads the change rows from `Rix`, files, conflicts and directories from `Flat`
(`filesOutFl_eq`, `dirsG_eq`), and each file's blame from its key's grouped writers (`BixG`),
grouping lines by the compact change (`groupO_eq`: `Repo.group` of the expanded changes) so no change
is expanded per line (`blameG_eq`). `bundleG_eq`: it is `answer`'s bundle; `readBd_eq`: the reply is
`renderB` of `planOn`'s.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

/-- `Repo.group`, by the compact change. -/
def groupO : List (Lines.OpId × CObj) → List Repo.Hunk
  | [] => []
  | (x, o) :: rest =>
    match groupO rest with
    | h :: hs => if h.change == o.id then { h with lines := x :: h.lines } :: hs
      else ⟨o.id, o.info.agent, o.info.intent, [x]⟩ :: h :: hs
    | [] => [⟨o.id, o.info.agent, o.info.intent, [x]⟩]

theorem groupO_eq : ∀ l : List (Lines.OpId × CObj),
    groupO l = Repo.group (l.map fun p => (p.1, Thin.expandT p.2))
  | [] => rfl
  | (x, o) :: rest => by
    simp only [groupO, List.map_cons, Repo.group, groupO_eq rest]
    rfl

/-- A live file's blame from its key's grouped writers. -/
def blameG (fl : Flat) (bg : BixG) (f : Nat) : Option (List Repo.Hunk) := do
  let d ← fl.docs.getD f none
  let O := ownerAtG (writersG bg (fileKey f)) (fileKey f)
  let owned ← d.mapM fun x => O[x]?.map (x, ·)
  pure (groupO owned)

theorem blameG_eq (st : FState) {fs : List (Tree.Inode × List String)} (hfs : Repo.files (srcH st) = some fs)
    {f : Nat} (hf : f ∈ fs.map (·.1)) :
    blameG (Flat.of st) (BixG.of st) f = Repo.blame (Thin.srcOfT st) f := by
  rw [← blameF_eq, ← blameB_eq]
  unfold blameG blameB Forge.Fast.blameIx
  rw [docs_live st hfs hf, writersG_of, ownerAtG_eq]
  show _ = (srcH st).doc f >>= _
  cases (srcH st).doc f with
  | none => rfl
  | some d =>
    simp only [bind, Option.bind]
    have hx : ∀ x : Nat, (List.foldl Forge.Fast.addOwner ∅ (landedWritersB (Bix.of st) (fileKey f)))[(fileKey f, x)]?.map
        (x, ·) = ((ownerAtC (writersC (Bix.of st) (fileKey f)) (fileKey f))[x]?.map (x, ·)).map
          (fun p => (p.1, Thin.expandT p.2)) := by
      intro x
      rw [← ownerAt_eq, ← writersC_map, ← ownerAtC_eq, Option.map_map, Option.map_map]
      rfl
    rw [HeadCk.mapM_congr' d (fun x _ => hx x), HeadCk.mapM_map_opt]
    cases d.mapM (fun (x : Nat) => (ownerAtC (writersC (Bix.of st) (fileKey f)) (fileKey f))[x]?.map (x, ·)) with
    | none => rfl
    | some owned => simp only [Option.map_some, groupO_eq]

def hunkOutF (st : FState) (h : Repo.Hunk) : HunkOut :=
  ⟨h.change, h.agent, h.intent, h.lines.map fun x => ⟨x, lineTextF st x⟩⟩

theorem hunkOutF_eq (st : FState) (h : Repo.Hunk) : hunkOutF st h = hunkOut (srcH st).text h := by
  unfold hunkOutF hunkOut
  simp only [lineTextF_eq]
  rfl

def blamesG (st : FState) (fl : Flat) (bg : BixG) : List (String × Nat × Option (List HunkOut)) :=
  (fl.fs.getD []).map fun (f, p) => (pathStr p, f, (blameG fl bg f).map (·.map (hunkOutF st)))

theorem blamesG_eq (st : FState) : blamesG st (Flat.of st) (BixG.of st) = blamesOut (Thin.srcOfT st) := by
  unfold blamesG blamesOut
  rw [fs_of, files_srcOfT]
  cases hfs : Repo.files (srcH st) with
  | none => rfl
  | some fs =>
    simp only [Option.getD_some]
    apply List.map_congr_left
    intro x hx
    obtain ⟨f, p⟩ := x
    have hf : f ∈ fs.map (·.1) := List.mem_map.2 ⟨(f, p), hx, rfl⟩
    have e : hunkOutF st = hunkOut (srcH st).text := funext (hunkOutF_eq st)
    simp only [blameG_eq st hfs hf, e]
    rfl

def filesOutFl (fl : Flat) : Option (List FileInfo) :=
  fl.fs.map fun fs => fs.map fun (f, p) => ⟨f, p, (fl.docs.getD f none).isSome⟩

theorem filesOutFl_eq (st : FState) : filesOutFl (Flat.of st) = filesOut (Thin.srcOfT st) := by
  have h := filesFl_eq st
  unfold filesFl answer at h
  exact Answer.files.inj h

def dirsG (fl : Flat) : List (String × Option (List Views.Entry)) :=
  (Views.dirPaths (fl.fs.getD [])).map fun p => (pathStr p, entriesFl fl p)

theorem dirsG_eq (st : FState) : dirsG (Flat.of st) = dirsOut (Thin.srcOfT st) := by
  unfold dirsG dirsOut
  simp only [entriesFl_eq, fs_of]
  rfl

def bundleG (st : FState) (fl : Flat) (bg : BixG) (ix : Rix) : Answer :=
  .bundle ix.rows (filesOutFl fl) fl.conflicts (blamesG st fl bg) (dirsG fl)

theorem bundleG_eq (st : FState) :
    bundleG st (Flat.of st) (BixG.of st) (Rix.of st) = answer (Thin.srcOfT st) .bundle := by
  have hc : (Flat.of st).conflicts = (conflictsF st).map fun f => (f, pathOf (srcH st) f) := by
    rw [← conflictsFl_eq]; rfl
  unfold bundleG
  rw [filesOutFl_eq, blamesG_eq, dirsG_eq, hc, conflictsF_eq]
  show Answer.bundle (changesF st) _ _ _ _ = _
  rw [changesF_eq]
  rfl

def usesBd : Req → Bool
  | .forge .bundle => true
  | _ => false

def readBd (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bg : BixG) (ix : Rix) : ByteArray :=
  match req, S.st with
  | .forge .bundle, .ok st => sayB rt (encode (bundleG st fl bg ix) ++ "\n").toUTF8
  | _, _ => renderB rt (planOn now req S).reply

/-- **`readBd` is the reply `planOn` gives, rendered by `renderB`.** -/
theorem readBd_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) (bg : BixG) (ix : Rix)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) (hg : ∀ st, S.st = .ok st → bg = BixG.of st)
    (hi : ∀ st, S.st = .ok st → ix = Rix.of st) :
    readBd now rt req S fl bg ix = renderB rt (planOn now req S).reply := by
  unfold readBd
  split
  · rename_i st hst
    rw [h st hst, hg st hst, hi st hst, sayB_eq, bundleG_eq, Thin.answer_srcOfT]
    simp only [planOn, forgeOn, hst, serveB, serveR, storeFree, Bool.false_eq_true, ite_false,
      Fast.serveSt_eq, say]
  · rfl

end Mochi.Remote.Flat
