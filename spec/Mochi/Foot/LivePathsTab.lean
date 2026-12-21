import Mochi.Foot.FlatStore

/-!
# The live paths of a change, without reading any file's bytes (C31-R-tree-gate-early)

`readFilesTab` answers "the live files of change `i`, with their texts". The early tree
check needs only their PATHS, and asking the other reader for them cost **2,926 MB of
parent growth** in the first measurement of the hoist -- it fetched 4,200 files' contents
so that their paths could be compared. That is the wrong number for a check whose whole
purpose is to avoid paying for work.

`livePathsTab` is exactly `readFilesTab`'s prefix: the same tree flatten, the same
`liveFiles`, the same `.mochi` filter, and then it stops, where the other goes on to call
`fileTextsTab` once per file.

`livePathsTab_mem` is the safety property that matters: a path is in this list exactly
when it is in what `readFilesTab` would have reported. Equality of the LISTS is not
claimed and is not true -- `readFilesTab` finishes with `mkWorkspaceB`, which sorts by
path string, while this keeps the tree's order. Membership is what the check consumes, so
membership is what is proved.
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.TreeK Mochi.Impl.Agent Mochi.Tree

/-- The live file entries `readFilesTab` works from: the same tree flatten, the same
`liveFiles`, the same `.mochi` filter. Named so the two readers can be compared without
unfolding either one's `let`s. -/
def liveEntriesTab (R : Rd) (i : ChangeId) : Option (List (Nat × List String)) :=
  match TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ with
  | none => none
  | some t => some (((liveFiles (readSnap R i treePath).treeOps.toList t)).filter
      fun (_, p) => !p.contains ".mochi")

/-- `readFilesTab`'s live-file paths, with no text read at all. -/
def livePathsTab (R : Rd) (i : ChangeId) : Option (List (List String)) :=
  (liveEntriesTab R i).map (·.map (·.2))

/-- `Option.mapM` keeps the first component of each pair it builds, in order. -/
theorem mapM_map_fst {α β γ δ : Type} (g : α → Option β) (h : α → γ) (k : β → δ) :
    ∀ (l : List α) (ys : List (γ × δ)),
      (l.mapM fun x => (g x).map fun b => (h x, k b)) = some ys → ys.map (·.1) = l.map h
  | [], ys, hy => by
      simp only [List.mapM_nil, Option.some.injEq] at hy
      cases hy; rfl
  | x :: l, ys, hy => by
      simp only [List.mapM_cons] at hy
      cases hg : g x with
      | none => rw [hg] at hy; simp at hy
      | some b =>
        cases hm : (l.mapM fun z => (g z).map fun c => (h z, k c)) with
        | none => rw [hg, hm] at hy; simp at hy
        | some zs =>
          rw [hg, hm] at hy
          simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hy
          cases hy
          simp only [List.map_cons, mapM_map_fst g h k l zs hm]

/-- **A path is live here exactly when `readFilesTab` reports it.** Equality of the LISTS
is neither claimed nor true: `readFilesTab` finishes with `mkWorkspaceB`, which sorts by
path string, while this keeps the tree's order. Membership is what the check consumes. -/
theorem livePathsTab_mem {tab : Option TabI} {R : Rd} {i : ChangeId} {W : WorkspaceB}
    (h : readFilesTab tab R i = some W) {q : List String} :
    (∃ ps, livePathsTab R i = some ps ∧ q ∈ ps) ↔ q ∈ W.map (·.1) := by
  simp only [readFilesTab] at h
  simp only [livePathsTab, liveEntriesTab]
  split at h
  · cases h
  · next t hf =>
    rw [hf]
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, hW⟩ := h
    subst hW
    have hp := mapM_map_fst
      (fun x : Nat × List String => Direct.fileTextsTab tab R i x.1)
      (fun x : Nat × List String => x.2) joinBA _ ys hys
    simp only [Option.map_some, Option.some.injEq, exists_eq_left', mkWorkspaceB]
    rw [← hp]
    constructor
    · intro hq
      obtain ⟨y, hy, hyq⟩ := List.mem_map.1 hq
      exact List.mem_map.2 ⟨y, (List.mem_mergeSort).2 hy, hyq⟩
    · intro hq
      obtain ⟨y, hy, hyq⟩ := List.mem_map.1 hq
      exact List.mem_map.2 ⟨y, (List.mem_mergeSort).1 hy, hyq⟩

#print axioms mapM_map_fst
#print axioms livePathsTab_mem
end Mochi.Foot
