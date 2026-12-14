import Mochi.Impl.Proof.SnapshotMain
import Mochi.Impl.Proof.DiffLines

/-!
# Workspaces: the correctness theorems

The definitions (checkout, the line diff, the snapshot change) are in
`WorkspaceDefs.lean`.

* `diffLines_correct`: the line diff extends a well-formed history to one
  that reads back as the new lines.
* `snapshot_correct`: on a view whose line histories are well-formed,
  applying the snapshot change to the view and checking out gives back
  exactly the workspace. Proved in `Proof/SnapshotMain.lean` from
  `diffLines_correct`.
-/

namespace Mochi.Impl

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-- **Line diff correctness**: on a well-formed history `V` denoting `d`
(with texts `old`), the diff's ops extend `V` to a well-formed history whose
document reads back as `new`. Ids are fresh and the texts are exactly those
of the inserted lines. The base (every op's starting past) may be any list of
the view's ids, in any order. -/
theorem diffLines_correct {V : List Lines.Op} (hV : Lines.Hist V) {d : Lines.Doc}
    (hd : Lines.SpecDenotes V d) {old : List (Lines.OpId × Bytes)} (hold : old.map (·.1) = d)
    (new : List Bytes) {next : Nat} (hfresh : ∀ o ∈ V, o.id < next)
    (base : List Nat) (hbase : ∀ i, i ∈ base ↔ i ∈ V.map (·.id)) :
    let r := diffLines base old new next
    Lines.Hist (V ++ r.1) ∧ next ≤ r.2.2 ∧ (∀ o ∈ r.1, next ≤ o.id ∧ o.id < r.2.2) ∧
      (r.1.map (·.id)).Nodup ∧ (∀ p ∈ r.2.1, next ≤ p.1 ∧ p.1 < r.2.2) ∧
      ∃ d', Lines.SpecDenotes (V ++ r.1) d' ∧ d'.mapM (fun x => (r.2.1 ++ old).lookup x) = some new := by
  intro r
  -- the proposal, checked or empty, is a common subsequence
  have hvp : ∀ (a b : List Bytes) (ps : List (Nat × Nat)), validPairs a b ps = true →
      ps.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2) ∧
        ∀ p ∈ ps, ∃ y, a[p.1]? = some y ∧ b[p.2]? = some y := by
    intro a b ps
    induction ps with
    | nil => simp
    | cons q rest ih =>
      obtain ⟨i, j⟩ := q
      intro h
      simp only [validPairs, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hm, hall⟩, hrest⟩ := h
      obtain ⟨ih₁, ih₂⟩ := ih hrest
      refine ⟨List.pairwise_cons.2 ⟨fun p hp => by simpa using hall p hp, ih₁⟩, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · revert hm
        cases a[i]? <;> cases b[j]? <;> simp <;> exact fun h => h.symm
      · exact ih₂ p hp
  obtain ⟨hP, hM⟩ : let a := old.map (·.2)
      let pairs := if validPairs a new (lcsPairs a new) then lcsPairs a new else []
      pairs.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2) ∧
        ∀ p ∈ pairs, ∃ y, a[p.1]? = some y ∧ new[p.2]? = some y := by
    dsimp only
    split
    · exact hvp _ _ _ ‹_›
    · simp
  dsimp only [r]
  unfold diffLines
  dsimp only at hP hM ⊢
  generalize (if validPairs (old.map (·.2)) new (lcsPairs (old.map (·.2)) new) then
    lcsPairs (old.map (·.2)) new else []) = pairs at hP hM ⊢
  refine DiffProof.diff_generic hV hd hold new hfresh base hbase pairs hP hM
    (keepMap pairs (old.map (·.1)) new.length) rfl _ rfl (delOps _) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) (insOps _) (fun _ _ _ _ => rfl) ?_ ?_ rfl rfl
  · intro j y ys doc past n x h
    simp only [insOps, h]
  · intro j y ys doc past n h
    rw [insOps]
    split
    · exact absurd ‹_› (h _)
    · rw [DiffProof.findSome_id]; rfl

/-- **Snapshot correctness**: checking out the view with the snapshot change
applied gives back the workspace.

A landing does not call `snapshot` on its base's view: it calls `snapshotU`
(`WorkspaceDefs.lean`) on that view patched at the conflicted files the
workspace left untouched, because `snapshot` keeps a live file only while its
lines are clean, so on a conflicted base it would remove each conflicted file
and make it again -- settling the conflict, with whichever side the workspace
holds winning, which only a resolve that names the conflict may do. This
theorem is what `snapshotU_correct` is, on the patched view; where nothing is
patched the two views are one (`snapshotU_eq`) and it is this theorem itself. -/
theorem snapshot_correct {v : View} {next : Nat} (hv : v.OK next) {W : Workspace} (hW : W.WF)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
    ∃ W', checkout (v.apply (snapshot v W cid deps info next rd)) = some W' ∧
      (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup :=
  SnapMain.snapshot_correct_of @diffLines_correct hv hW cid deps info rd

/-- **`snapshotU` correctness**: a landing on a base with conflicted files
reproduces the workspace against the view it read -- the base, with each
conflicted file the workspace left untouched read as the side the workspace
holds. What becomes of those files on the base itself is `snapshotU_untouched`:
nothing, they are left exactly as they are. -/
theorem snapshotU_correct {P : Path → Option RC} {v : View} {next : Nat}
    (hv : (v.patch P).OK next) {W : Workspace} (hW : W.WF) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (rd : List (List String)) :
    ∃ W', checkout ((v.patch P).apply (snapshotU P v W cid deps info next rd)) = some W' ∧
      (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup :=
  snapshot_correct hv hW cid deps info rd

end Mochi.Impl
