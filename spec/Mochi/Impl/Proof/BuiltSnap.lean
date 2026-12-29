import Mochi.Impl.Workspace

/-!
# What a snapshot change contains, for the store invariant

From the phases of `snapshot` (`SnapshotMain.phases`): on a well-formed view,
the snapshot change's line ops at every key have fresh, distinct ids; the ops
at a file key extend the view's ops at that key to a well-formed history; and
a file key `fileKey f` is written only for an old inode (`f < next`) or one
made by a tree op of the same change.
-/

namespace Mochi.Impl

/-- The line ops of a change at a key (none at the tree key). -/
def lopsAt (c : Change repoRegistry) : Path → List Lines.Op
  | [] => []
  | k :: ks => c.opsAt (k :: ks)

/-- The tree ops of a change. -/
def topsAt (c : Change repoRegistry) : List Tree.Op := c.opsAt []

namespace BuiltSnap

open Mochi.Tree Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapList Mochi.Impl.SnapTree
  Mochi.Impl.SnapBuild Mochi.Impl.SnapMain

theorem snapshot_facts {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
    let c := (snapshot v W cid deps info next rd).change
    (∀ k ks, ∀ x ∈ (c.opsAt (k :: ks) : List Lines.Op), next ≤ x.id) ∧
    (∀ k ks, ((c.opsAt (k :: ks) : List Lines.Op).map (·.id)).Nodup) ∧
    (∀ f, ∀ x ∈ lopsAt c (fileKey f), f < next ∨ ∃ q ∈ topsAt c, q.id = f) ∧
    (∀ f, Lines.Hist ((v.get (fileKey f)).asLines.ops ++ lopsAt c (fileKey f))) := by
  intro c
  have hd : DiffCorrect := @diffLines_correct
  obtain ⟨R, MX, L2, Lk, hB, hR, hP2, hM, hP3⟩ := phases hd hv hW
  have hT : TreeOps v next W R MX :=
    ⟨fun q hq => (hB.tn_ids q hq).1, hB.tn_nodup, hB.tn_past, hB.tn_saw, hR, hP2.shape, hM⟩
  have hL := L_nodup hv hT hP2 hP3
  have hb := chain_bounds hd hv hB.chain (Nat.le_refl _) hB.valid
  have hc : c = ⟨cid, deps, (sB3 v W next).edits, readKeys (sTops v) rd, info⟩ := by
    show (snapshot v W cid deps info next rd).change = _
    rw [snapshot_eq]
  have hlines : ∀ k ks, (c.opsAt (k :: ks) : List Lines.Op) =
      (L2 ++ Lk).flatMap (fun e => if fileKey e.1 = k :: ks then (D v e).1 else []) := by
    intro k ks
    rw [hc]
    exact hB.lines k ks
  have htree : (c.opsAt [] : List Tree.Op) = R ++ MX.map (·.2) := by
    rw [hc]; exact hB.tree
  -- the single diff at a key, if any
  have hsingle : ∀ k ks, (∃ e ∈ L2 ++ Lk, fileKey e.1 = k :: ks ∧
      (c.opsAt (k :: ks) : List Lines.Op) = (D v e).1) ∨ (c.opsAt (k :: ks) : List Lines.Op) = [] := by
    intro k ks
    by_cases hex : ∃ e ∈ L2 ++ Lk, fileKey e.1 = k :: ks
    · obtain ⟨e, he, hek⟩ := hex
      refine .inl ⟨e, he, hek, ?_⟩
      have hs := flatMap_single (fun e' => (D v e').1) hL he
      rw [hek] at hs
      rw [hlines]; exact hs
    · refine .inr ?_
      rw [hlines, List.flatMap_eq_nil_iff.2 fun e he => ite_eq_right fun hek => hex ⟨e, he, hek⟩]
      rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k ks x hx
    rw [hlines] at hx
    obtain ⟨e, he, ho⟩ := List.mem_flatMap.1 hx
    split at ho
    · have h2 := ((diff_facts hd hv (hB.valid e he) (hb.2 e he).1).2.2.1 x ho).1
      exact Nat.le_trans (hb.2 e he).1 h2
    · exact absurd ho List.not_mem_nil
  · intro k ks
    rcases hsingle k ks with ⟨e, he, _, hs⟩ | hs
    · rw [hs]; exact (diff_facts hd hv (hB.valid e he) (hb.2 e he).1).2.2.2.1
    · rw [hs]; exact List.nodup_nil
  · intro f x hx
    rcases hsingle "f" [toString f] with ⟨e, he, hek, hs⟩ | hs
    · have hef : e.1 = f := fileKey_inj hek
      rcases List.mem_append.1 he with he | he
      · right
        have hm : e.1 ∈ L2.map (·.1) := List.mem_map_of_mem he
        rw [hP2.lmap] at hm
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 hm
        refine ⟨y.2, ?_, hye.trans hef⟩
        show y.2 ∈ (c.opsAt [] : List Tree.Op)
        rw [htree]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.1 hy).1)
      · left
        obtain ⟨k, hk, hke, _⟩ := hP3.lent e he
        rw [← hef, hke]
        exact sLive_lt hv (mem_sKept.1 hk).1
    · exact absurd (show x ∈ (c.opsAt ("f" :: [toString f]) : List Lines.Op) from hx) (by
        rw [hs]; exact List.not_mem_nil)
  · intro f
    rcases hsingle "f" [toString f] with ⟨e, he, hek, hs⟩ | hs
    · have hef : e.1 = f := fileKey_inj hek
      have hs' : lopsAt c (fileKey f) = (D v e).1 := hs
      rw [hs']
      have := (diff_facts hd hv (hB.valid e he) (hb.2 e he).1).1
      rw [← hef]
      exact this
    · have hs' : lopsAt c (fileKey f) = [] := hs
      rw [hs', List.append_nil]
      exact hv.hist f

/-- The folded snapshot's line ops at a file key are the snapshot's. -/
theorem snapshotM_lopsAt (v : View) (W : Workspace) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (f : Nat) :
    lopsAt (snapshotM v W cid deps info next rd ms).change (fileKey f)
      = lopsAt (snapshot v W cid deps info next rd).change (fileKey f) := by
  show (snapshotM v W cid deps info next rd ms).change.opsAt (fileKey f)
      = (snapshot v W cid deps info next rd).change.opsAt (fileKey f)
  exact snapshotM_opsAt v W cid deps info next rd ms "f" [toString f]

/-- **`snapshot_facts` for the folded snapshot** (C31-R-modes-fold), derived from it rather
than re-proved: the fold appends TREE edits only, so every line-op fact is literally the
same one (`snapshotM_opsAt`) and the one tree-op disjunct only gets easier
(`snapshotM_topsAt_sub`). -/
theorem snapshotM_facts {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    let c := (snapshotM v W cid deps info next rd ms).change
    (∀ k ks, ∀ x ∈ (c.opsAt (k :: ks) : List Lines.Op), next ≤ x.id) ∧
    (∀ k ks, ((c.opsAt (k :: ks) : List Lines.Op).map (·.id)).Nodup) ∧
    (∀ f, ∀ x ∈ lopsAt c (fileKey f), f < next ∨ ∃ q ∈ topsAt c, q.id = f) ∧
    (∀ f, Lines.Hist ((v.get (fileKey f)).asLines.ops ++ lopsAt c (fileKey f))) := by
  intro c
  obtain ⟨f1, f2, f3, f4⟩ := snapshot_facts hv hW cid deps info rd
  refine ⟨fun k ks x hx => f1 k ks x ?_, fun k ks => ?_, fun f x hx => ?_, fun f => ?_⟩
  · rwa [show c.opsAt (k :: ks) = _ from snapshotM_opsAt v W cid deps info next rd ms k ks] at hx
  · rw [show c.opsAt (k :: ks) = _ from snapshotM_opsAt v W cid deps info next rd ms k ks]
    exact f2 k ks
  · have hx' : x ∈ lopsAt (snapshot v W cid deps info next rd).change (fileKey f) := by
      rwa [snapshotM_lopsAt v W cid deps info next rd ms f] at hx
    rcases f3 f x hx' with h | ⟨q, hq, hqf⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, snapshotM_topsAt_sub v W cid deps info next rd ms hq, hqf⟩
  · rw [show lopsAt c (fileKey f) = _ from snapshotM_lopsAt v W cid deps info next rd ms f]
    exact f4 f

/-- A path a change writes has an op there. -/
theorem opsAt_ne_nil_of_writes {c : Change R} {p : Path} (h : p ∈ c.writes) : c.opsAt p ≠ [] := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  intro hn
  have hm : e.op ∈ c.opsAt e.path := by
    simp only [Change.opsAt, List.mem_filterMap]
    exact ⟨e, he, by simp⟩
  rw [hn] at hm
  exact List.not_mem_nil hm

/-- C27: **a snapshot writes only the tree and files**: every path it writes is
`treePath` or `fileKey f`. -/
theorem snapshot_shape {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
    ∀ p ∈ (snapshot v W cid deps info next rd).change.writes, p = [] ∨ ∃ f, p = fileKey f := by
  have hd : DiffCorrect := @diffLines_correct
  obtain ⟨R, MX, L2, Lk, hB, -, -, -, -⟩ := phases hd hv hW
  intro p hp
  cases p with
  | nil => exact .inl rfl
  | cons k ks =>
    right
    have hne := opsAt_ne_nil_of_writes hp
    have hc : (snapshot v W cid deps info next rd).change = ⟨cid, deps, (sB3 v W next).edits, readKeys (sTops v) rd, info⟩ := by
      rw [snapshot_eq]
    have hl : ((snapshot v W cid deps info next rd).change.opsAt (k :: ks) : List Lines.Op) =
        (L2 ++ Lk).flatMap (fun e => if fileKey e.1 = k :: ks then (D v e).1 else []) := by
      rw [hc]; exact hB.lines k ks
    have hne' : ((snapshot v W cid deps info next rd).change.opsAt (k :: ks) : List Lines.Op) ≠ [] := hne
    rw [hl] at hne'
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne'
    obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hx
    split at he
    · next hk => exact ⟨e.1, hk.symm⟩
    · exact absurd he List.not_mem_nil

/-- `snapshot_shape` for the folded snapshot (C31-R-modes-fold): the fold appends edits at
the tree path `[]` only, which is already the left disjunct. -/
theorem snapshotM_shape {v : View} {next : Nat} (hv : v.OK next) {W : Workspace}
    (hW : W.WF) (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    ∀ p ∈ (snapshotM v W cid deps info next rd ms).change.writes, p = [] ∨ ∃ f, p = fileKey f := by
  obtain ⟨ts, hts, h0⟩ := snapshotM_edits v W cid deps info next rd ms
  intro p hp
  simp only [Change.writes, hts, List.map_append, List.mem_append] at hp
  rcases hp with hp | hp
  · exact snapshot_shape hv hW cid deps info rd p hp
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact Or.inl (h0 e he)

end BuiltSnap
end Mochi.Impl
