import Mochi.Foot.Iface
import Mochi.Impl.Fast.Proof.CliSnap

/-! Fresh and distinct ids of a snapshot without a reference-store witness. -/
namespace Mochi.Foot.LandFresh
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.TreeK Mochi.Impl.LinesS

/-- The existing edit builders preserve a contiguous fresh-id range. -/
theorem lineOpsB_range {n : Nat} {b : BuildF} (h : IdsRange n b)
    (v : FView) (f : Nat) (old : List (Nat × Bytes)) (bytes : ByteArray) :
    IdsRange n (b.lineOpsB v f old bytes) := by
  unfold BuildF.lineOpsB
  split
  · exact h
  · exact h.lineOps v f old _

theorem makeB_range {n : Nat} {b : BuildF} (h : IdsRange n b)
    (v : FView) (W : WorkspaceB) (p : List String) : IdsRange n (b.makeB v W p) := by
  rw [makeB_eq]
  exact h.make v W.toW p

/-- The build value of the existing snapshot core. -/
def buildCore {α : Type} (v : FView) (W : WorkspaceB) (next : Nat)
    (tops : List Tree.Op) (live : List (Tree.Inode × List String × Bool × Option α))
    (step : BuildF → Tree.Inode → α → ByteArray → BuildF) : BuildF :=
  let Wp := W.paths
  let wanted : List (List String × Bool) := (wantedDirsF Wp).map (·, false) ++ Wp.map fun (p, _) => (p, true)
  let wantedS := Std.HashSet.ofList wanted
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : Tree.Inode × List String × Bool × Option α) : Bool :=
    wantedS.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      (List.range e.2.1.length).all fun k => !fileS.contains (e.2.1.take k)
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let keptS := Std.HashSet.ofList (kept.map (·.2.1))
  let toMake := (wanted.map (·.1)).filter (fun p => !keptS.contains p)
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.makeB v W p) b1
  let wm := firstMap W
  let b3 := kept.foldl (fun b e => match e.2.2.2, wm[e.2.1]? with
    | some old, some bytes => step b e.1 old bytes
    | _, _ => b) b2
  b3

theorem snapCore_edits {α : Type} (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String))
    (tops : List Tree.Op) (live : List (Tree.Inode × List String × Bool × Option α))
    (step : BuildF → Tree.Inode → α → ByteArray → BuildF) :
    (snapCore v W cid deps info next rd tops live step).edits =
      (buildCore v W next tops live step).edits.toList := rfl

theorem buildCore_range {α : Type} (v : FView) (W : WorkspaceB) (next : Nat)
    (tops : List Tree.Op) (live : List (Tree.Inode × List String × Bool × Option α))
    (step : BuildF → Tree.Inode → α → ByteArray → BuildF)
    (hs : ∀ b f old bytes, IdsRange next b → IdsRange next (step b f old bytes)) :
    IdsRange next (buildCore v W next tops live step) := by
  unfold buildCore
  apply idsRange_fold
  · intro b e hb
    split
    · exact hs _ _ _ _ hb
    · exact hb
  · apply idsRange_fold
    · intro b p hb
      exact makeB_range hb v W p
    · apply idsRange_fold
      · intro b f hb
        exact hb.treeOp _
      · exact ⟨by simp, Nat.le_refl _⟩

/-- The byte-array snapshot allocates fresh, distinct edit ids for every
view and workspace, without assuming a reference-store relation. -/
theorem snapshotB_ids (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId)
    (info : Meta) (next : Nat) (rd : List (List String)) :
    (∀ e ∈ (v.snapshotB W cid deps info next rd).edits, next ≤ e.id) ∧
      ((v.snapshotB W cid deps info next rd).edits.map CEdit.id).Nodup := by
  rw [snapshotB_core, snapCore_edits]
  have h := buildCore_range v W next (v.get treePath).treeOps.toList
    (liveOf v (v.get treePath).treeOps.toList v.fileLines)
    (fun b f old bytes => b.lineOpsB v f old bytes)
    (fun b f old bytes hb => lineOpsB_range hb v f old bytes)
  refine ⟨?_, ?_⟩
  · intro e he
    have hm := List.mem_map_of_mem (f := CEdit.id) he
    rw [h.1, List.mem_range'] at hm
    obtain ⟨i, _, hi⟩ := hm
    omega
  · rw [h.1]
    exact List.nodup_range'

end Mochi.Foot.LandFresh
