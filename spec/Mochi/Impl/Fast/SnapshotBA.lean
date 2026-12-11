import Mochi.Impl.Fast.SnapshotB

/-!
# C27-S3: the snapshot with the view's lines kept as byte arrays

`snapshotB` reads the view's lines of every kept file first (`fileLines`, each
line's text as a list: on Cove 31 MB of text as about 0.6 GB of lists) and
compares them with the workspace afterwards. `snapshotBA` reads them as the
byte arrays the view holds (`fileLinesA`) and makes one file's lines lists only
when that file is compared. `snapshotBA_eq`: the same change object.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-- A file's lines with their texts as the view holds them. -/
def FView.fileLinesA (v : FView) (f : Tree.Inode) : Option (List (Nat × ByteArray)) := do
  let d ← FL.flatten v.env (v.get (fileKey f)).asLines
  d.mapM fun x => v.texts[x]?.map fun b => (x, b)

theorem mapM_entL (d : List Nat) (t : Std.HashMap Nat ByteArray) :
    (d.mapM fun x => t[x]?.map fun b => (x, b.toList)) =
      (d.mapM fun x => t[x]?.map fun b => (x, b)).map (·.map BA.entL) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [List.mapM_cons]
    rw [ih]
    cases t[x]? with
    | none => rfl
    | some b =>
      cases (d.mapM fun x => t[x]?.map fun b => (x, b)) <;> rfl

theorem fileLines_A (v : FView) (f : Tree.Inode) :
    v.fileLines f = (v.fileLinesA f).map (·.map BA.entL) := by
  unfold FView.fileLines FView.fileLinesA
  cases FL.flatten v.env (v.get (fileKey f)).asLines with
  | none => rfl
  | some d => exact mapM_entL d v.texts

/-- `snapshotB`'s text, over the live entries `live` and the per-file step `step`. -/
def snapCore {α : Type} (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) (tops : List Tree.Op)
    (live : List (Tree.Inode × List String × Bool × Option α))
    (step : BuildF → Tree.Inode → α → ByteArray → BuildF) : CObj :=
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
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

/-- The live entries of the view (`snapshotB`'s, with `lines` for a file's lines). -/
def liveOf {α : Type} (_v : FView) (tops : List Tree.Op) (lines : Tree.Inode → Option α) :
    List (Tree.Inode × List String × Bool × Option α) :=
  let km := kindMapT tops
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let tm := firstMap t
    t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
      let isFile := km[f]? = some .file
      (f, path, isFile, if isFile then lines f else none)

theorem snapshotB_core (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    v.snapshotB W cid deps info next rd =
      snapCore v W cid deps info next rd (v.get treePath).treeOps.toList
        (liveOf v (v.get treePath).treeOps.toList v.fileLines) (fun b f old bytes => b.lineOpsB v f old bytes) := by
  unfold FView.snapshotB snapCore liveOf
  dsimp only
  congr 1 <;> (try rfl) <;>
    repeat (first
      | rfl
      | (funext b e; rcases e with ⟨f, p, k, _ | old⟩ <;> dsimp only <;> cases (firstMap W)[p]? <;> rfl)
      | congr 1)
  all_goals sorry

/-- The entries with their lines mapped by `g`. -/
def convE {α β : Type} (g : α → β) (e : Tree.Inode × List String × Bool × Option α) :
    Tree.Inode × List String × Bool × Option β := (e.1, e.2.1, e.2.2.1, e.2.2.2.map g)

theorem liveOf_map {α β : Type} (v : FView) (tops : List Tree.Op) (lines : Tree.Inode → Option α) (g : α → β) :
    liveOf v tops (fun f => (lines f).map g) = (liveOf v tops lines).map (convE g) := by
  unfold liveOf
  dsimp only
  cases TreeK.flatten ⟨tops⟩ with
  | none => rfl
  | some t =>
    dsimp only
    rw [List.map_filterMap]
    congr 1
    funext x
    obtain ⟨f, _⟩ := x
    dsimp only
    cases pathOfM (firstMap t) (t.length + 1) (.inode f) with
    | none => rfl
    | some path =>
      simp only [Option.map_some, convE]
      split <;> rfl

theorem snapCore_map {α β : Type} (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) (tops : List Tree.Op)
    (live : List (Tree.Inode × List String × Bool × Option α)) (g : α → β)
    (step : BuildF → Tree.Inode → β → ByteArray → BuildF) :
    snapCore v W cid deps info next rd tops (live.map (convE g)) step =
      snapCore v W cid deps info next rd tops live (fun b f old bytes => step b f (g old) bytes) := by
  unfold snapCore
  simp only [List.filter_map, List.map_map, List.foldl_map, Function.comp_def, convE, Option.isSome_map]
  congr 1 <;> (try rfl) <;>
    repeat (first
      | rfl
      | (funext b e; rcases e with ⟨f, p, k, _ | old⟩ <;> dsimp only <;> cases (firstMap W)[p]? <;> rfl)
      | congr 1)

/-- **`snapshotB`, reading the view's lines as byte arrays.** -/
def FView.snapshotBA (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  snapCore v W cid deps info next rd tops (liveOf v tops v.fileLinesA)
    (fun b f old bytes => b.lineOpsB v f (old.map BA.entL) bytes)

theorem snapshotBA_eq (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    v.snapshotBA W cid deps info next rd = v.snapshotB W cid deps info next rd := by
  rw [snapshotB_core]
  have : v.fileLines = fun f => (v.fileLinesA f).map (·.map BA.entL) := funext (fileLines_A v)
  rw [this, liveOf_map, snapCore_map]
  rfl

/-- `doSnapshotB` with `snapshotBA`. -/
def FState.doSnapshotBA (st : FState) (W : WorkspaceB) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) : Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := v.snapshotBA W cid deps ⟨agent, intent⟩ st.nextId rd
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- **The same snapshot**; the compiled code uses `doSnapshotBA`. -/
@[csimp] theorem doSnapshotB_eq_BA : @FState.doSnapshotB = @FState.doSnapshotBA := by
  funext st W on agent intent rd
  unfold FState.doSnapshotB FState.doSnapshotBA
  simp only [snapshotBA_eq]
  cases on with
  | none => rfl
  | some i => by_cases h : st.mainSet.contains i <;> simp only [h] <;> rfl

end Mochi.Impl.Fast
