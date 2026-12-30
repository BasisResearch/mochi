import Mochi.Impl.Fast.Cli
import Mochi.Impl.Fast.ByteLines
import Mochi.Impl.Fast.ReadKeys

/-!
# The fast snapshot over `ByteArray` workspaces

A `Workspace` holds file bytes as `List UInt8`, about 24 bytes of memory per
byte of file. `WorkspaceB` holds them as `ByteArray`. `snapshotB` and
`doSnapshotB` take a `WorkspaceB` and convert a file's bytes to a list only
when the file is new or changed; an unchanged file is recognised by
`eqLinesB` without converting it. `doSnapshotB_eq`: `doSnapshotB` is
`doSnapshot` on the converted workspace, with no hypotheses, so `Twin` and
every theorem about `doSnapshot` hold for it.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

abbrev WorkspaceB := List (List String × ByteArray)

/-- The workspace with file bytes as lists. -/
def WorkspaceB.toW (W : WorkspaceB) : Workspace := W.map fun x => (x.1, x.2.toList)

/-- Only the paths (for the functions that read nothing else). -/
def WorkspaceB.paths (W : WorkspaceB) : Workspace := W.map fun x => (x.1, [])

theorem lookup_toW (W : WorkspaceB) (p : List String) : W.toW.lookup p = (W.lookup p).map (·.toList) := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    obtain ⟨q, b⟩ := x
    simp only [WorkspaceB.toW, List.map_cons, List.lookup_cons] at ih ⊢
    split <;> simp_all

theorem wantedDirsF_paths (W : WorkspaceB) : wantedDirsF W.paths = wantedDirsF W.toW := by
  simp [wantedDirsF, WorkspaceB.paths, WorkspaceB.toW, List.flatMap_map]

theorem map_true_paths (W : WorkspaceB) :
    (W.paths.map fun (p, _) => (p, true)) = W.toW.map fun (p, _) => (p, true) := by
  simp [WorkspaceB.paths, WorkspaceB.toW]

/-- `BuildF.make`, converting the new file's bytes. -/
def BuildF.makeB (b : BuildF) (v : FView) (W : WorkspaceB) (path : List String) : BuildF :=
  let parent : Tree.Parent := match b.inodes.lookup path.dropLast with
    | some d => .inode d
    | none => .root
  let isFile := (W.lookup path).isSome
  let f := b.next
  let b := b.treeOp (.mk parent (path.getLast?.getD "") (if isFile then .file else .dir))
  let b := { b with inodes := b.inodes ++ [(path, f)] }
  match W.lookup path with
  | some bytes => b.lineOps v f [] (splitLines bytes.toList)
  | none => b

theorem makeB_eq (b : BuildF) (v : FView) (W : WorkspaceB) (path : List String) :
    b.makeB v W path = b.make v W.toW path := by
  unfold BuildF.makeB BuildF.make
  rw [lookup_toW]
  cases W.lookup path <;> rfl

/-- `lineOpsF` on a file's bytes: unchanged files are recognised without
converting them. -/
def BuildF.lineOpsB (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × Bytes)) (bytes : ByteArray) :
    BuildF :=
  if eqLinesB (old.map (·.2)) bytes then b else b.lineOps v f old (splitLines bytes.toList)

theorem lineOpsB_eq (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × Bytes)) (bytes : ByteArray) :
    b.lineOpsB v f old bytes = b.lineOpsF v f old (splitLines bytes.toList) := by
  unfold BuildF.lineOpsB BuildF.lineOpsF
  rw [eqLinesB_eq]
  by_cases h : old.map (·.2) = splitLines bytes.toList <;> simp [h]

/-- `FView.snapshotF` over a `ByteArray` workspace. -/
def FView.snapshotB (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  let Wp := W.paths
  let wanted : List (List String × Bool) := (wantedDirsF Wp).map (·, false) ++ Wp.map fun (p, _) => (p, true)
  let wantedS := Std.HashSet.ofList wanted
  let km := kindMapT tops
  let live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t =>
      let tm := firstMap t
      t.filterMap fun (f, _) => (pathOfM tm (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK km[f]? = true
        (f, path, isFile, if isFile then v.fileLines f else none)
  let fileS := Std.HashSet.ofList ((live.filter (·.2.2.1)).map (·.2.1))
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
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
    | some old, some bytes => b.lineOpsB v e.1 old bytes
    | _, _ => b) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩

theorem snapshotB_eq (v : FView) (W : WorkspaceB) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) :
    v.snapshotB W cid deps info next rd = v.snapshot W.toW cid deps info next rd := by
  rw [snapshot_eq_snapshotF]
  unfold FView.snapshotB FView.snapshotF
  have hstep : ∀ (b : BuildF) (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))),
      (match e.2.2.2, (firstMap W)[e.2.1]? with
        | some old, some bytes => b.lineOpsB v e.1 old bytes
        | _, _ => b) =
      (match e.2.2.2, (firstMap W.toW)[e.2.1]? with
        | some old, some bytes => b.lineOpsF v e.1 old (splitLines bytes)
        | _, _ => b) := by
    intro b e
    rw [firstMap_get, firstMap_get, lookup_toW]
    cases e.2.2.2 <;> cases W.lookup e.2.1 <;> simp [lineOpsB_eq]
  simp only [wantedDirsF_paths, map_true_paths, makeB_eq, hstep]
  rfl

/-- `wfB` reads only the paths. -/
theorem wfB_toW (W : WorkspaceB) : Cli.wfB W.toW = Cli.wfB W.paths := by
  simp [Cli.wfB, WorkspaceB.toW, WorkspaceB.paths, Function.comp_def]

/-- `doSnapshot` over a `ByteArray` workspace. -/
def FState.doSnapshotB (st : FState) (W : WorkspaceB) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) : Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := v.snapshotB W cid deps ⟨agent, intent⟩ st.nextId rd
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

/-- `doSnapshotB` for a landing that also sets modes: ONE change carrying both. -/
def FState.doSnapshotBFolded (st : FState) (W : WorkspaceB) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := (v.snapshotB W cid deps ⟨agent, intent⟩ st.nextId rd).withModeEditsAt st.nextId ms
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

/-- Nothing to fold is `doSnapshotB` itself. -/
theorem FState.doSnapshotBFolded_nil (st : FState) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) :
    st.doSnapshotBFolded W on agent intent rd [] = st.doSnapshotB W on agent intent rd := by
  unfold FState.doSnapshotBFolded FState.doSnapshotB
  simp

theorem doSnapshotB_eq (st : FState) (W : WorkspaceB) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) : st.doSnapshotB W on agent intent rd = st.doSnapshot W.toW on agent intent rd := by
  unfold FState.doSnapshotB FState.doSnapshot
  simp only [snapshotB_eq]
  rfl

end Mochi.Impl.Fast
