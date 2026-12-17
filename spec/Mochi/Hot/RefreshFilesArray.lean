import Mochi.Hot.RefreshOpen
import Mochi.Impl.Fast.LoadB
import Mochi.Hot.BaseScanIndexed

/-! Compare base/head text lines without allocating a byte-list rendering of
every file. Path order, duplicate paths and missing/conflicted files retain
the original cache behavior. -/
namespace Mochi.Impl.Agent.RefreshFilesArray
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json

def sameLines : List ByteArray → List ByteArray → Bool
  | [], [] => true
  | a :: as, b :: bs => eqB a b && sameLines as bs
  | _, _ => false

theorem sameLines_eq (as bs : List ByteArray) :
    sameLines as bs = (as.map ByteArray.toList == bs.map ByteArray.toList) := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      apply Bool.eq_iff_iff.2
      simp only [sameLines, ih, Bool.and_eq_true, eqB_iff, beq_iff_eq,
        List.map_cons, List.cons.injEq]

def same (a b : Option (List ByteArray)) : Bool :=
  match a, b with
  | none, none => true
  | some a, some b => sameLines a b
  | _, _ => false

theorem same_eq (a b : Option (List ByteArray)) :
    same a b = (a.map (·.map ByteArray.toList) == b.map (·.map ByteArray.toList)) := by
  cases a <;> cases b <;> simp only [same, sameLines_eq, Option.map_none,
    Option.map_some] <;> rfl

def contents (v : FView) : Thunk (Std.HashMap (List String) (Unit → Option (List ByteArray))) :=
  PathCache.contents (fileCache v).paths (fun f => (v.fileLinesA f).map (·.map Prod.snd))

theorem lookup_eq (v : FView) (p : List String) :
    (PathCache.lookup (contents v) p).map (·.map ByteArray.toList) =
      (fileCache v).lookup p := by
  rw [fileCache_lookup]
  simp only [contents, PathCache.contents_eq, fileAt, fileCache, Thunk.get]
  cases ht : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    cases hf : (liveFiles (v.get treePath).treeOps.toList t).find? (·.2 == p) with
    | none => rfl
    | some x =>
      simp only [Option.bind_some, fileLines_A, Option.map_map,
        Function.comp_def, List.map_map, BA.entL]

def changed (u v : FView) : List (List String) :=
  let cu := fileCache u
  let cv := fileCache v
  let au := contents u
  let av := contents v
  let ps := fun (c : FileCache) => (c.paths.get.filter fun (_, p) => !p.contains ".mochi").map (·.2)
  (eraseDupsH (ps cu ++ ps cv)).filter fun p =>
    !same (PathCache.lookup au p) (PathCache.lookup av p)

theorem changed_eq (u v : FView) :
    changed u v = changedCaches (fileCache u) (fileCache v) := by
  rw [changedCaches_eq_H]
  simp only [changed, changedCachesH, same_eq, lookup_eq]
  rfl

end Mochi.Impl.Agent.RefreshFilesArray

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json BuiltInv BuiltMain

def refreshOnFIKArrays (rows : List (ChangeId × List Flag)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := BaseScan.undecided st (some n) []
  let uh := BaseScan.undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    if mine != viewFilesAny st (st.changeView n) then
      if us.isEmpty then refuseOpen json (wsId ws) uh else
      failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
        ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
        ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
        wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
    else if !((parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p).isEmpty then
      failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
    else
      syncActs dir inp.files (viewFilesAny st (st.changeView h)) ++
      refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
      (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
          ("base", .num h), ("conflicted", .arr (uh.map fun (_, p) => .str (pathStr p))), ("exit", .num exitOk)])]
       else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
         uh.map fun (_, p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
      [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]
  else
  let sa := landStoreOnK o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfterK rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := LogF.srcH st2
      let fo2 := Repo.files src2
      let (_, sds) := reportHunksV st2 src2 fo2 c r
      let cs := r.conflicts.map (showKeyV src2 fo2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOfC st2 i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabelC st2 i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := headConflictPaths st2
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (nc.lookup p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (nc.lookup p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
    else
    let src := LogF.srcH st
    let fo := Thunk.mk fun _ => Repo.files src
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap fun k => keyPathV src fo.get k else []).getD []
    let ch := RefreshFilesArray.changed (st.changeView n) (st.changeView h)
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
    let opn := openOfRows rows st (wsId ws)
    syncActs dir inp.files W ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
        ("base", .num h),
        ("changed", .arr (hs.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])),
        ("also_changed", .arr (others.map fun p => .str (pathStr p))),
        ("kept", .arr (keptP.map fun p => .str (pathStr p))),
        ("open", .arr (opn.map .str)), ("conflicted", .arr (hconf.map fun p => .str (pathStr p))),
        ("exit", .num exitOk)])]
     else [say s!"workspace {wsId ws} moved from change {n} to change {h}, keeping its edits\n"] ++
      hconf.map (fun p => say s!"conflicted on main: {pathStr p} (your workspace has one side; mochi conflicts)\n") ++
      hs.map (fun (p, d) => say s!"--- {pathStr p}: changed (your last read -> main)\n{d}\n") ++
      (if others.isEmpty then [] else [say s!"also changed: {", ".intercalate (others.map pathStr)}\n"]) ++
      (if keptP.isEmpty then [] else
        [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base; land them (mochi land) to open them as conflict items, or delete the file if main's removal is right\n"]) ++
      (if opn.isEmpty then [] else
        [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
    [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]


@[csimp] theorem refreshOnFIKRows_eq_arrays : @refreshOnFIKRows = @refreshOnFIKArrays := by
  funext rows rep inp json ws o l st n h
  simp only [refreshOnFIKRows, refreshOnFIKArrays, RefreshFilesArray.changed_eq, BaseScan.undecided_eq]
  rfl

end Mochi.Impl.Agent
