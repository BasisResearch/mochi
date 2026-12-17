import Mochi.Hot.RefreshFilesArray
import Mochi.Hot.LandBU
import Mochi.Foot.RefreshBytes

/-! Loaded refresh preserves arrays for input and checkout, converting only
changed Action writes. The dirty-base branch retains the original fallback. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json BuiltInv BuiltMain
open Mochi.Foot

def landStoreCheckoutB (o l : Thunk Bytes) (st : FState) (files : WorkspaceB)
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId) : List Action :=
  let a1 := snapOnB st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

theorem landStoreCheckoutB_eq (o l : Thunk Bytes) (st : FState) (files : WorkspaceB)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreCheckoutB o l st files dir ag it rd on cid =
      landStoreOnK o l st files.toW dir ag it rd on cid := by
  simp only [landStoreCheckoutB, landStoreOnK, snapOnB_eq]
  rfl

def refreshOnCheckoutB (rows : List (ChangeId × List Flag)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (und : ChangeId → List (Nat × List String)) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := und n
  let uh := und h
  if !us.isEmpty || !uh.isEmpty then
    refreshOnFIKArrays rows rep { inp with files := files.toW } json ws o l st n h
  else
  let sa := landStoreCheckoutB o l st files dir (wsId ws) "refresh" [] (some n) cid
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
    let W0 := viewFilesAnyBA st2 st2.headView
    let hconf := headConflictPaths st2
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := RefreshRd.dropViewB W0 files (fun p => (nc.lookup p).map joinLines) lost
    let kept := RefreshRd.keptEditsB files (fun p => (nc.lookup p).map joinLines) W1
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
    RefreshRd.syncActsB dir files W ++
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


theorem refreshOnCheckoutB_eq (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (und : ChangeId → List (Nat × List String)) (n h : ChangeId)
    (hu : ∀ i, und i = BaseScan.undecided st (some i) []) :
    refreshOnCheckoutB rows rep inp files json ws o l st und n h =
      refreshOnFIKArrays rows rep { inp with files := files.toW } json ws o l st n h := by
  simp only [refreshOnCheckoutB, hu, landStoreCheckoutB_eq, RefreshRd.syncActsB_eq,
    RefreshRd.toW_append, RefreshRd.keptEditsB_eq, RefreshRd.dropViewB_eq,
    viewFilesAnyBA_eq, RefreshRd.keptEditsB_fst]
  unfold refreshOnFIKArrays
  split <;> rename_i hc <;> simp (config := {maxSteps := 1000000}) only [hc, Bool.false_eq_true, ↓reduceIte] <;> rfl

end Mochi.Impl.Agent
