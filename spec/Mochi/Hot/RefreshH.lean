import Mochi.Hot.Gate
import Mochi.Forge.LogF
import Mochi.Forge.BlameF

/-!
# C27-M (a): refresh without the full-store source

`srcOfF st` expands every change of the store with its ops' pasts (on Mochi's
own store: +5.7 GB for 2.5 s), and `refreshOnF` built it about five times.
Each of those uses reads only the head: the tree, the files, their paths,
which `srcH st` (no store) has as the same fields. The conflicted inodes
are `conflictsF` (`conflictsF_eq`, `conflicts_thin`). `refreshOnFH` is
`refreshOnF` with those (`refreshOnFH_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

theorem conflicts_srcOfF (st : FState) : Repo.conflicts (srcOfF st) = BlameF.conflictsF st := by
  rw [BlameF.conflictsF_eq, Thin.srcOfT_eq, Thin.conflicts_thin]

/-- `conflictFiles` from the head. -/
def conflictFilesH (st : FState) : List (Nat × List String) :=
  (BlameF.conflictsF st).filterMap fun f => (Api.pathOf (LogF.srcH st) f).map (f, ·)

theorem conflictFilesH_eq (st : FState) : conflictFilesH st = conflictFiles st := by
  unfold conflictFilesH conflictFiles; rw [conflicts_srcOfF]; rfl

/-- `conflictFilesLenient` from the head. -/
def conflictFilesLenientH (st : FState) : List (Nat × List String) :=
  let src := LogF.srcH st
  match Repo.files src with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    (BlameF.conflictsF st).filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

theorem conflictFilesLenientH_eq (st : FState) : conflictFilesLenientH st = conflictFilesLenient st := by
  unfold conflictFilesLenientH conflictFilesLenient; simp only [conflicts_srcOfF]; rfl

/-- `refreshOnF` with the head source (`refreshOnFH_eq`). -/
def refreshOnFH (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    if mine != viewFilesAny st (st.changeView n) then
      if us.isEmpty then refuseOpen json (wsId ws) uh else
      failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
        ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
        ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
        wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
    else if !((parseReads inp.reads).filter fun p => fileAt (st.changeView n) p != fileAt (st.changeView h) p).isEmpty then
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
  let sa := landStoreOn o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfter rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := LogF.srcH st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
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
    let hconf := (conflictFilesH st2 ++ conflictFilesLenientH st2).map (·.2) ++ ((treeConflicts (LogF.srcH st2).tree).eraseDups.filterMap
      fun f => lastPathOf (LogF.srcH st2) f)
    let oldV := st.changeView n
    let newV := st.changeView h
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (fileAt oldV p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (fileAt oldV p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => fileAt oldV p != fileAt newV p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
    else
    let src := LogF.srcH st
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath src) else []).getD []
    let ch := changedPaths oldV newV
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((fileAt oldV p).getD []) ((fileAt newV p).getD []))
    let opn := openOf st (wsId ws)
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

/-- The same plan with one shared path/content cache per view. -/
def refreshOnFHM (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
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
  let sa := landStoreOn o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfter rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := LogF.srcH st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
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
    let hconf := (conflictFilesH st2 ++ conflictFilesLenientH st2).map (·.2) ++ ((treeConflicts (LogF.srcH st2).tree).eraseDups.filterMap
      fun f => lastPathOf (LogF.srcH st2) f)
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
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath src) else []).getD []
    let ch := changedCaches nc hc
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
    let opn := openOf st (wsId ws)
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

@[csimp] theorem refreshOnFH_eq_M : @refreshOnFH = @refreshOnFHM := by
  funext rep inp json ws o l st n h
  unfold refreshOnFHM
  simp only [fileCache_lookup, changedCaches_eq] <;> rfl


def refreshMergeOnH (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n : ChangeId) : List Action :=
  let a1 := mergeHeadsOn st (wsId ws) "merge heads"
  if !snapAppends a1 then failA json (errText a1) else
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  match afterOn st a1 with
  | some (.ok st1) => mergeThen json a1 (refreshOnFH rep inp json ws d1.objs d1.log st1 n (st1.nextChange - 1))
  | some (.error e) => failA json e
  | none =>
    match FState.load d1.objs d1.log with
    | .error e => failA json e
    | .ok st1 => mergeThen json a1 (refreshOnFH rep inp json ws d1.objs d1.log st1 n (st1.nextChange - 1))

def refreshActsOnH (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnFH rep inp json ws o l st n h
    | _ =>
      refreshMergeOnH rep inp json ws o l st n

theorem refreshOnFH_eq (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    refreshOnFH rep inp json ws o l st n h = refreshOnF rep inp json ws o l st n h := by
  unfold refreshOnFH refreshOnF
  simp only [conflictFilesH_eq, conflictFilesLenientH_eq]
  rfl

theorem refreshMergeOnH_eq (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n : ChangeId) :
    refreshMergeOnH rep inp json ws o l st n = refreshMergeOn rep inp json ws o l st n := by
  unfold refreshMergeOnH refreshMergeOn
  simp only [refreshOnFH_eq]
  rfl

/-- **Refresh from the head source is `refreshActsOn`.** -/
theorem refreshActsOnH_eq (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) :
    refreshActsOnH rep inp json ws o l st = refreshActsOn rep inp json ws o l st := by
  unfold refreshActsOnH refreshActsOn
  simp only [refreshOnFH_eq, refreshMergeOnH_eq]
  rfl

end Mochi.Impl.Agent

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `runAOnG` with refresh from the head source (`runAOnGH_eq`). -/
def runAOnGH (hot : Bool) (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  let json := cmd.json
  match cmd with
  | .wsNew n none _ =>
    if !validWsName n then failA json s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
    headWorkspaceOn inp json n o l st
  | .wsView n _ =>
    if !validWsName n then failA json s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
    headViewOn inp json n o l st
  | .refresh ws _ => refreshActsOnH (if hot then hotRep else reportDataOn) inp json ws o l st
  | .land .. => if hot then runAOnH cmd inp o l st else runAOnF cmd inp o l st
  | cmd => runAOnF cmd inp o l st

theorem runAOnGH_eq (hot : Bool) (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) :
    runAOnGH hot cmd inp o l st = runAOnG hot cmd inp o l st := by
  unfold runAOnGH runAOnG
  cases cmd with
  | refresh ws j => simp only [refreshActsOnH_eq]
  | wsNew n b j => cases b <;> rfl
  | wsView n j => rfl
  | _ => rfl

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnGH (prov : Bool) (cmd : ACmd) (inp : Input) (S : Snap) : List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGH (prov && hotGate st) cmd inp S.o S.l st

/-- The daemon's plan with refresh from the head source (C27-M). -/
def planOnGH (prov : Bool) (now : Nat) : Req → Snap → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnGH prov cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOn now r S

/-- **It is the gated plan**, on every snapshot. -/
theorem planOnGH_eq (prov : Bool) : planOnGH prov = planOnG prov := by
  funext now req S
  cases req with
  | agent cmd inp =>
    simp only [planOnGH, planOnG, agentOnGH, agentOnG]
    cases S.st <;> simp only [runAOnGH_eq]
  | _ => rfl

theorem planOnGH_ok (prov : Bool) : MkOK (planOnGH prov) := by
  rw [planOnGH_eq]; exact planOnG_ok prov

end Mochi.Remote
