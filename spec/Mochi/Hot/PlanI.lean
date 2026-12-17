import Mochi.Hot.ItemsC

/-!
# C27-M (c): the daemon's plan with the conflicts list as a parameter

`planOnGT prov rows` fixed how `conflicts`, `resolve` and refresh's hint list
the conflicts (`itemsT`). `planOnGI prov its` takes that list as a function:
it is `planOnGH prov` whenever `its` is `items` on the snapshot's state when
the hot gate holds (`planOnGI_eq`). The daemon passes `itemsC rows` (the thin
store, the dropped edits once, the table's flagged landings: `itemsC_eq`,
`itemsT_eq`); a faster list later needs only its own equality, not a new plan.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Indexed Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def openOfI (its : FState → Except String (List Item)) (st : FState) (w : String) : List String :=
  match its st with
  | .ok its => (its.filter fun it => it.isOpen && it.id.startsWith "L" &&
      (match it.json with
       | .obj fs => match fs.lookup "workspace" with
         | some (.str x) => x == w
         | _ => false
       | _ => false)).map (·.id)
  | .error _ => []

theorem openOfI_eq {its : FState → Except String (List Item)} {st : FState} (h : its st = items st) (w : String) :
    openOfI its st w = openOf st w := by
  unfold openOfI openOf; rw [h]; rfl

def conflictsActsI (its : FState → Except String (List Item)) (json : Bool) (st : FState) : List Action :=
  match its st with
  | .error e => failA json e
  | .ok its =>
    let code := if its.any (·.isOpen) then exitOpen else exitOk
    (if json then
      [outJ (.obj [("ok", .bool true), ("items", .arr (its.map (·.json))),
        ("open", .arr ((its.filter (·.isOpen)).map fun it => .str it.id)), ("exit", .num code)])]
    else if its.isEmpty then [say "nothing to resolve\n"]
    else its.flatMap fun it => it.text.map fun t => say (t ++ "\n")) ++ [.exit code]

theorem conflictsActsI_eq {its : FState → Except String (List Item)} {st : FState} (h : its st = items st)
    (json : Bool) : conflictsActsI its json st = conflictsActs json st := by
  unfold conflictsActsI conflictsActs; rw [h]; rfl

/-- `refreshOnFH` with the open landings from the conflicts list `its` (`refreshOnFI_eq`). -/
def refreshOnFI (its : FState → Except String (List Item)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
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
    let opn := openOfI its st (wsId ws)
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
def refreshOnFIM (its : FState → Except String (List Item)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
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
    let opn := openOfI its st (wsId ws)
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

@[csimp] theorem refreshOnFI_eq_M : @refreshOnFI = @refreshOnFIM := by
  funext its rep inp json ws o l st n h
  unfold refreshOnFIM
  simp only [fileCache_lookup, changedCaches_eq] <;> rfl


def refreshActsOnI (its : FState → Except String (List Item))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnFI its rep inp json ws o l st n h
    | _ =>
      refreshMergeOnH rep inp json ws o l st n

theorem refreshOnFI_eq {its : FState → Except String (List Item)} {st : FState} (hI : its st = items st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (n h : ChangeId) :
    refreshOnFI its rep inp json ws o l st n h = refreshOnFH rep inp json ws o l st n h := by
  unfold refreshOnFI refreshOnFH
  simp only [openOfI_eq hI]; rfl

theorem refreshActsOnI_eq {its : FState → Except String (List Item)} {st : FState} (hI : its st = items st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) :
    refreshActsOnI its rep inp json ws o l st = refreshActsOnH rep inp json ws o l st := by
  unfold refreshActsOnI refreshActsOnH
  simp only [refreshOnFI_eq hI]; rfl

/-- `runAOnGH` with `conflicts`, `resolve` and refresh's hint reading the
conflicts list from `its` when `hot` (`runAOnGI_eq`). -/
def runAOnGI (hot : Bool) (its : FState → Except String (List Item)) (cmd : ACmd) (inp : Input) (o l : Bytes)
    (st : FState) : List Action :=
  if !hot then runAOnGH hot cmd inp o l st else
  let json := cmd.json
    match cmd with
    | .refresh ws _ => refreshActsOnI its hotRep inp json ws o l st
    | .conflicts _ => conflictsActsI its json st
    | .resolve ids ws it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
        -- a retry first: the conflicts it resolved may be gone
        match priorLanding st (wsId ws) rit b inp.files with
        | some c => retryActs inp json (wsId ws) dir o l b c (resolveExtra inp.now (wsId ws) ids)
        | none =>
        match its st with
        | .error e => failA json e
        | .ok its =>
        match ids.find? fun id => !its.any (·.id == id) with
        | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 ids
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOn inp json (wsId ws) o l st dir (wsId ws) rit
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 (resolveExtra inp.now (wsId ws) ids)))
    | cmd => runAOnGH hot cmd inp o l st

theorem runAOnGI_eq {its : FState → Except String (List Item)} {st : FState} (hot : Bool)
    (hI : hot = true → its st = items st) (cmd : ACmd) (inp : Input) (o l : Bytes) :
    runAOnGI hot its cmd inp o l st = runAOnGH hot cmd inp o l st := by
  cases hot with
  | false => rfl
  | true =>
    have hI := hI rfl
    unfold runAOnGI
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases cmd with
    | refresh ws j => simp only [refreshActsOnI_eq hI]; rfl
    | conflicts j => simp only [conflictsActsI_eq hI]; rfl
    | resolve ids ws it rd j => simp only [hI]; rfl
    | _ => simp only

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnGI (prov : Bool) (its : FState → Except String (List Item)) (cmd : ACmd) (inp : Input) (S : Snap) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGI (prov && hotGate st) its cmd inp S.o S.l st

/-- The daemon's plan with the conflicts list `its` (C27-M (c)). -/
def planOnGI (prov : Bool) (its : FState → Except String (List Item)) (now : Nat) : Req → Snap → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnGI prov its cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOn now r S

/-- **With `items` it is the plan from the head source** (and so `planOn`'s);
`its` is needed only where the hot gate holds. -/
theorem planOnGI_eq (prov : Bool) (its : FState → Except String (List Item)) {S : Snap}
    (hI : ∀ st, S.st = .ok st → (prov && hotGate st) = true → its st = items st) (now : Nat) (req : Req) :
    planOnGI prov its now req S = planOnGH prov now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnGI, planOnGH, agentOnGI, agentOnGH]
    cases hs : S.st with
    | error e => rfl
    | ok st => dsimp only; rw [runAOnGI_eq _ (hI st hs)]
  | _ => rfl

/-- The table's list on the thin store: `items` whenever `rows` is the state's table. -/
theorem itemsC_items {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows) :
    itemsC rows st = items st := by
  rw [itemsC_eq, itemsT_eq hT]

/-- **The daemon's plan with the kept table** is `planOnGH`'s when `rows` is the snapshot's table. -/
theorem planOnGI_itemsC (prov : Bool) (rows : List (ChangeId × List Flag)) {S : Snap}
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnGI prov (itemsC rows) now req S = planOnGH prov now req S :=
  planOnGI_eq prov _ (fun st hs hg => itemsC_items (hT st hs hg)) now req

theorem planOnGI_other (prov : Bool) (its : FState → Except String (List Item)) (S : Snap) (now : Nat) (req : Req)
    (h : usesRows req = false) : planOnGI prov its now req S = planOnGH prov now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnGI, planOnGH, agentOnGI, agentOnGH]
    cases S.st with
    | error e => rfl
    | ok st =>
      dsimp only
      cases hh : (prov && hotGate st) with
      | false => rfl
      | true =>
        cases cmd <;> simp_all [usesRows, runAOnGI]
  | _ => rfl

theorem planOnGI_error (prov : Bool) (its : FState → Except String (List Item)) {S : Snap} {e : String}
    (h : S.st = .error e) (now : Nat) (r : Req) : (planOnGI prov its now r S).batch = none := by
  rw [planOnGI_eq prov its (fun st hs => by rw [h] at hs; cases hs)]
  exact planOnGH_ok prov now r S e h

theorem planOnGI_ok (prov : Bool) (its : FState → Except String (List Item)) : MkOK (planOnGI prov its) :=
  fun now req _ _ h => planOnGI_error prov its h now req

end Mochi.Remote
