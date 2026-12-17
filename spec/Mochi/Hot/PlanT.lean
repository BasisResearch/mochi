import Mochi.Hot.Flags
import Mochi.Hot.RefreshH

/-!
# C27-M (b): the daemon's plan with the flagged landings from a kept table

`mochi conflicts`, `mochi resolve` and `refresh`'s "next: resolve" hint list
the conflicts with `items`, which replays the whole store to read the flagged
landings. `planOnGT prov rows` is `planOnGH prov` with those three reading the
flagged landings from `rows` (`itemsT`) when the hot gate holds. It is the same
plan whenever `rows` is the snapshot's table (`TabOK`: `planOnGT_eq`). The
daemon keeps the table for its latest snapshot and extends it by each landing
(`extendRows_eq`), so it replays at most once, when it has no table.

A refresh with several heads lands a merge first and lists the open landings on
the state after it, for which the kept table has no row yet; it still lists
them by `openOf`.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Indexed Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- A store whose provenance was verified replays. -/
theorem replay_twin {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st) :
    ∃ s, replay (storeOf st) (mainOf st) = .ok s := by
  obtain ⟨cs, -, hb, -, -, hS, hM⟩ := storeOf_twin h hl
  obtain ⟨hiB, hoB⟩ := built_inv hb
  rw [hS, hM, replay_eq_generic]
  exact Generic.replay_isOk repoB _ _ hiB.ids hiB.main (fun x hx => hiB.mainIn x hx)
    (fun k hk c hc hid d hd => hoB c hc k hk hid.symm d hd)

theorem tabOK_twin {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st) :
    TabOK st (flagTab (storeOf st) (mainOf st)) := ⟨replay_twin h hl, rfl⟩

/-- `refreshOnFH` with the open landings from the table (`refreshOnFT_eq`). -/
def refreshOnFT (rows : List (ChangeId × List Flag)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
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
    let opn := openOfT rows st (wsId ws)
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
def refreshOnFTM (rows : List (ChangeId × List Flag)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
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
    let opn := openOfT rows st (wsId ws)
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

@[csimp] theorem refreshOnFT_eq_M : @refreshOnFT = @refreshOnFTM := by
  funext rows rep inp json ws o l st n h
  unfold refreshOnFTM
  simp only [fileCache_lookup, changedCaches_eq] <;> rfl


def refreshActsOnT (rows : List (ChangeId × List Flag))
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
    | [h] => refreshOnFT rows rep inp json ws o l st n h
    | _ =>
      refreshMergeOnH rep inp json ws o l st n

theorem refreshOnFT_eq {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (n h : ChangeId) :
    refreshOnFT rows rep inp json ws o l st n h = refreshOnFH rep inp json ws o l st n h := by
  unfold refreshOnFT refreshOnFH
  simp only [openOfT_eq hT]; rfl

theorem refreshActsOnT_eq {st : FState} {rows : List (ChangeId × List Flag)} (hT : TabOK st rows)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) :
    refreshActsOnT rows rep inp json ws o l st = refreshActsOnH rep inp json ws o l st := by
  unfold refreshActsOnT refreshActsOnH
  simp only [refreshOnFT_eq hT]; rfl

/-- `runAOnGH` with `conflicts`, `resolve` and refresh's hint reading the
flagged landings from `rows` when `hot` (`runAOnGT_eq`). -/
def runAOnGT (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Bytes)
    (st : FState) : List Action :=
  if !hot then runAOnGH hot cmd inp o l st else
  let json := cmd.json
    match cmd with
    | .refresh ws _ => refreshActsOnT rows hotRep inp json ws o l st
    | .conflicts _ => conflictsActsT rows json st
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
        match itemsT rows st with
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

theorem runAOnGT_eq {st : FState} {rows : List (ChangeId × List Flag)} (hot : Bool)
    (hT : hot = true → TabOK st rows) (cmd : ACmd) (inp : Input) (o l : Bytes) :
    runAOnGT hot rows cmd inp o l st = runAOnGH hot cmd inp o l st := by
  cases hot with
  | false => rfl
  | true =>
    have hT := hT rfl
    unfold runAOnGT
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases cmd with
    | refresh ws j => simp only [refreshActsOnT_eq hT]; rfl
    | conflicts j => simp only [conflictsActsT_eq hT]; rfl
    | resolve ids ws it rd j => simp only [itemsT_eq hT]; rfl
    | _ => simp only

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnGT (prov : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (S : Snap) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGT (prov && hotGate st) rows cmd inp S.o S.l st

/-- The daemon's plan with the flagged landings from the table `rows` (C27-M (b)). -/
def planOnGT (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) : Req → Snap → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnGT prov rows cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOn now r S

/-- **With the snapshot's table it is the plan from the head source** (and so,
by `planOnGH_eq` and `planOnG_eq`, `planOn`'s). The table is needed only when
the hot gate holds. -/
theorem planOnGT_eq (prov : Bool) (rows : List (ChangeId × List Flag)) {S : Snap}
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnGT prov rows now req S = planOnGH prov now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnGT, planOnGH, agentOnGT, agentOnGH]
    cases hs : S.st with
    | error e => rfl
    | ok st => dsimp only; rw [runAOnGT_eq _ (hT st hs)]
  | _ => rfl

theorem planOnGT_error (prov : Bool) (rows : List (ChangeId × List Flag)) {S : Snap} {e : String}
    (h : S.st = .error e) (now : Nat) (r : Req) : (planOnGT prov rows now r S).batch = none := by
  rw [planOnGT_eq prov rows (fun st hs => by rw [h] at hs; cases hs)]
  exact planOnGH_ok prov now r S e h

theorem planOnGT_ok (prov : Bool) (rows : List (ChangeId × List Flag)) : MkOK (planOnGT prov rows) :=
  fun now req _ _ h => planOnGT_error prov rows h now req

/-- The requests whose plan reads the table: `conflicts`, `resolve`, `refresh`. -/
def usesRows : Req → Bool
  | .agent (.conflicts ..) _ | .agent (.resolve ..) _ | .agent (.refresh ..) _ => true
  | _ => false

/-- Any other request's plan does not read the table. -/
theorem planOnGT_other (prov : Bool) (rows : List (ChangeId × List Flag)) (S : Snap) (now : Nat) (req : Req)
    (h : usesRows req = false) : planOnGT prov rows now req S = planOnGH prov now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnGT, planOnGH, agentOnGT, agentOnGH]
    cases S.st with
    | error e => rfl
    | ok st =>
      dsimp only
      cases hh : (prov && hotGate st) with
      | false => rfl
      | true =>
        cases cmd <;> simp_all [usesRows, runAOnGT]
  | _ => rfl

/-- **The machine plans only on its snapshot.** Two planners that agree on the
snapshot of a waiting state take the same step from it; so a daemon that plans
each landing with `planOnGT prov rows`, `rows` that snapshot's table, steps as
`planOnGH prov` does (`planOnGT_eq`). -/
theorem dNext_congr {mk mk' : Nat → Req → Snap → Plan} {s : DState}
    (h : ∀ c S0 pend begun, s = .wal c (some S0) pend begun → ∀ now req, mk now req S0 = mk' now req S0) :
    dNext mk s = dNext mk' s := by
  cases s with
  | wal c S pend begun =>
    cases hw : Crash.walNext c with
    | recv k =>
      cases S with
      | none => simp only [dNext, hw]
      | some S0 =>
        have e := h c S0 pend begun rfl
        cases pend with
        | none => simp only [dNext, hw, e]
        | some p => simp only [dNext, hw]; cases begun <;> rfl
    | emit o k => simp only [dNext, hw]; cases o <;> rfl
    | _ => simp only [dNext, hw]
  | _ => rfl

end Mochi.Remote
