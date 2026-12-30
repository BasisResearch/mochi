import Mochi.Impl.Fast.SnapshotFast
import Mochi.Impl.Agent.PathCache
import Mochi.Fields.Board
import Mochi.Impl.Agent.Engine
import Mochi.Impl.Agent.Dropped
import Mochi.Impl.Agent.TreeReportsFast
import Mochi.Impl.Agent.Expand
import Mochi.Impl.Agent.Queue
import Mochi.Impl.Agent.Decls
import Mochi.Impl.Agent.P4
import Mochi.Impl.Fast.LoadAppend
import Mochi.Facts.Land
import Mochi.Impl.Agent.Report
import Mochi.Fields.Three
import Mochi.Fields.Lake
import Mochi.Impl.Agent.BuildGraph
import Mochi.Forge.Thin
import Mochi.Impl.Agent.TopWriters

/-!
# C13: the agent workflow commands, as a pure function

Arm C of `docs/experiment-plan.md` (and `docs/c13-spec.md`, part 2): each agent
works in its own workspace checked out from a base, lands through the proved
landing engine, and hands conflicts and stale flags to a resolver. Every
command is non-interactive, has `--json` output (exactly one JSON object on
stdout), and stable exit codes (`docs/agent-workflow.md`).

* `mochi workspace new NAME --base N|head`: write the files of landed change
  `N` (or of the head) into the new directory `ws/NAME`, and record the base
  in `ws/NAME/.mochi/base`. A conflicted file is written as one side, with
  every side under `ws/NAME/.mochi/conflicts/` (display data).
* `mochi workspace rm NAME`: remove `ws/NAME`.
* `mochi land WS`: record the workspace as a change on its base whose read set
  is the captured reads (`ws/NAME/.mochi/reads`) plus any `--read`, land it,
  and report the landing's flags from the engine (`landReport`). Landing never
  blocks.
* `mochi conflicts`: the open items: conflicted files on `main` (`F<inode>`,
  the forge's `conflicts` query) and flagged landings (`L<change>`,
  `Agent.flagged`), each open or resolved.
* `mochi resolve ID... --workspace WS`: land the resolver's workspace, as
  `land` does, and report whether each named item is now resolved.

Every landing and resolution appends lines to the repository's event log
`.mochi/events.jsonl` (part 4): JSON objects built here from the engine's
report, with the shell's clock. They are messages (`appendAfter`): performed
once the command's batch is durable.

`land`/`resolve` are, on the store files, exactly `mochi snapshot --on BASE`
followed by `mochi merge` (`Agent/CliProof.lean`: `land_store`), so every
theorem about repositories built by `mochi` commands applies.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-! ## The store as the engine and the forge see it -/

/-- The changes of a fast state in store order, expanded (`Src.ofF`'s store:
`storeOfF_eq`). -/
def storeOf (st : FState) : List (Change R) := storeOfF st

def mainOf (st : FState) : List ChangeId := st.main.toList

/-! ## Commands -/

inductive ACmd where
  | wsNew (name : String) (base : Option ChangeId) (json : Bool)
  /-- C31-G7-head-view: `workspace new NAME --base head --view`, a read-only
  checkout of main's merged heads that lands no merge change. Never a write:
  `HeadView.headView_no_append`. -/
  | wsView (name : String) (json : Bool)
  | wsRm (name : String) (json : Bool)
  | land (ws : String) (agent : Option String) (intent : String) (rd : List (List String)) (json : Bool)
  | resolve (ids : List String) (ws : String) (intent : String) (rd : List (List String)) (json : Bool)
  | conflicts (json : Bool)
  /-- C14 P6: the open `sorry` obligations and their holders. -/
  | obligations (json : Bool)
  | claim (o : String) (ws : String) (json : Bool)
  | release (o : String) (ws : String) (json : Bool)
  /-- Move the workspace onto the head, keeping its edits (`refreshActs`). -/
  | refresh (ws : String) (json : Bool)
  /-- What the workspace holds that its base change does not (`statusActs`). -/
  | status (ws : String) (json : Bool)

/-- What the shell reads for a command (it decides nothing). -/
structure Input where
  /-- The walk of the workspace directory (`.mochi` not entered). -/
  files : List (List String × Bytes) := []
  /-- `WS/.mochi/base` (empty if absent). -/
  base : Bytes := []
  /-- `WS/.mochi/reads`, written by the read-set capture (empty if absent). -/
  reads : Bytes := []
  /-- `.mochi/pinned`: the proof gate's policy (C17; empty if absent, and
  then the gate is off). -/
  pinned : Bytes := []
  /-- The modes of the workspace's files that are NOT plain files, as the walk reported them
  (C27-R-modes-land): `none` when the walk did not report modes at all -- an older client, or a
  command that does not read them -- which is NOT the same as "every file is plain", because a
  landing that took absence for plainness would drop every executable bit on main. -/
  modes : Option (List (List String × Tree.Kind)) := none
  /-- `.mochi/facts`: the elaborated facts of `main`, written by `leanfacts`
  (empty if absent). -/
  facts : Bytes := []
  /-- `WS/.mochi/facts`: the elaborated facts of the workspace, written by
  `leanfacts write WS` (empty if absent). -/
  wsFacts : Bytes := []
  /-- `land`/`resolve` with the Linux capture: the workspace-relative name of the
  barrier the read set was cut at (`ReadHook.capturedReads`), else empty. A landing
  records it in `WS/.mochi/start`, so the next landing's reads start there
  (`ReadCapture.sliceReadSet`). -/
  mark : String := ""
  /-- C15b: `WS/.mochi/imports`, Lake's import graph of the workspace, written
  by `tools/lake_imports.sh` (empty if absent, and then no build-graph reads). -/
  imports : Bytes := []
  /-- The shell's clock: milliseconds since the Unix epoch. -/
  now : Nat := 0

/-- A workspace argument: a name means `ws/NAME`; anything with a `/` is a path. -/
def wsDir (ws : String) : String := if ws.contains '/' then ws else "ws/" ++ ws

/-- The workspace id recorded in changes and events: the directory's last component. -/
def wsId (ws : String) : String := ((splitPath ws).getLast?).getD ws

/-- A workspace name: letters, digits, `.`, `_`, `-`; not `.` or `..`. -/
def validWsName (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && n.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- The directory a command walks and reads the base and reads of, if any. -/
def ACmd.dir? : ACmd → Option String
  | .wsNew n .. => some (wsDir n)
  | .wsView n _ => some (wsDir n)
  | .wsRm n _ => some (wsDir n)
  | .land ws .. => some (wsDir ws)
  | .resolve _ ws .. => some (wsDir ws)
  | .refresh ws _ => some (wsDir ws)
  | .status ws _ => some (wsDir ws)
  | .conflicts _ | .obligations _ | .claim .. | .release .. => none

def ACmd.json : ACmd → Bool
  | .wsNew _ _ j | .wsView _ j | .wsRm _ j | .land _ _ _ _ j | .resolve _ _ _ _ j | .conflicts j
  | .obligations j | .claim _ _ j | .release _ _ j | .refresh _ j | .status _ j => j

/-- `mochi workspace new NAME --base N|head | workspace rm NAME |
land [--agent A] [--intent I] [--read PATH]... WS | conflicts |
resolve ID... --workspace WS [--intent I] [--read PATH]...`, each with `--json`. -/
def parseA (args : List String) : Option ACmd :=
  let json := args.contains "--json"
  let args := args.filter (· != "--json")
  match args with
  -- C31-G7-head-view: `--base head --view` is `--base head` without the merge.
  -- Only on `--base head`: a numbered base needs no merge, so a view of one would
  -- be a workspace nothing can land from for no reason.
  | ["workspace", "new", n, "--base", "head", "--view"] => some (.wsView n json)
  | ["workspace", "new", n, "--base", "head"] => some (.wsNew n none json)
  | ["workspace", "new", n, "--base", b] => b.toNat?.map fun k => .wsNew n (some k) json
  | ["workspace", "rm", n] => some (.wsRm n json)
  | ["conflicts"] => some (.conflicts json)
  | ["obligations"] => some (.obligations json)
  | ["claim", o, "--workspace", w] => some (.claim o w json)
  | ["release", o, "--workspace", w] => some (.release o w json)
  | ["refresh", w] => some (.refresh w json)
  | ["workspace", "status", w] => some (.status w json)
  | "land" :: rest =>
    let rec go (ag : Option String) (it : String) (rd : List (List String)) : List String → Option ACmd
      | "--agent" :: a :: r => go (some a) it rd r
      | "--intent" :: i :: r => go ag i rd r
      | "--read" :: q :: r => go ag it (rd ++ [splitPath q]) r
      | [ws] => some (.land ws ag it rd json)
      | _ => none
    go none "" [] rest
  | "resolve" :: rest =>
    let rec goR (ids : List String) (ws : Option String) (it : String) (rd : List (List String)) :
        List String → Option ACmd
      | "--workspace" :: w :: r => goR ids (some w) it rd r
      | "--intent" :: i :: r => goR ids ws i rd r
      | "--read" :: q :: r => goR ids ws it (rd ++ [splitPath q]) r
      | [] => match ws, ids with
        | some w, _ :: _ => some (.resolve ids w it rd json)
        | _, _ => none
      | x :: r => if x.startsWith "--" then none else goR (ids ++ [x]) ws it rd r
    goR [] none "" [] rest
  | _ => none

def usageA : String :=
  "usage: mochi workspace new NAME --base N|head [--view] [--from WS] | workspace rm NAME | " ++
  "land [--agent A] [--intent I] [--read PATH]... WS | conflicts [--all] | " ++
  "resolve ID... --workspace WS [--intent I] [--read PATH]... | obligations | " ++
  "claim O --workspace WS | release O --workspace WS | refresh WS | workspace status WS   (each with --json) | " ++
  "search WORDS... | blame PATH | history PATH | log [-n N] | show N|PATH (these five with --remote; the tree is the forge's: GET URL/api/forge/tree/DIR)\n"

/-! ## Exit codes -/

def exitOk : Nat := 0
def exitFailed : Nat := 1
def exitUsage : Nat := 2
def exitFlagged : Nat := 3
def exitOpen : Nat := 4
def exitUnresolved : Nat := 5

/-! ## Workspace bases -/

inductive Base where
  /-- Landed change `N`: land as `snapshot --on N`, then `merge`. -/
  | change (n : ChangeId)
  /-- The head, when `main`'s frontier was this: land as `snapshot` on the head. -/
  | head (frontier : List ChangeId)
  deriving DecidableEq

def baseFile (dir : String) : String := dir ++ "/.mochi/base"
def readsFile (dir : String) : String := dir ++ "/.mochi/reads"
/-- The read capture's start mark of the workspace: the workspace-relative name of
the file whose open by `mochi` (in the capture log) starts its next read set. -/
def startFile (dir : String) : String := dir ++ "/.mochi/start"
/-- Written (empty) by `workspace new`: its open is the new workspace's first start
mark, so a re-created workspace does not inherit its predecessor's reads. -/
def createdMark : String := ".mochi/created"

/-- `.mochi/pinned`: the proof gate's policy (C17). -/
def pinnedFile : String := ".mochi/pinned"

/-- `.mochi/facts`: the elaborated facts of `main` (C17). -/
def factsFile : String := ".mochi/facts"

/-- `WS/.mochi/facts`: the elaborated facts of a workspace (C17). -/
def wsFactsFile (dir : String) : String := dir ++ "/.mochi/facts"

/-- `WS/.mochi/imports`: Lake's import graph of a workspace (C15b). -/
def importsFile (dir : String) : String := dir ++ "/.mochi/imports"
def eventsFile : String := ".mochi/events.jsonl"

def Base.render : Base → String
  | .change n => s!"{n}\n"
  | .head fr => "head" ++ String.join (fr.map fun i => s!" {i}") ++ "\n"

def Base.parse (b : Bytes) : Option Base :=
  match String.fromUTF8? b.toByteArray with
  | none => none
  | some s =>
    match (s.splitOn " ").map (·.trimAscii.toString) |>.filter (· != "") with
    | ["head"] => some (.head [])
    | "head" :: ns => (ns.mapM String.toNat?).map .head
    | [n] => n.toNat?.map .change
    | _ => none

def Base.toJ : Base → J
  | .change n => .num n
  | .head fr => .obj [("head", .arr (fr.map .num))]

/-- The captured read set: one workspace-relative path per line. -/
def parseReads (b : Bytes) : List (List String) :=
  match String.fromUTF8? b.toByteArray with
  | none => []
  | some s => ((s.splitOn "\n").map splitPath).filter (· ≠ [])

/-! ## Actions -/

/-- A write, unless it would name a store file (then a refusal). -/
def safeWrite (f : String) (b : Bytes) : Action :=
  if f = objFile ∨ f = logFile then .err s!"refusing to write {f}\n" else .write f b

def underDir (dir : String) (p : List String) : String := dir ++ "/" ++ pathStr p

/-- Directories to make before writing a file at `p` under `dir`. -/
def mkParent (dir : String) (p : List String) : Action := .mkdir (underDir dir p.dropLast)

def outJ (j : J) : Action := .out (String.ofList (j.enc ++ ['\n'])).toUTF8.toList

/-- One event log line. -/
def event (now : Nat) (kind : String) (fields : List (String × J)) : Action :=
  .appendAfter eventsFile (String.ofList ((J.obj (("ts", .num now) :: ("event", .str kind) :: fields)).enc ++ ['\n'])).toUTF8.toList

/-- A failure: the message (text or JSON) and exit code 1. -/
def failA (json : Bool) (msg : String) : List Action :=
  if json then [outJ (.obj [("ok", .bool false), ("error", .str msg), ("exit", .num exitFailed)]), .exit exitFailed]
  else [.err (msg ++ "\n"), .exit exitFailed]

/-- How a read or written key is shown: a file by its path on `main`, or, when
it is not a live file there (conflicted tree, removed or re-created file), by
its last known path. -/
def showKey (src : Repo.Src) : Path → String
  | [] => "(the directory tree)"
  | ["f", n] => match n.toNat? with
    | some f => match Api.pathOf src f with
      | some p => pathStr p
      | none => match lastPath src.tree (src.tree.length + 1) f with
        | some p => pathStr p
        | none => s!"(file {f})"
    | none => "/".intercalate ["f", n]
  | p => "/".intercalate p

def flagName : Flag → String
  | .clean => "clean" | .stale => "stale" | .conflicted => "conflicted"

def showFlags (fs : List Flag) : String := " ".intercalate (fs.map flagName)

def agentOf (S : List (Change R)) (i : ChangeId) : String :=
  ((S.find? (·.id == i)).map (·.info.agent)).getD ""

def changeLabel (S : List (Change R)) (i : ChangeId) : String :=
  match S.find? (·.id == i) with
  | some c => s!"change {i} (by {c.info.agent}{if c.info.intent.isEmpty then "" else ": " ++ c.info.intent})"
  | none => s!"change {i}"

/-! ## Landing reports -/

/-- C27: whether the head's content at key `p` is clean, read off the loaded
state (no replay): the tree flattens, or the lines flatten.
`headClean_iff` (`Agent/FastReport.lean`): on a twin store, for the tree and
files, exactly when the reference content there is clean. -/
def headClean (st : FState) : Path → Bool
  | [] => (TreeK.flatten ⟨(st.head.get treePath).treeOps.toList⟩).isSome
  | p@(_ :: _) => (FL.flatten st.env (st.head.get p).asLines).isSome

/-- The change with id `cid`, expanded, without expanding the store
(`changeOf_eq`). -/
def changeOf (st : FState) (cid : ChangeId) : Option (Change R) :=
  ((st.storeOrder.toList.filterMap fun i => st.changes[i]?).find? (·.id == cid)).map (expandF st)

/-- `staleBy` testing first whether `c` read anything `c'` wrote, so the
reachability (`reachB`) is computed only for those (`staleByF_eq`). -/
def staleByF (S : List (Change R)) (M : List ChangeId) (c : Change R) : List (ChangeId × List Path) :=
  (S.filter fun c' => decide (c'.id ∈ M)).filterMap fun c' =>
    if c.reads.filter (· ∈ c'.writes) ≠ [] ∧ c'.id ≠ c.id ∧ reachB (depPairs S) c.id c'.id = false then
      some (c'.id, c.reads.filter (· ∈ c'.writes))
    else none

def staleByFCached (S : List (Change R)) (M : List ChangeId) (c : Change R) : List (ChangeId × List Path) :=
  let es := depPairs S
  let q := sidePast (adjOf es) (S.length + 1) c.id
  let main := Std.HashSet.ofList M
  (S.filter fun d => main.contains d.id).filterMap fun d =>
    if c.reads.filter (· ∈ d.writes) ≠ [] ∧ d.id ≠ c.id ∧ sideHas es q d.id = false then
      some (d.id, c.reads.filter (· ∈ d.writes))
    else none

theorem staleByFCached_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleByFCached S M c = staleByF S M c := by
  have hm (i : Nat) : (Std.HashSet.ofList M).contains i = decide (i ∈ M) := by
    rw [Std.HashSet.contains_ofList]
    exact Bool.eq_iff_iff.2 (by simp)
  simp only [staleByFCached, staleByF, hm, sideHas_eq, reachA_eq]
@[csimp] theorem staleByF_eq_cached : @staleByF = @staleByFCached := by
  funext S M c
  exact (staleByFCached_eq S M c).symm

/-- The flags of a landing, as the engine lists them (`Landing.flags`). -/
def flagList (stale conflicted : Bool) : List Flag :=
  (if stale then [.stale] else []) ++ (if conflicted then [.conflicted] else []) ++
    (if !stale && !conflicted then [.clean] else [])

/-- The report on the landing of `cid`, the last change on `main` of the loaded
state `st` (C27: no replay of the store). Its stale witnesses are `staleBy`
over the store without op pasts; its conflicted paths are the paths `cid`
writes whose content on the head is not clean (`headClean`); its flags
follow. `reportDataF_spec` (`CliProof.lean`): they are the spec's, as
`reportData_spec` says of `reportDataOn`. -/
def reportDataOnF (st : FState) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  let M := mainOf st
  if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match changeOf st cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := staleByF (Forge.Thin.storeOfT st) M.dropLast (Forge.Thin.thin c)
    let cf := (keys c).filter fun p => !headClean st p
    .ok (st, c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

/-- The engine's report on the landing of `cid`, the last change on `main` of
the store `o`/`l`: replay the store with `main` as it was before, and land
`cid` through the engine. -/
def reportDataOn (st : FState) (cid : ChangeId) : Except String (FState × Change R × Report) :=
    let S := storeOf st
    let M := mainOf st
    if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
    match S.find? (·.id == cid) with
    | none => .error s!"change {cid} is missing"
    | some c =>
      match landReport S M.dropLast c with
      | .error _ => .error "internal error: the landing engine refused the store"
      | .ok (_, r) => .ok (st, c, r)

/-- `reportDataOn` on the store `o`/`l`, loaded. -/
def reportData (o l : Bytes) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  match FState.load o l with
  | .error e => .error e
  | .ok st => reportDataOn st cid

/-- `reportDataOnF` on the store `o`/`l`, loaded. -/
def reportDataF (o l : Bytes) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  match FState.load o l with
  | .error e => .error e
  | .ok st => reportDataOnF st cid

/-- The landing report, as text. -/
def reportLines (src : Repo.Src) (S : List (Change R)) (r : Report) : List Action :=
  [say s!"flags: {showFlags r.flags}\n"] ++
  r.staleBy.map (fun (i, ps) =>
    say s!"stale: {changeLabel S i} wrote {", ".intercalate (ps.map (showKey src))}, which this change read without seeing it\n") ++
  r.conflicts.map fun p => say s!"conflicted: {showKey src p}\n"

def staleJ (src : Repo.Src) (S : List (Change R)) (wit : List (ChangeId × List Path)) : J :=
  .arr (wit.map fun (i, ps) => .obj [("change", .num i), ("workspace", .str (agentOf S i)),
    ("paths", .arr (ps.map fun p => .str (showKey src p)))])

/-- The report's fields, for JSON and the event log. -/
def reportJ (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) : List (String × J) :=
  [("change", .num c.id), ("flags", .arr (r.flags.map fun f => .str (flagName f))),
   ("stale", staleJ src S r.staleBy),
   ("conflicts", .arr (r.conflicts.map fun p => .str (showKey src p))),
   ("reads", .arr (c.reads.map fun p => .str (showKey src p)))]

/-- The events of a landing: the landing, one per flag, one per conflicted path. -/
def landEvents (now : Nat) (ws : String) (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    List Action :=
  [event now "land" (("workspace", .str ws) :: reportJ src S c r)] ++
  (r.flags.filter (· != .clean)).map (fun f => event now "flag"
    [("workspace", .str ws), ("change", .num c.id), ("flag", .str (flagName f)),
     ("stale", if f == .stale then staleJ src S r.staleBy else .arr [])]) ++
  r.conflicts.map fun p => event now "conflict"
    [("workspace", .str ws), ("change", .num c.id), ("path", .str (showKey src p))]

/-! These substitutions must precede the reply callers in this module. The hot
`ReportPaths` module is imported after those callers (and after LandHB), so its
equalities cannot update their compiled calls. Keep the existing report bodies
and statements intact; bind the same live-file enumeration once per report. -/
namespace ReportEarly

def showWith (src : Repo.Src) (fo : Option (List (Nat × List String))) : Path → String
  | [] => "(the directory tree)"
  | ["f", n] => match n.toNat? with
    | some f => match fo.bind (fun fs => fs.lookup f) with
      | some p => pathStr p
      | none => match lastPath src.tree (src.tree.length + 1) f with
        | some p => pathStr p
        | none => s!"(file {f})"
    | none => "/".intercalate ["f", n]
  | p => "/".intercalate p

theorem showWith_eq (src : Repo.Src) : showWith src (Repo.files src) = showKey src := by
  funext p
  unfold showWith showKey Api.pathOf
  rfl

def staleWith (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (S : List (Change R)) (wit : List (ChangeId × List Path)) : J :=
  .arr (wit.map fun (i, ps) => .obj [("change", .num i), ("workspace", .str (agentOf S i)),
    ("paths", .arr (ps.map fun p => .str (showWith src fo p)))])

theorem staleWith_eq (src : Repo.Src) (S : List (Change R)) (wit : List (ChangeId × List Path)) :
    staleWith src (Repo.files src) S wit = staleJ src S wit := by
  simp only [staleWith, staleJ, showWith_eq]

def reportWith (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (S : List (Change R)) (c : Change R) (r : Report) : List (String × J) :=
  [("change", .num c.id), ("flags", .arr (r.flags.map fun f => .str (flagName f))),
   ("stale", staleWith src fo S r.staleBy),
   ("conflicts", .arr (r.conflicts.map fun p => .str (showWith src fo p))),
   ("reads", .arr (c.reads.map fun p => .str (showWith src fo p)))]

theorem reportWith_eq (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    reportWith src (Repo.files src) S c r = reportJ src S c r := by
  simp only [reportWith, reportJ, staleWith_eq, showWith_eq]

def report (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) : List (String × J) :=
  reportWith src (Repo.files src) S c r

def events (now : Nat) (ws : String) (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    List Action :=
  let fo := Repo.files src
  [event now "land" (("workspace", .str ws) :: reportWith src fo S c r)] ++
  (r.flags.filter (· != .clean)).map (fun f => event now "flag"
    [("workspace", .str ws), ("change", .num c.id), ("flag", .str (flagName f)),
     ("stale", if f == .stale then staleWith src fo S r.staleBy else .arr [])]) ++
  r.conflicts.map fun p => event now "conflict"
    [("workspace", .str ws), ("change", .num c.id), ("path", .str (showWith src fo p))]

end ReportEarly

@[csimp] theorem reportJ_eq_early : @reportJ = @ReportEarly.report := by
  funext src S c r
  exact (ReportEarly.reportWith_eq src S c r).symm

@[csimp] theorem landEvents_eq_early : @landEvents = @ReportEarly.events := by
  funext now ws src S c r
  simp only [ReportEarly.events, landEvents, ReportEarly.reportWith_eq,
    ReportEarly.staleWith_eq, ReportEarly.showWith_eq]

#print axioms reportJ_eq_early
#print axioms landEvents_eq_early

def landExit (r : Report) : Nat := if r.flags == [.clean] then exitOk else exitFlagged

/-- The three actions of a successful snapshot (both appends, then the message). -/
def snapAppends : List Action → Bool
  | [.append f _, .append g _, .out _] => f == objFile && g == logFile
  | _ => false

/-- **The tail of every land reply's JSON object**: what the reply claims about itself,
then its exit. EIGHTEEN reply builders end with this and are proved equal to one another,
so a new field here used to cost eighteen identical edits -- and getting one of them wrong
does not fail where the edit was, it breaks an `rfl` between two builders somewhere else
(C27-R-reply-committed-field). One definition, so the next reply field costs one edit.

`committed` is the one B needs: whether anything reached the store. Reaching a land reply
at all means the batch succeeded, and `land_commits_on_success` proves the command's own
action list really did append -- so this is a claim the planner cannot make without having
earned it, which is what C27-R-bug-audit asked for. -/
def replyTail (code : Nat) : List (String × J) :=
  [("committed", .bool true), ("exit", .num code)]

/-- Drop stdout messages (with `--json`, stdout carries only the JSON object). -/
def noOut (json : Bool) (acts : List Action) : List Action :=
  if json then acts.filter fun a => match a with | .out _ => false | _ => true else acts

/-- **Commit the merge only if what it was for succeeded.** A `mergeHeads` batch is built
before the step it is for has decided, and `refresh`, `claim` and `release` put it in the
reply either way: a refusal then moved `main` while telling the agent its workspace was
unchanged, and the batch's own "change N landed" was printed although nothing had landed
(C27-R-refresh-refusal-writes, found by `tools/fuzz`). On any exit but `exitOk` the batch is
dropped whole -- no append and no print -- so the refusal says what happened. -/
def mergeThen (json : Bool) (a1 r : List Action) : List Action :=
  if exitOf r == some exitOk then noOut json a1 ++ r else r

/-- The error messages of actions, joined. -/
def errText (acts : List Action) : String :=
  String.join (acts.filterMap fun a => match a with | .err m => some m.trimAscii.toString | _ => none)

/-! ## Workspaces -/

/-- The sides of a conflicted file: each landed change writing it that no
other such change has in its past, with the file's text in its snapshot. -/
def sides (st : FState) (f : Tree.Inode) : List (ChangeId × Bytes) :=
  let S := storeOf st
  let ws := (S.filter fun c => decide (c.id ∈ mainOf st) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB (depPairs S) j i
  top.filterMap fun i => ((st.changeView i).fileLines f).map fun ls => (i, joinLines (ls.map (·.2)))

/-- `sides` on the thin store (`Forge.Thin.storeOfT`: no op's past). Which changes
write `f`, and which of them have another in their past, reads only ids, dependencies
and written paths, so it is `sides` (`sides_eq_sidesT`). C27-P2: `storeOf st` is a full
copy of the store with every op's past, 5-7 GB on production's, built for each
conflicted file a checkout, a landing's reply or a refresh writes; the thin store is
a fraction of that. -/
def sidesT (st : FState) (f : Tree.Inode) : List (ChangeId × Bytes) :=
  let S := Forge.Thin.storeOfT st
  let ws := (S.filter fun c => decide (c.id ∈ mainOf st) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB (depPairs S) j i
  top.filterMap fun i => ((st.changeView i).fileLines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem depPairs_map_thin (S : List (Change R)) : depPairs (S.map Forge.Thin.thin) = depPairs S := by
  simp only [depPairs, List.flatMap_map]; rfl

/-- **The sides from the thin store are the sides**; the compiler runs `sides` as
`sidesT` everywhere after this point (checkout, the landing reply, refresh, the site). -/
@[csimp] theorem sides_eq_sidesT : @sides = @sidesT := by
  funext st f
  unfold sides sidesT
  rw [Forge.Thin.storeOfT_eq]
  simp only [depPairs_map_thin, List.filter_map, List.map_map, Function.comp_def, Forge.Thin.writes_thin]
  rfl

/-- Cache writer reachability once before selecting the same ordered sides. -/
def sidesTCached (st : FState) (f : Tree.Inode) : List (ChangeId × Bytes) :=
  let S := Forge.Thin.storeOfT st
  let ws := (S.filter fun c => decide (c.id ∈ mainOf st) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := topWritersF (depPairs S) (S.length + 1) ws
  top.filterMap fun i => ((st.changeView i).fileLines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesTCached_eq (st : FState) (f : Tree.Inode) : sidesTCached st f = sidesT st f := by
  simp only [sidesTCached, sidesT, topWritersF_eq]

@[csimp] theorem sidesT_eq_cached : @sidesT = @sidesTCached := by
  funext st f
  exact (sidesTCached_eq st f).symm

/-- The writes for one live file: its text, or (conflicted) one side, with
every side under `.mochi/conflicts/`. -/
def fileActs (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) : List Action :=
  let (f, p) := x
  match v.fileLines f with
  | some ls => [mkParent dir p, safeWrite (underDir dir p) (joinLines (ls.map (·.2)))]
  | none =>
    let sd := sides st f
    [mkParent dir p, safeWrite (underDir dir p) ((sd.head?.map (·.2)).getD [])] ++
      sd.flatMap fun (i, b) =>
        [mkParent dir (".mochi" :: "conflicts" :: p),
         safeWrite (underDir dir (".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.{i}"])) b]

def checkoutOut (json : Bool) (ws dir : String) (marker : Base) (n : Nat) (conflicted : List (List String)) :
    List Action :=
  if json then
    [outJ (.obj [("ok", .bool true), ("workspace", .str ws), ("path", .str dir),
      ("base", marker.toJ), ("files", .num n),
      ("conflicted", .arr (conflicted.map fun p => .str (pathStr p))), ("exit", .num exitOk)])]
  else [say s!"workspace {ws} at {dir} with {n} files (base: {marker.render.trimAscii})\n"] ++
    conflicted.map fun p => say (s!"conflicted: {pathStr p} (sides in {dir}/.mochi/conflicts/)\n" ++
      s!"  {pathStr p} is conflicted on main: this workspace has its first side only. A landing that " ++
      "writes it replaces every side, so leave it alone unless you are resolving it (C31-G11).\n")

/-- `WS/.mochi/modes`: what the checkout could not say in actions. -/
def modesFile (dir : String) : String := dir ++ "/.mochi/modes"

/-- The modes of the files a checkout writes: one line per file that is not a plain file,
`exe PATH` or `link PATH`, in checkout order, and nothing at all when every file is plain
(C27-R-modes). Setting the executable bit and making a symlink are not in the `Action`
vocabulary -- putting them there would cross the daemon-to-client wire and move ~248
statements that mention `Action` -- so the checkout WRITES WHAT IT MEANS and the trusted shell
applies it, the way `Cas.materialize` already places a blob (docs/TCB.md). A file whose mode two
changes dispute (`modeConflict`) gets no line: it checks out as a plain file and `mochi
conflicts` names the dispute. -/
def modesText (ops : List Tree.Op) (files : List (Tree.Inode × List String)) : Bytes :=
  files.flatMap fun (f, p) =>
    match Mochi.Impl.TreeK.modeOf ops f with
    | some .exe => s!"exe {pathStr p}\n".toUTF8.toList
    | some .link => s!"link {pathStr p}\n".toUTF8.toList
    | _ => []

/-- Advance the recorded checkout modes together with the byte marker, also
on an acknowledged retry. The workspace still has the submitting walk's modes.
Entries in the reserved metadata namespace never become checkout paths. -/
def landedModes (dir : String) (inp : Input) : List Action :=
  match inp.modes with
  | none => []
  | some ms =>
    let txt := ms.flatMap fun (p,k) =>
      if p.contains ".mochi" then [] else
      match k with
      | .exe => s!"exe {pathStr p}\n".toUTF8.toList
      | .link => s!"link {pathStr p}\n".toUTF8.toList
      | _ => []
    [safeWrite (modesFile dir) txt]

namespace ModeIndex
open Mochi.Impl.TreeK

/-- The existing grouping preserves the order of every inode's operations.
Running modeOf on that bucket keeps its causal and conflict checks intact. -/
def lookup (g : Std.HashMap Tree.Inode (List Tree.Op)) (f : Tree.Inode) : Option Tree.Kind :=
  modeOf (g.getD f []) f

theorem lookup_groups (ops : List Tree.Op) (f : Tree.Inode) :
    lookup (groups ops) f = modeOf ops f := by
  have h (o : Tree.Op) :
      ((o.inode == f && o.modeKind.isSome) && o.inode == f) =
      (o.inode == f && o.modeKind.isSome) := by
    cases o.inode == f <;> simp
  simp only [lookup, groups_get, modeOf, modeTargets, List.filter_filter, h]

@[noinline] def modesTextIndexed (ops : List Tree.Op) (files : List (Tree.Inode × List String)) :
    Bytes :=
  let g := groups ops
  files.flatMap fun (f, p) =>
    match lookup g f with
    | some .exe => s!"exe {pathStr p}\n".toUTF8.toList
    | some .link => s!"link {pathStr p}\n".toUTF8.toList
    | _ => []

@[csimp] theorem modesText_eq_indexed : @modesText = @modesTextIndexed := by
  funext ops files
  simp only [modesText, modesTextIndexed, lookup_groups]

#print axioms lookup_groups
#print axioms modesText_eq_indexed

end ModeIndex

/-- **What a refresh writes beside the workspace's files** (C27-R-refresh-drops-modes): the
new base marker and the modes of the base it moved to. A checkout writes both
(`checkoutActs`), and the shell runs `applyModes` after a refresh exactly as after a
checkout, so a refresh that writes only the marker leaves the OLD base's modes file in
place: every executable the new base carries is then on disk as a plain file, the walk
reports it as plain, and the next landing -- of anything, even an unrelated byte edit --
emits a mode op DROPPING the bit, with a clean reply. Every refresh branch of every twin
writes this one list, so the refresh has one answer to what it leaves behind, as the
land reply now has one tail. -/
def refreshMark (dir : String) (tops : List Tree.Op) (m : Base) : List Action :=
  let files := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  [safeWrite (baseFile dir) m.render.toUTF8.toList,
   safeWrite (modesFile dir) (modesText tops files)]

/-- Write view `v` into `dir` as a workspace on base `marker`. -/
def checkoutActs (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (marker : Base) : List Action :=
  let tops := (v.get treePath).treeOps.toList
  -- a conflicted tree too (`lenientTree`; the tree itself when clean, `lenientTree_clean`)
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let conflicted := (files.filter fun (f, _) => (v.fileLines f).isNone || (treeConflicts tops).contains f).map (·.2)
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActs st v dir) ++
    [safeWrite (baseFile dir) marker.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) (modesText tops files)] ++
    checkoutOut json ws dir marker files.length conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

/-- `checkoutActs` with the tree's conflicts computed once rather than once per file: on the
Cove import (1,271 files, the tree's whole history in its ops) the per-file `treeConflicts`
was most of a 209 s `workspace new` (C27-R). Compiled code uses it (`checkoutActs_eq`). -/
def checkoutActsF (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (marker : Base) : List Action :=
  let tops := (v.get treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let tc := treeConflicts tops
  let conflicted := (files.filter fun (f, _) => (v.fileLines f).isNone || tc.contains f).map (·.2)
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActs st v dir) ++
    [safeWrite (baseFile dir) marker.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) (modesText tops files)] ++
    checkoutOut json ws dir marker files.length conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

@[csimp] theorem checkoutActs_eq : @checkoutActs = @checkoutActsF := rfl

/-! ## Conflicts and resolution -/

/-- The path a key names on `main`: a live file's path, or, for a file that is
no longer live there (removed, or re-created by a resolve), its last known
path. `showKey` prints it (`showKey_keyPath`). -/
def keyPath (src : Repo.Src) : Path → Option (List String)
  | ["f", n] => match n.toNat? with
    | some f => match Api.pathOf src f with
      | some p => some p
      | none => lastPath src.tree (src.tree.length + 1) f
    | none => none
  | _ => none

/-- A key is a live file on `main`. -/
def liveKey (src : Repo.Src) : Path → Bool
  | ["f", n] => match n.toNat? with
    | some f => (Api.pathOf src f).isSome
    | none => false
  | _ => false

/-- A file read remains evidence at its last path after replacement.
A snapshot can also record checking that a path has disappeared. -/
def observedPath (lookup : Path → Option Path) (q : Path) : Option Path :=
  if q.head? == some "@absent" then some q.tail else lookup q

/-- Live files require the exact key. For a retired key, a review follows
its path across replacements. Causal coverage is checked by `resolvedBy`. -/
def Reread (src : Repo.Src) (reads : List Path) (k : Path) : Prop :=
  k ∈ reads ∨ (liveKey src k = false ∧ ∃ p q, keyPath src k = some p ∧ q ∈ reads ∧
    observedPath (keyPath src) q = some p)

def rereadB (src : Repo.Src) (reads : List Path) (k : Path) : Bool :=
  decide (k ∈ reads) || (!liveKey src k && match keyPath src k with
    | some p => reads.any fun q => observedPath (keyPath src) q == some p
    | none => false)

/-- A stale landing is resolved by a landed change that saw it and every
change it had not seen, and read again each path it was flagged on
(`Reread`: exact file or checked path after retirement). -/
def resolvedBy (src : Repo.Src) (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) : Option ChangeId :=
  ((S.filter fun r => decide (r.id ∈ M) && reachB (depPairs S) r.id c.id &&
    wit.all fun (j, ps) => reachB (depPairs S) r.id j && ps.all (rereadB src r.reads)).map (·.id)).head?

/-- The conflicted files on `main` that are live, with their paths (the forge's
`conflicts` query). -/
def conflictFiles (st : FState) : List (Nat × List String) :=
  (Repo.conflicts (srcOfF st)).filterMap fun f => (Api.pathOf (srcOfF st) f).map (f, ·)

/-- The conflicted files when the tree itself is conflicted (`conflictFiles`
then has no paths): the conflicted inodes `lenientTree` places, at those paths. -/
def conflictFilesLenient (st : FState) : List (Nat × List String) :=
  let src := srcOfF st
  match Repo.files src with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    (Repo.conflicts src).filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

/-- One item `mochi conflicts` lists. -/
structure Item where
  id : String
  isOpen : Bool
  json : J
  text : List String

def fileItem (f : Nat) (p : List String) : Item :=
  ⟨s!"F{f}", true, .obj [("id", .str s!"F{f}"), ("kind", .str "file"), ("path", .str (pathStr p)),
    ("open", .bool true)], [s!"F{f} conflicted file: {pathStr p}"]⟩

/-- What keeps a flagged landing open (C27-R-open-why): `stale` while its stale flag
is unresolved, then, if it is flagged conflicted, the ids of the conflicted files
it wrote (`cf`), of the dropped edits on files it wrote that include its own
(`dr`), and of the tree conflicts (`tc`) if it wrote the tree. A resolve must
name each `F` id to close it (`openBy_isEmpty`: it is open exactly when this is
not empty). -/
def openBy (fs : List Flag) (staleOpen : Bool) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (tc : List Nat) (c : Change R) : List String :=
  (if staleOpen then ["stale"] else []) ++
  (if Flag.conflicted ∈ fs then
    (cf.filter (fun (f, _) => fileKey f ∈ c.writes)).map (fun x => s!"F{x.1}") ++
    (dr.filter (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id)).map (fun x => s!"F{x.1}") ++
    (if treePath ∈ c.writes then tc.eraseDups.map (fun f => s!"F{f}") else [])
  else [])

theorem eraseDups_eq_nil' (l : List Nat) : l.eraseDups = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a t => simp [List.eraseDups_cons]

/-- **A landing is open exactly when something keeps it open**: `openBy` is empty
iff neither the stale nor the conflicted half of the item's `isOpen` holds. -/
theorem openBy_isEmpty (fs : List Flag) (staleOpen : Bool) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (tc : List Nat) (c : Change R) :
    (openBy fs staleOpen cf dr tc c).isEmpty =
      !(staleOpen || (Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
        dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
        (decide (treePath ∈ c.writes) && !tc.isEmpty)))) := by
  rw [Bool.eq_iff_iff]
  cases staleOpen <;> by_cases hc : Flag.conflicted ∈ fs <;> by_cases ht : treePath ∈ c.writes <;>
    simp [openBy, hc, ht, List.isEmpty_iff, List.filter_eq_nil_iff, eraseDups_eq_nil', and_assoc]

theorem openBy_congr (fs : List Flag) (so : Bool) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (tc : List Nat) {c c' : Change R} (hw : c.writes = c'.writes)
    (hi : c.id = c'.id) : openBy fs so cf dr tc c = openBy fs so cf dr tc c' := by
  unfold openBy; rw [hw, hi]

/-- The ids an item lists as keeping it open (`open_by`; none for an item without it). -/
def itemOpenBy (it : Item) : List String :=
  match it.json with
  | .obj kv => match kv.lookup "open_by" with
    | some (.arr xs) => xs.filterMap (fun | .str s => some s | _ => none)
    | _ => []
  | _ => []

/-- The text line saying what keeps a landing open. -/
def openByLine (i : ChangeId) (ob : List String) : List String :=
  if ob.isEmpty then [] else
    [s!"  open on: {", ".intercalate ob}" ++
      (if ob.any (· != "stale") then s!" (name each F id with L{i} in one mochi resolve)" else "")]

/-- A flagged landing: open while its stale flag is unresolved or a file it
wrote is still conflicted on `main`. -/
def landingItem (st : FState) (S : List (Change R)) (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleBy S (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolvedBy (srcOfF st) S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let src0 := srcOfF st
  let confOpen := Flag.conflicted ∈ fs && ((conflictFiles st ++ conflictFilesLenient st).any (fun (f, _) => fileKey f ∈ c.writes) ||
    (dropped src0).any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !(treeConflicts src0.tree).isEmpty))
  let isOpen := staleOpen || confOpen
  let src := srcOfF st
  let ob := openBy fs staleOpen (conflictFiles st ++ conflictFilesLenient st) (dropped src0) (treeConflicts src0.tree) c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJ src S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKey src))} unseen"⟩

/-- The text of the lines change `i` inserted into file inode `f` (at most 40). -/
def insertedLines (src : Repo.Src) (i : ChangeId) (f : Nat) : List String :=
  match src.store.find? (·.id == i) with
  | none => []
  | some c => ((lopsAt c (fileKey f)).filter Repo.isIns).take 40 |>.filterMap fun o =>
      (src.text o.id).map fun b => String.fromUTF8! ⟨b.toArray⟩

def pathOrInode (src : Repo.Src) (f : Nat) : String :=
  match lastPathOf src f with
  | some p => pathStr p
  | none => s!"(file {f})"

/-- A tree conflict on inode `f` (`treeConflicts`): open until the tree is clean. -/
def treeItem (src : Repo.Src) (f : Nat) : Item :=
  let p := pathOrInode src f
  ⟨s!"F{f}", true, .obj [("id", .str s!"F{f}"), ("kind", .str "tree"), ("path", .str p), ("open", .bool true)],
    [s!"F{f} tree conflict: {p} (two entries at one path, a file with no single place, or a removed directory); " ++
      s!"a workspace on main shows it (a second entry at one path as NAME~F<inode>): keep one, then mochi resolve F{f} --workspace WS"]⟩

/-- Edits to a removed file that no landing that saw them decided about
(`dropped`, `no_silent_drop`): open until a change that saw them removes the
file or rewrites its path. -/
def droppedItem (src : Repo.Src) (f : Nat) (cs : List ChangeId) : Item :=
  let p := pathOrInode src f
  ⟨s!"F{f}", true, .obj [("id", .str s!"F{f}"), ("kind", .str "dropped"), ("path", .str p),
      ("changes", .arr (cs.map .num)), ("workspaces", .arr (cs.map fun i => .str (agentOf src.store i))),
      ("lines", .arr (cs.map fun i => .arr ((insertedLines src i f).map .str))), ("open", .bool true)],
    [s!"F{f} dropped edits: {p} was removed or re-created by a landing that had not seen " ++
      ", ".intercalate (cs.map (changeLabel src.store)) ++
      s!", so their lines are in no file on main. In a workspace on main, put them back into {p} (or decide against them and edit {p}), then mochi resolve F{f} --workspace WS"] ++
    cs.flatMap fun i => s!"  lines change {i} added:" :: (insertedLines src i f).map ("  + " ++ ·)⟩

/-- Every item, or an error if the engine refuses the store. -/
def items (st : FState) : Except String (List Item) :=
  let S := storeOf st
  let M := mainOf st
  let src := srcWith st S
  match replay S M with
  | .error _ => .error "internal error: the landing engine refused the store"
  | .ok is =>
    .ok ((conflictFiles st ++ conflictFilesLenient st).map (fun (f, p) => fileItem f p) ++
      (treeConflicts src.tree).eraseDups.map (treeItem src) ++
      (dropped src).map (fun (f, cs) => droppedItem src f cs) ++
      (flagged is).filterMap fun (i, fs) => landingItem st S M i fs)

/-! ### `items`, with the store expanded once

`items` as written builds `srcOfF st` in `conflictFiles`, in
`conflictFilesLenient`, and twice more for each flagged landing. Each one
expands the whole store with every op's past, so that is a fresh copy of the
store per landing. On Mochi's main store (220 records) that is 2.7 GB per copy:
`conflicts` peaked at 9.6 GB on the box and `mochid` stopped (board D12).
`itemsWith st S` expands nothing itself. It takes the store already expanded
(`S`), builds the source once, and computes `main`'s conflicted files once for
all landings. `itemsWith_eq`: on `S = storeOf st` it is `items`, and the
compiler runs `items` as `itemsWith st (storeOf st)` (`items_eq_itemsF`). -/

/-- `conflictFiles` from a source already built: `conflictFiles st = conflictFilesOn (srcOfF st)`. -/
def conflictFilesOn (src : Repo.Src) : List (Nat × List String) :=
  (Repo.conflicts src).filterMap fun f => (Api.pathOf src f).map (f, ·)

/-- `conflictFilesLenient` from a source already built. -/
def conflictFilesLenientOn (src : Repo.Src) : List (Nat × List String) :=
  match Repo.files src with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    (Repo.conflicts src).filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

/-- `landingItem` with the source `src` and `main`'s conflicted files `cf`
(`conflictFiles st ++ conflictFilesLenient st`) given. -/
def landingItemOn (src : Repo.Src) (cf : List (Nat × List String)) (S : List (Change R))
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleBy S (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolvedBy src S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    (dropped src).any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf (dropped src) (treeConflicts src.tree) c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJ src S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKey src))} unseen"⟩

/-- `items` on the store `S` already expanded (`itemsWith_eq`: `S = storeOf st`). -/
def itemsWith (st : FState) (S : List (Change R)) : Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  match replay S M with
  | .error _ => .error "internal error: the landing engine refused the store"
  | .ok is =>
    let cf := conflictFilesOn src ++ conflictFilesLenientOn src
    .ok (cf.map (fun (f, p) => fileItem f p) ++
      (treeConflicts src.tree).eraseDups.map (treeItem src) ++
      (dropped src).map (fun (f, cs) => droppedItem src f cs) ++
      (flagged is).filterMap fun (i, fs) => landingItemOn src cf S M i fs)

def itemsF (st : FState) : Except String (List Item) := itemsWith st (storeOf st)

theorem conflictFilesOn_eq (st : FState) : conflictFilesOn (srcOfF st) = conflictFiles st := rfl

theorem conflictFilesLenientOn_eq (st : FState) :
    conflictFilesLenientOn (srcOfF st) = conflictFilesLenient st := rfl

theorem landingItemOn_eq (st : FState) (S : List (Change R)) (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landingItemOn (srcOfF st) (conflictFiles st ++ conflictFilesLenient st) S M i fs = landingItem st S M i fs := rfl

theorem itemsWith_eq (st : FState) : itemsWith st (storeOf st) = items st := by
  unfold itemsWith items
  simp only [srcWith_eq, conflictFilesOn_eq, conflictFilesLenientOn_eq, landingItemOn_eq]
  rfl

@[csimp] theorem items_eq_itemsF : @items = @itemsF := by
  funext st; exact (itemsWith_eq st).symm

/-- A successful query always succeeds. The open set is data. -/
def conflictListing (json : Bool) (its : List Item) : List Action :=
    (if json then
      [outJ (.obj [("ok", .bool true), ("items", .arr (its.map (·.json))),
        ("open", .arr ((its.filter (·.isOpen)).map fun it => .str it.id)), ("exit", .num exitOk)])]
    else if its.isEmpty then [say "nothing to resolve\n"]
    else its.flatMap fun it => it.text.map fun t => say (t ++ "\n")) ++ [.exit exitOk]

def conflictsActs (json : Bool) (st : FState) : List Action :=
  match items st with
  | .error e => failA json e
  | .ok its => conflictListing json its

/-! ## Landing -/

/-- Where a workspace lands: on change `N` (snapshot on it, then merge), or on
the head if the head is still the one it was checked out from. -/
def baseOn (st : FState) : Base → Option ChangeId × Bool
  | .change n => (some n, true)
  | .head fr => (none, decide (fr = st.frontier))

/-- `snapOn` for a landing that also sets modes: the folded change, beside `snapOn`. -/
def snapOnFolded (st : FState) (files : List (List String × Bytes)) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotFolded (mkWorkspace files) on ag it rd ms with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- The store part of a landing: `snapshot` the workspace (on `on`), and
`merge` the new change `cid` if it was only submitted. -/
def landStore (o l : Bytes) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := Fast.run (.snapshot dir on ag it rd) o l files
  if !snapAppends a1 then a1 else
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  a1 ++ (if on.isSome then Fast.run (.merge cid) d1.objs d1.log [] else [])

/-- `landStore` for a landing that also sets modes: ONE change with both, beside
`landStore`. The ops are chosen against the CONTENT-only batch by the caller
(`landingModesOf`), so they are the companion's own list and this only changes where they
are written. -/
def landStoreFolded (o l : Bytes) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := match FState.load o l with
    | .ok st => snapOnFolded st files on ag it rd ms
    | .error e => [.err (e ++ "\n")]
  if !snapAppends a1 then a1 else
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  a1 ++ (if on.isSome then Fast.run (.merge cid) d1.objs d1.log [] else [])

/-- C14 P4 before a landing on base `on`: the workspace with the theorems
`main` proved meanwhile (same statement) restored to the base, and those
theorems (`p4Rebase`). -/
def p4Files (o l : Bytes) (files : List (List String × Bytes)) (on : Option ChangeId) :
    List (List String × Bytes) × List (List String × String) :=
  match FState.load o l, on with
  | .ok st0, some b => if st0.mainSet.contains b then p4Rebase (st0.changeView b) st0.headView files else (files, [])
  | _, _ => (files, [])

/-- The span of lines `ids` of the file at `p` in change `c`'s own snapshot:
the serial order of its past and itself at that key (`Agent.spanSafe`). -/
def spanOf (st : FState) (c : Change R) (p : List String) (ids : List Nat) : List Nat :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => ids
  | some t =>
    match (liveFiles tops t).find? (·.2 == p) with
    | none => ids
    | some (f, _) =>
      let S := storeOf st
      let past := S.filter fun d => d.id == c.id || reachB (depPairs S) c.id d.id
      let ops : List Lines.Op := past.flatMap fun d => lopsAt d (fileKey f)
      spanSafe ops ids

/-- The lines of the live file at path `p` of view `v`, if the tree is clean. -/
def fileAt (v : FView) (p : List String) : Option (List Bytes) :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    match (liveFiles tops t).find? (·.2 == p) with
    | none => none
    | some (f, _) => (v.fileLines f).map (·.map (·.2))

/-- Shared lazy path index and contents for a single view. -/
structure FileCache where
  paths : Thunk (List (Tree.Inode × List String))
  values : Thunk (Std.HashMap (List String) (Unit → Option (List Bytes)))

def FileCache.lookup (c : FileCache) (p : List String) : Option (List Bytes) :=
  PathCache.lookup c.values p

def fileCache (v : FView) : FileCache :=
  let fs := Thunk.mk fun _ =>
    let tops := (v.get treePath).treeOps.toList
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => liveFiles tops t
  ⟨fs, PathCache.contents fs (fun f => (v.fileLines f).map (·.map (·.2)))⟩

theorem fileCache_lookup (v : FView) : (fileCache v).lookup = fileAt v := by
  funext p
  simp only [fileCache, FileCache.lookup, PathCache.contents_eq, Thunk.get, fileAt]
  cases hf : TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    cases (liveFiles (v.get treePath).treeOps.toList t).find? (·.2 == p) <;> rfl


/-- The report's hunks (`Agent/Report.lean`). `changed`: for each stale file
the landing read that is not conflicted, the hunks from the agent's file to
`main`'s. `sides`: for each conflicted file, the hunks from the agent's side
to each other side. Display only: the flags are the engine's. -/
def reportHunks (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := st.changeView c.id
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← fileAt wv p
    let b ← fileAt st.headView p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sides st f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => fileAt wv p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

/-- The same plan with one shared path/content cache per view. -/
def reportHunksM (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := st.changeView c.id
  let wc := fileCache wv
  let hc := fileCache st.headView
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← wc.lookup p
    let b ← hc.lookup p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sides st f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

/-- `keyPath` with `main`'s live files given (`keyPathV_eq`). `keyPath` reaches
them through `Api.pathOf src f`, which flattens `main`'s tree on every call. -/
def keyPathV (src : Repo.Src) (fo : Option (List (Nat × List String))) : Path → Option (List String)
  | ["f", n] => match n.toNat? with
    | some f => match fo.bind (fun fs => fs.lookup f) with
      | some p => some p
      | none => lastPath src.tree (src.tree.length + 1) f
    | none => none
  | _ => none

theorem keyPathV_eq (src : Repo.Src) : keyPathV src (Repo.files src) = keyPath src := by
  funext k; unfold keyPathV keyPath; rfl

/-- `showKey` with `main`'s live files given (`showKeyV_eq`): `showKey` reaches
them through `Api.pathOf src f`, which flattens `main`'s tree per call. -/
def showKeyV (src : Repo.Src) (fo : Option (List (Nat × List String))) : Path → String
  | [] => "(the directory tree)"
  | ["f", n] => match n.toNat? with
    | some f => match fo.bind (fun fs => fs.lookup f) with
      | some p => pathStr p
      | none => match lastPath src.tree (src.tree.length + 1) f with
        | some p => pathStr p
        | none => s!"(file {f})"
    | none => "/".intercalate ["f", n]
  | p => "/".intercalate p

theorem showKeyV_eq (src : Repo.Src) : showKeyV src (Repo.files src) = showKey src := by
  funext k; unfold showKeyV showKey; rfl

/-- `reportHunksM` with the flatten done once (C27-R-itemscost).

`reportHunksM` already shares one path/content cache per view, but it still
names its paths with `keyPath src`, once per conflict and once per stale key,
and each of those flattens `main`'s tree: 810-957 ms on a copy of production
with 1,364 files. A refresh whose edits conflict with main pays that per
conflicted key before any hunk is built, which is what C27-P4 saw as the
conflicted branch costing "what a history-path landing does". -/
def reportHunksV (st : FState) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (c : Change R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := st.changeView c.id
  let wc := fileCache wv
  let hc := fileCache st.headView
  let kp := keyPathV src fo
  let confPaths := (r.conflicts.filterMap kp).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap kp).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← wc.lookup p
    let b ← hc.lookup p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, kp k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sides st f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

/-- `reportHunksV` with the flatten it shares, so it has `reportHunksM`'s type. -/
def reportHunksW (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  reportHunksV st src (Repo.files src) c r

/-- **It is `reportHunksM`**, so `reportHunks_eq_M` and everything proved about
`reportHunks` still holds. -/
@[csimp] theorem reportHunksM_eq_W : @reportHunksM = @reportHunksW := by
  funext st src c r
  unfold reportHunksW reportHunksV reportHunksM
  simp only [keyPathV_eq]

@[csimp] theorem reportHunks_eq_M : @reportHunks = @reportHunksM := by
  funext st src c r
  unfold reportHunksM
  simp only [fileCache_lookup] <;> rfl


/-- `reportHunksV` with the flatten it shares is the original (for callers that
already hold `Repo.files src`). -/
theorem reportHunksV_eq (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    reportHunksV st src (Repo.files src) c r = reportHunks st src c r := by
  simp only [reportHunks_eq_M, reportHunksM_eq_W, reportHunksW]

/-- The line ops at a key of a grouped change (`lopsAt`). -/
def lopsIn (g : EMap) : Path → List Lines.Op
  | [] => []
  | k :: ks => opsIn g (k :: ks)

theorem lopsIn_group (c : Change R) (p : Path) : lopsIn (groupEdits c.edits) p = lopsAt c p := by
  cases p with
  | nil => rfl
  | cons k ks => exact opsIn_group c (k :: ks)

/-- `spanOf` for every declaration of a landing at once: the tree, the past
and its edits by key are computed once, and each file's serial order once,
when a declaration of it first asks (a `Thunk` of `spanPrep`). `spanOf` redoes all of it
for every declaration, which on a landing with a thousand declarations is
most of the landing. `spanWith_eq`: it is `spanOf`. -/
def spanTab (st : FState) (S : List (Change R)) (c : Change R) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let past := (S.filter fun d => d.id == c.id || reachB (depPairs S) c.id d.id).map fun d => groupEdits d.edits
    (liveFiles tops t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (past.flatMap fun g => lopsIn g (fileKey f)))

def spanWith (tab : List (List String × Thunk (Option (List Nat) × List Nat))) (p : List String)
    (ids : List Nat) : List Nat :=
  match tab.find? (·.1 == p) with
  | none => ids
  | some (_, th) => spanUse th.get ids

theorem spanWith_eq (st : FState) (c : Change R) : spanWith (spanTab st (storeOf st) c) = spanOf st c := by
  funext p ids
  unfold spanWith spanTab spanOf
  simp only
  cases hf : TreeK.flatten ⟨((st.changeView c.id).get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    simp only
    rw [List.find?_map]
    cases h : (liveFiles ((st.changeView c.id).get treePath).treeOps.toList t).find? (fun x => x.2 == p) with
    | none =>
      have : (List.find? ((fun x => x.1 == p) ∘ fun (x : Tree.Inode × List String) =>
          (x.2, (Thunk.mk fun _ => spanPrep ((List.map (fun d => groupEdits d.edits)
            (List.filter (fun d => d.id == c.id || reachB (depPairs (storeOf st)) c.id d.id) (storeOf st))).flatMap
              fun g => lopsIn g (fileKey x.1)) : Thunk (Option (List Nat) × List Nat))))
          (liveFiles ((st.changeView c.id).get treePath).treeOps.toList t)) = none := by
        rw [← h]; rfl
      rw [this]; rfl
    | some x =>
      obtain ⟨f, q⟩ := x
      have : (List.find? ((fun x => x.1 == p) ∘ fun (x : Tree.Inode × List String) =>
          (x.2, (Thunk.mk fun _ => spanPrep ((List.map (fun d => groupEdits d.edits)
            (List.filter (fun d => d.id == c.id || reachB (depPairs (storeOf st)) c.id d.id) (storeOf st))).flatMap
              fun g => lopsIn g (fileKey x.1)) : Thunk (Option (List Nat) × List Nat))))
          (liveFiles ((st.changeView c.id).get treePath).treeOps.toList t)) = some (f, q) := by
        rw [← h]; rfl
      rw [this]
      simp only [Option.map_some, List.flatMap_map, lopsIn_group, spanSafe_eq]
      rfl

/-- The reply to a landing of `cid`, from the store `o2`/`l2` just after it:
the report, the moved base, the cleared captured reads, the events, and the
exit code. `extra` adds the resolution's fields to the output and events;
`dropped` are the theorems P4 restored. A `retry` (C18: the landing was
already in the store) prints the same reply but logs one `land_retry` event
instead of the landing's events. -/
def landReplyOf (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let S := storeOf st
    let src := srcWith st S
    let (xev, xj, xcode) := extra st S c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := declReads (Search.fastSource st (st.changeView c.id)) c (spanWith (spanTab st S c))
    let M' := (mainOf st).filter (· != c.id)
    let dflags := (declFlags S M' c (rs.map (·.1))).toOption.getD []
    let dwit := declWitnesses S M' c rs
    let dstale := Flag.stale ∈ dflags
    -- C17: the elaborated-facts gate (P1-P3), from the facts `leanfacts` wrote.
    -- The workspace's base is `WS/.mochi/base`, which is what `leanfacts write WS`
    -- labels its facts with; a workspace on the head is labelled with `main`'s tip.
    let wsBase : Option ChangeId := match Base.parse inp.base with
      | some (.change n) => some n
      | _ => M'.getLast?
    -- and the statement fingerprints' flags added to P1 (`withFp`, never weaker)
    -- (`leanfacts statements` writes them after the workspace's facts: `parseWsFacts`)
    let (wsf, fpf) := Facts.parseWsFacts inp.wsFacts
    let gv0 := Facts.gateVerdict (Facts.parsePolicy inp.pinned) (Facts.parseFactsFile inp.facts)
      wsf (M'.getLast?) wsBase r.flags
    let gv := Facts.withFp gv0 fpf wsBase
    let gvF := gv.fields ++ [("fingerprint", .bool (Facts.fpApplies gv0 fpf wsBase).isSome)]
    let lost := (Mochi.Impl.Agent.dropped src).filter fun (f, cs) => removesB c f || cs.contains c.id
    let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
    let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
    let lostText : List String := lost.map fun (f, cs) =>
      if cs.contains c.id then
        s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
      else
        s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
          ", ".intercalate (cs.map (changeLabel S)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
    let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
      ("changes", .arr (cs.map .num))])
    let treeText : List String := if treeBad then
      [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
        " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (agentOf S j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
      ("dropped", p4J)]]) ++
    let (chg, sds) := reportHunks st src c r
    let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
    let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
      ("workspace", .str (agentOf S i)), ("diff", .str d)])
    (if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ reportJ src S c r ++
      [("changed", chgJ), ("sides", sdsJ)] ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
        ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
      replyTail code))]
     else reportLines src S r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
      chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
      sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabel S i}'s side\n{d}\n") ++
      gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {changeLabel S j} changed {", ".intercalate ds}, which this change uses\n") ++
      dropped.map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !retry then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event inp.now "gate" ([("workspace", .str ws),
      ("change", .num c.id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id),
      ("flag", .str "gate"), ("gate", .obj gvF)]] else []) ++
    [safeWrite (baseFile dir) (Base.change cid).render.toUTF8.toList, safeWrite (readsFile dir) []] ++ landedModes dir inp ++
    -- the next landing's captured reads start at this one's barrier
    (if inp.mark.isEmpty then [] else [safeWrite (startFile dir) (inp.mark ++ "\n").toUTF8.toList]) ++
    (if retry then [event inp.now "land_retry" [("workspace", .str ws), ("change", .num c.id)]]
     else landEvents inp.now ws src S c r ++ xev ++
       (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
         ("dropped", lostJ)]])) ++ [.exit code]

/-- `landReplyOf` with the report of the store `o2`/`l2` (`reportData`). -/
def landReply (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool) (o2 l2 : Bytes) : List Action :=
  landReplyOf inp json ws dir cid extra dropped retry (reportData o2 l2 cid)

/-- Land a workspace: the store part, then (if it landed) the reply. -/
def landWith (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  -- C14 P4: restore theorems main proved meanwhile (same statement) to the base
  let pr := p4Files o l inp.files on
  let sa := landStore o l pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-! ## Retried landings (C18)

A landing whose reply was lost (a crash after its batch was durable, or a lost
connection) is retried with the same workspace, base, intent and files. Its
key is that request: the landed change it would duplicate is the first change
on `main` by the same agent, with the same intent, recorded on the same base
(`baseDeps`), whose snapshot is exactly the workspace (`viewFiles`). The key
is recorded by the landing itself, in the same batch: it is the change. A
retry finds it (`priorLanding`) and replies as the landing did, without
landing again; a landing is made only if a retry would find it
(`landChecked`). `Remote/Idem.lean`: `land_twice`. -/

/-- The dependencies a landing on base `b` records (`doSnapshot`: the base
change, or the head's frontier). -/
def baseDeps : Base → List ChangeId
  | .change n => [n]
  | .head fr => fr

/-- A view's files, as `mkWorkspace` orders a walk, if the tree and every
file are clean. -/
def viewFiles (v : FView) : Option (List (List String × Bytes)) :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Tree.Inode × List String) =>
      (v.fileLines x.1).map fun (ls : List (Nat × Bytes)) => (x.2, joinLines (ls.map (·.2)))).map mkWorkspace

/-- A view's files for any view: the tree through `lenientTree`, a conflicted
file as its first side (as `checkoutActs` writes it). Equal to `viewFiles` when
that is defined (`viewFilesAny_clean`). -/
def viewFilesAny (st : FState) (v : FView) : List (List String × Bytes) :=
  let tops := (v.get treePath).treeOps.toList
  let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspace (fs.map fun (x : Tree.Inode × List String) => match v.fileLines x.1 with
    | some ls => (x.2, joinLines (ls.map (·.2)))
    | none => (x.2, ((sides st x.1).head?.map (·.2)).getD []))

theorem mapM_some_map {α β} (g : α → Option β) (k : α → β) (hk : ∀ x b, g x = some b → k x = b) :
    ∀ (l : List α) (W : List β), l.mapM g = some W → l.map k = W
  | [], W, h => by simp at h; subst h; rfl
  | x :: xs, W, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | none => rw [hx] at h; cases h
    | some b =>
      cases hxs : xs.mapM g with
      | none => rw [hx, hxs] at h; cases h
      | some bs =>
        rw [hx, hxs] at h
        cases h
        rw [List.map_cons, hk x b hx, mapM_some_map g k hk xs bs hxs]

theorem viewFilesAny_clean (st : FState) (v : FView) {W : List (List String × Bytes)} (h : viewFiles v = some W) :
    viewFilesAny st v = W := by
  unfold viewFiles at h
  unfold viewFilesAny
  dsimp only at h ⊢
  split at h
  · cases h
  · next t ht =>
    rw [lenientTree_clean ht]
    cases hm : ((liveFiles (v.get treePath).treeOps.toList t).filter fun (_, p) => !p.contains ".mochi").mapM
        (fun (x : Tree.Inode × List String) =>
          (v.fileLines x.1).map fun (ls : List (Nat × Bytes)) => (x.2, joinLines (ls.map (·.2)))) with
    | none => rw [hm] at h; cases h
    | some W' =>
      rw [hm] at h
      cases h
      congr 1
      refine mapM_some_map _ _ ?_ _ _ hm
      intro x b hb
      revert hb
      cases v.fileLines x.1 <;> simp <;> exact fun h => h

/-- The conflicts on base `on` that a landing would settle without deciding
about them. `snapshot` re-creates every conflicted file of its base from the
workspace's text (the lines theory cannot write against a conflicted
document), so landing on a base with a conflicted file or tree settles it, and
whatever side the workspace holds wins. Only a resolve that names the conflict
(`F<f>`, from `mochi conflicts`) may do that; a plain `land` names nothing. -/
def undecided (st : FState) (on : Option ChangeId) (named : List String) : List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let v := st.changeView n
    let tops := (v.get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    (fs.filter fun (f, _) => (v.fileLines f).isNone && !named.contains s!"F{f}") ++
    ((treeConflicts tops).eraseDups.filter fun f => !named.contains s!"F{f}").map fun f =>
      (f, (lastPath tops (tops.length + 1) f).getD [])

def undecidedMsg (us : List (Nat × List String)) : String :=
  s!"landing refused: your base has conflicts this landing would settle without deciding about them: " ++
    ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
    ". Landing re-creates each from your workspace, keeping one side and dropping the others. " ++
    "Write what all sides meant (sides under .mochi/conflicts/; a second entry at one path is NAME~F<inode>), " ++
    "then mochi resolve F<n> ... --workspace WS naming each; or move your work to a workspace on a main without them"

/-- The record that lands change `i`. -/
def isLandOf (i : ChangeId) : Record Cli.Hash → Bool
  | .land j => j == i
  | _ => false

/-- The state just before change `i` landed (D17), from this state alone: its
own log before the record preceding `i`'s `land` (the landing's `submit`, in the
same batch), replayed on its objects. -/
def preSt (st : FState) (i : ChangeId) : Option FState :=
  match st.log.findIdx? (isLandOf i) with
  | some (k + 1) => ((st.log.take k).foldlM FState.replay { (default : FState) with objs := st.objs }).toOption
  | _ => none

/-- P4's rewrite of the workspace on a loaded state (`p4FilesOn`, which follows). -/
def p4On (st : FState) (files : List (List String × Bytes)) (on : Option ChangeId) :
    List (List String × Bytes) × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then p4Rebase (st.changeView b) st.headView files else (files, [])
  | none => (files, [])

/-- Change `i`'s snapshot is the workspace `files` as P4 rewrote it (it changed
something) on `s0`, the state the landing was planned on (D17). -/
def p4LandedOn (st : FState) (s0 : Option FState) (i : ChangeId) (b : Base)
    (files : List (List String × Bytes)) : Bool :=
  match s0 with
  | some s0 =>
    let pr := p4On s0 files (baseOn s0 b).1
    !pr.2.isEmpty && viewFiles (st.changeView i) == some (mkWorkspace pr.1)
  | none => false

/-- Snapshot files `F` can be workspace `W` as P4 rewrote it: the same paths and
the same files but for Lean files (P4 rewrites only those, `p4Rebase_paths`). A
cheap test before redoing P4 on the state before the landing. -/
def p4Shape (F W : List (List String × Bytes)) : Bool :=
  F.map (·.1) == W.map (·.1) &&
    F.filter (fun x => !Search.isLeanPath x.1) == W.filter (fun x => !Search.isLeanPath x.1)

/-- `priorLanding` with the state before each landing given by `pre` (`preSt`,
or one the caller holds: `priorLandingW_eq`). -/
def priorLandingW (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : List (List String × Bytes)) : Option ChangeId :=
  let W := mkWorkspace files
  st.main.toList.find? fun i => match st.changes[i]? with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        (match viewFiles (st.changeView i) with
         | some F => F == W || (p4Shape F W && p4LandedOn st (pre i) i b files)
         | none => false)
    | none => false

/-- The landed change a landing by `ag` with intent `it` on base `b` of the
workspace `files` would repeat, if any: the first on `main` whose snapshot is
the workspace, or the workspace as P4 rewrote it when that landing was planned
(D17: a landing P4 rewrote is recognised when retried). -/
def priorLanding (st : FState) (ag it : String) (b : Base) (files : List (List String × Bytes)) :
    Option ChangeId :=
  priorLandingW st (preSt st) ag it b files

/-- The state before each landing for the landing check: `st`, the state the
landing `cid` was planned on, for `cid` when `st2`'s log is `st`'s with
`cid`'s two records after it and no earlier `land` of `cid` (checked; then it is
`preSt st2 cid` but for the objects, which P4 does not read: `preHint_eq`);
else `preSt st2`. Saves the landing check a replay of the store. -/
def preHint (st st2 : FState) (cid : ChangeId) : ChangeId → Option FState := fun i =>
  if i == cid && !(st.log.any (isLandOf cid)) &&
      (match st2.log.drop st.log.length with
       | [x, y] => isLandOf cid y && !isLandOf cid x
       | _ => false) then some st
  else preSt st2 i

/-- `preHint` for a batch that adds a mode change after the landing
(C27-R-modes-land): the landing's two records are still the first two the batch
appends, so the hint for `cid` is the same state, and every other change is read
from the batch's final state. -/
def preHint2 (st st3 : FState) (cid : ChangeId) : ChangeId → Option FState := fun i =>
  if i == cid && !(st.log.any (isLandOf cid)) &&
      (match st3.log.drop st.log.length with
       | x :: y :: _ => isLandOf cid y && !isLandOf cid x
       | _ => false) then some st
  else preSt st3 i

/-- The bytes a command appends to store file `f` (as `Crash.batchOf` collects them). -/
def appendedTo (f : String) (acts : List Action) : Bytes :=
  (acts.filterMap fun a => match a with
    | .append g b => if g = f then some b else none
    | _ => none).flatten

/-- The store as it was just after the landing of `cid`, for a retry's reply:
the log through its `land` record. The objects are all kept: objects are
found by the hashes the log names, and a crashed batch can leave objects
no record names, so the objects file has no prefix that matches the log's. -/
def storePrefix (o l : Bytes) (cid : ChangeId) : Bytes × Bytes :=
  let recs := readLog l
  match recs.findIdx? (· == (Record.codec Codec.bytes).enc (.land cid)) with
  | none => (o, l)
  | some i => (o, frames (recs.take (i + 1)))

/-- **The mode ops a landing owes** (C27-R-modes-land): for each file the landing leaves on
main, the mode the workspace reported, where it differs from the mode the new state gives it.
A file the walk did not name is a plain file -- the walk reports the ones that are not -- and a
path with no place is skipped.

This is also what covers a RENAME (`C27-R-land-drops-modes`, fuzz on 1613): a renamed
executable lands as a new key whose creation kind is a plain file, so the mode the workspace
reports differs from the mode the new state gives it, and the mode op follows. -/
def modeOpsFor (tops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc))
    (files : List (Tree.Inode × List String)) (ms : List (List String × Tree.Kind)) :
    List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind) :=
  files.filterMap fun (f, p) =>
    let want := (ms.lookup p).getD .file
    let cur := (Mochi.Impl.TreeK.modeOf tops f).getD .file
    if want == cur then none else (t.lookup f).map fun loc => (f, loc.1, loc.2, want)

namespace ModeIndex
open Mochi.Impl.TreeK

/-- firstMap retains the first match even for duplicate paths and inodes. -/
@[noinline] def modeOpsForIndexed (tops : List Tree.Op) (t : List (Tree.Inode × Tree.Loc))
    (files : List (Tree.Inode × List String)) (ms : List (List String × Tree.Kind)) :
    List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind) :=
  let g := groups tops
  let modes := firstMap ms
  let locs := firstMap t
  files.filterMap fun (f, p) =>
    let want := modes[p]?.getD .file
    let cur := (lookup g f).getD .file
    if want == cur then none else locs[f]?.map fun loc => (f, loc.1, loc.2, want)

@[csimp] theorem modeOpsFor_eq_indexed : @modeOpsFor = @modeOpsForIndexed := by
  funext tops t files ms
  simp only [modeOpsFor, modeOpsForIndexed, lookup_groups, firstMap_get]

#print axioms modeOpsFor_eq_indexed

end ModeIndex

/-- **The mode change a landing adds** (C27-R-modes-land). `st2` is the state the landing
produced; when the walk reported modes and any of them differs from what `st2` gives the file,
this is one more change IN THE SAME BATCH whose only edits are mode changes (`Cmd.chmods`,
which `mogi import` already uses), so `chmod +x` in a workspace lands as a mode op, `chmod -x`
lands as a drop, and a rename keeps the bit.

`modeActs_of_none` is the mode-free half: with no modes reported -- an older client, or any
command that does not read them -- this is the empty list, so the landing is exactly the
landing Mochi always made. -/
def modeChange (st2 : FState) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String) : List Action :=
  if ops.isEmpty then [] else
  match st2.doChmods ops ag s!"{it} (file modes)" with
  | .error _ => []
  | .ok (_, macts) => macts

def modeActs (st2 : FState) (inp : Input) (ag it : String) : List Action :=
  match inp.modes with
  | none => []
  | some ms =>
    let tops := (st2.headView.get treePath).treeOps.toList
    let t := lenientTree tops
    modeChange st2 (modeOpsFor tops t
      ((liveFiles tops t).filter fun (_, p) => !p.contains ".mochi") ms) ag it

/-- **The mode-free half, unchanged.** -/
theorem modeActs_of_none (st2 : FState) (inp : Input) (ag it : String) (h : inp.modes = none) :
    modeActs st2 inp ag it = [] := by unfold modeActs; rw [h]

/-- The mode change's actions: the object, the records, and a line saying so. -/
theorem doChmods_acts {st s : FState} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {ag it : String} {acts : List Action} (h : st.doChmods ms ag it = .ok (s, acts)) :
    ∃ a b m, acts = [.append objFile a, .append logFile b, say m] := by
  unfold FState.doChmods at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, _, _, rfl⟩
      · cases h
    · cases h
  · cases h

abbrev ModeOp := Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind

theorem exitOf_modeChange (st2 : FState) (ops : List ModeOp) (ag it : String) :
    exitOf (modeChange st2 ops ag it) = none := by
  unfold modeChange
  split
  · rfl
  · split
    · rfl
    · next st3 macts hr =>
      obtain ⟨a, b, m, hm⟩ := doChmods_acts hr
      rw [hm]
      rfl

/-- The mode change sets no exit: it appends to the store and says so, and the
landing's own reply keeps the exit it reported (`exitSet_landChecked`). -/
theorem exitOf_modeActs (st2 : FState) (inp : Input) (ag it : String) :
    exitOf (modeActs st2 inp ag it) = none := by
  unfold modeActs
  dsimp only
  split
  · rfl
  · exact exitOf_modeChange _ _ _ _

/-- No action replaces a whole file: the store files only grow by appends. -/
def appendsOnly (acts : List Action) : Bool :=
  acts.all fun a => match a with | .write _ _ => false | _ => true

theorem performAll_appendsOnly : ∀ (d : Disk) (acts : List Action), appendsOnly acts = true →
    d.performAll acts = ⟨d.objs ++ appendedTo objFile acts, d.log ++ appendedTo logFile acts⟩
  | ⟨o, l⟩, [], _ => by simp [Disk.performAll, appendedTo]
  | d, a :: as, h => by
    simp only [appendsOnly, List.all_cons, Bool.and_eq_true] at h
    have ih := performAll_appendsOnly (d.perform a) as (by simpa [appendsOnly] using h.2)
    show (as.foldl Disk.perform (d.perform a)) = _
    rw [show as.foldl Disk.perform (d.perform a) = (d.perform a).performAll as from rfl, ih]
    cases a with
    | append f b =>
      by_cases ho : f = objFile
      · subst ho
        have : (objFile = logFile) = False := by simp [objFile, logFile]
        simp [Disk.perform, appendedTo, List.filterMap_cons, this, List.append_assoc]
      · by_cases hl : f = logFile
        · subst hl
          have : (logFile = objFile) = False := objFile_ne_logFile
          simp [Disk.perform, appendedTo, List.filterMap_cons, this, List.append_assoc]
        · simp [Disk.perform, appendedTo, List.filterMap_cons, ho, hl]
    | write f b => simp at h
    | _ => simp [Disk.perform, appendedTo, List.filterMap_cons]

/-- The frame payloads of `x`, if `x` is exactly their frames. -/
def unframeExact (x : Bytes) : Option (List Bytes) :=
  let xs := readLog x
  if frames xs == x then some xs else none

theorem unframeExact_some {x : Bytes} {xs : List Bytes} (h : unframeExact x = some xs) : frames xs = x := by
  simp only [unframeExact] at h
  split at h
  · next hb => cases h; exact beq_iff_eq.1 hb
  · cases h

/-- The state after `acts` on the loaded state `st`, without reloading. -/
def afterOn (st : FState) (acts : List Action) : Option (Except String FState) :=
  if appendsOnly acts then
    match unframeExact (appendedTo objFile acts), unframeExact (appendedTo logFile acts) with
    | some xs, some ys => some (st.extend xs ys)
    | _, _ => none
  else none

theorem afterOn_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) {acts : List Action}
    {r : Except String FState} (ha : afterOn st acts = some r) :
    FState.load ((⟨o, l⟩ : Disk).performAll acts).objs ((⟨o, l⟩ : Disk).performAll acts).log = r := by
  unfold afterOn at ha
  split at ha
  · next hap =>
    split at ha
    · next xs ys hx hy =>
      cases ha
      rw [performAll_appendsOnly _ _ hap]
      dsimp only
      rw [← unframeExact_some hx, ← unframeExact_some hy, load_append h]
    · cases ha
  · cases ha

/-- No action replaces a STORE file. Weaker than `appendsOnly`, and what a landing
satisfies: its reply writes the workspace's base marker and read set, which the store's
two files do not see (`safeWrite` refuses to name them, so a write to one is a refusal). -/
def noStoreWrite (acts : List Action) : Bool :=
  acts.all fun a => match a with
    | .write f _ => !(f == objFile || f == logFile)
    | _ => true

theorem performAll_noStoreWrite : ∀ (d : Disk) (acts : List Action), noStoreWrite acts = true →
    d.performAll acts = ⟨d.objs ++ appendedTo objFile acts, d.log ++ appendedTo logFile acts⟩
  | ⟨o, l⟩, [], _ => by simp [Disk.performAll, appendedTo]
  | d, a :: as, h => by
    simp only [noStoreWrite, List.all_cons, Bool.and_eq_true] at h
    have ih := performAll_noStoreWrite (d.perform a) as (by simpa [noStoreWrite] using h.2)
    show (as.foldl Disk.perform (d.perform a)) = _
    rw [show as.foldl Disk.perform (d.perform a) = (d.perform a).performAll as from rfl, ih]
    cases a with
    | append f b =>
      by_cases ho : f = objFile
      · subst ho
        have : (objFile = logFile) = False := by simp [objFile, logFile]
        simp [Disk.perform, appendedTo, List.filterMap_cons, this, List.append_assoc]
      · by_cases hl : f = logFile
        · subst hl
          have : (logFile = objFile) = False := objFile_ne_logFile
          simp [Disk.perform, appendedTo, List.filterMap_cons, this, List.append_assoc]
        · simp [Disk.perform, appendedTo, List.filterMap_cons, ho, hl]
    | write f b =>
      have h1 := h.1
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h1
      simp [Disk.perform, appendedTo, List.filterMap_cons, h1.1, h1.2]
    | _ => simp [Disk.perform, appendedTo, List.filterMap_cons]

/-- `afterOn` for a batch that also writes workspace files, which a landing does. -/
def afterOnW (st : FState) (acts : List Action) : Option (Except String FState) :=
  if noStoreWrite acts then
    match unframeExact (appendedTo objFile acts), unframeExact (appendedTo logFile acts) with
    | some xs, some ys => some (st.extend xs ys)
    | _, _ => none
  else none

theorem afterOnW_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) {acts : List Action}
    {r : Except String FState} (ha : afterOnW st acts = some r) :
    FState.load ((⟨o, l⟩ : Disk).performAll acts).objs ((⟨o, l⟩ : Disk).performAll acts).log = r := by
  unfold afterOnW at ha
  split at ha
  · next hap =>
    split at ha
    · next xs ys hx hy =>
      cases ha
      rw [performAll_noStoreWrite _ _ hap]
      dsimp only
      rw [← unframeExact_some hx, ← unframeExact_some hy, load_append h]
    · cases ha
  · cases ha

/-! A walk describes its own checkout. It cannot tell us the mode of a
file added on another branch. Keep only operations that change the mode
relative to the workspace base and name a file in the submitted snapshot.
A new inode starts plain, so executable and symlink additions still count. -/

/-- Protocol 4 already carries path/kind pairs. The walk cannot enter
`.mochi`. Use that namespace for the workspace's previous sparse modes,
with a header to distinguish an all-plain baseline from an older client.
These entries can never name a candidate for chmod. -/
def modeHeader : List String × Tree.Kind := ([".mochi", "modes"], .file)

def modeOpsForInput (tops : List Tree.Op) (modes : Option (List (List String × Tree.Kind))) :
    List ModeOp :=
  match modes with
  | none => []
  | some ms =>
    let t := lenientTree tops
    modeOpsFor tops t ((liveFiles tops t).filter fun x => !x.2.contains ".mochi") ms

/-- A mode-only companion is a second change. The numbered base still tracks
byte ancestry, so a subsequent land must consult the modes of that workspace,
even if it changed authors or landed content in between. -/
def modePrior (tops : List Tree.Op) (modes : Option (List (List String × Tree.Kind)))
    (raw : List ModeOp) : List (Tree.Inode × Tree.Kind) :=
  if raw.isEmpty then [] else
  match modes with
  | none => []
  | some ms =>
    if !ms.contains modeHeader then [] else
    let index := firstMap ms
    let paths := firstMap (liveFiles tops (lenientTree tops))
    raw.filterMap fun op => (paths[op.1]?).map fun p =>
      (op.1, index[".mochi" :: "modes" :: p]?.getD .file)

def modeEdit (base : List Tree.Op) (live : List (Tree.Inode × Tree.Loc)) (op : ModeOp)
    (prior : List (Tree.Inode × Tree.Kind) := []) : Bool :=
  (prior.lookup op.1).getD ((Mochi.Impl.TreeK.modeOf base op.1).getD .file) != op.2.2.2 &&
    live.lookup op.1 == some (op.2.1, op.2.2.1)

def editedModes (main : Array ChangeId) (snap : ChangeId → List Tree.Op)
    (b : Bytes) (ops : List ModeOp)
    (prior : List (Tree.Inode × Tree.Kind) := []) : List ModeOp :=
  if ops.isEmpty then [] else
  match Base.parse b, main.back? with
  | some (.change n), some c =>
    if main.contains n && main.contains c then
      let base := snap n
      let submitted := snap c
      let live := lenientTree submitted
      ops.filter (fun op => modeEdit base live op prior)
    else ops
  | _, _ => ops

theorem editedModes_nil (main snap b prior) : editedModes main snap b [] prior = [] := rfl

theorem mem_editedModes {main : Array ChangeId} {snap : ChangeId → List Tree.Op}
    {b : Bytes} {prior : List (Tree.Inode × Tree.Kind)} {ops : List ModeOp} {n c : ChangeId}
    (hn : Base.parse b = some (.change n)) (hc : main.back? = some c)
    (hm : main.contains n = true) (hl : main.contains c = true) (op : ModeOp) :
    op ∈ editedModes main snap b ops prior ↔ op ∈ ops ∧ modeEdit (snap n) (lenientTree (snap c)) op prior = true := by
  cases ops with
  | nil => simp [editedModes_nil]
  | cons a xs =>
    simp only [editedModes, List.isEmpty_cons, Bool.false_eq_true, ite_false, hn, hc,
      hm, hl, Bool.and_self, ite_true, List.mem_filter]

theorem unchanged_mode_omitted {main : Array ChangeId} {snap : ChangeId → List Tree.Op}
    {b : Bytes} {prior : List (Tree.Inode × Tree.Kind)} {ops : List ModeOp} {n c : ChangeId}
    (hn : Base.parse b = some (.change n)) (hc : main.back? = some c)
    (hm : main.contains n = true) (hl : main.contains c = true) (op : ModeOp)
    (same : (prior.lookup op.1).getD ((Mochi.Impl.TreeK.modeOf (snap n) op.1).getD .file) = op.2.2.2) :
    op ∉ editedModes main snap b ops prior := by
  rw [mem_editedModes hn hc hm hl]
  simp [modeEdit,same]

def landingModes (st : FState) (inp : Input) : List ModeOp :=
  let tops := (st.headView.get treePath).treeOps.toList
  let ops := modeOpsForInput tops inp.modes
  editedModes st.main (fun i => (st.snapAt i treePath).treeOps.toList) inp.base ops
    (modePrior tops inp.modes ops)

/-- **The mode ops of a landing as a function of the state before it and the batch its own
content actions append**, rather than of the state after it (C31-R-modes-fold).

`afterOnW st acts` is `st.extend xs ys` over that batch, so this is the same list by
substitution, not by a new argument -- which is what lets the ops go into the landing's
OWN change instead of a companion carrying the whole frontier as parents. The batch given
here is the CONTENT-ONLY one: `editedModes` sets `submitted` to the newest change and
`live` to `lenientTree submitted`, so choosing the ops against a batch that already held
them would be a self-reference. Computing against the content-only extension makes the
folded ops the companion's own list by construction. -/
def landingModesOf (st : FState) (xs ys : List Bytes) (inp : Input) : List ModeOp :=
  match st.extend xs ys with
  | .ok stC => landingModes stC inp
  | .error _ => []

/-- The substitution itself, on the weakest hypothesis either side already has. -/
theorem landingModesOf_eq {st stC : FState} {xs ys : List Bytes} (inp : Input)
    (h : st.extend xs ys = .ok stC) : landingModesOf st xs ys inp = landingModes stC inp := by
  unfold landingModesOf
  rw [h]

/-- The same substitution reached through `afterOnW`, which is how every landing planner
has the state: the batch is the one its own content actions append. -/
theorem landingModesOf_afterOnW {st st2 : FState} {acts : List Action} {xs ys : List Bytes}
    (inp : Input) (hx : unframeExact (appendedTo objFile acts) = some xs)
    (hy : unframeExact (appendedTo logFile acts) = some ys)
    (hw : noStoreWrite acts = true) (h : afterOnW st acts = some (.ok st2)) :
    landingModesOf st xs ys inp = landingModes st2 inp := by
  apply landingModesOf_eq
  unfold afterOnW at h
  rw [if_pos hw, hx, hy] at h
  exact Option.some.inj h

#print axioms mem_editedModes
#print axioms unchanged_mode_omitted
#print axioms landingModesOf_eq
#print axioms landingModesOf_afterOnW


/-- **The mode step of a landing** (C27-R-modes-land): the mode change read off
the state the landing's own batch leaves, and nothing when that state is not
there (it is, at every landing: `afterOnW_load`). -/
def modeStep (st : FState) (acts : List Action) (inp : Input) (ag it : String) : List Action :=
  match afterOnW st acts with
  | some (.ok st2) => modeChange st2 (landingModes st2 inp) ag it
  | _ => []

/-- The mode step sets no exit, whichever way it went. -/
theorem exitOf_modeStep (st : FState) (acts : List Action) (inp : Input) (ag it : String) :
    exitOf (modeStep st acts inp ag it) = none := by
  unfold modeStep
  split
  · exact exitOf_modeChange _ _ _ _
  · rfl

/-- **The mode-free half, unchanged**: with no modes reported the step is empty,
so the landing is exactly the landing Mochi always made. -/
theorem modeStep_of_none (st : FState) (acts : List Action) (inp : Input) (ag it : String)
    (h : inp.modes = none) : modeStep st acts inp ag it = [] := by
  unfold modeStep
  split
  · simp [landingModes, modeOpsForInput, h, editedModes_nil, modeChange]
  · rfl

/-- `landWith` for a landing that also sets modes: its store part is the FOLDED change, so
the whole landing is one numbered change. Beside `landWith`. -/
def landWithFolded (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let pr := p4Files o l inp.files on
  let sa := landStoreFolded o l pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithP` folded, for `landCheckedF`. -/
def landWithPFolded (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreFolded o l pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWith`, made only if a retry of it would find it: otherwise refused
(no batch). Checked for every landing, P4's included (D17: `priorLanding` finds a
landing P4 rewrote by the rewrite on the state before it; the check gives that
state, `preHint`). -/
def landChecked (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let acts := landWith inp json ws o l dir ag it rd on cid extra
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  -- the store after the landing, without replaying the store before it (`load_append`)
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

/-- `landWith` with P4's result `pr` (`p4Files`) given. -/
def landWithP (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStore o l pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landChecked` with P4 computed once (it parses every Lean file of the
workspace, its base and `main`); `landChecked` computes it in `landWith` and
again for its check. -/
def landCheckedF (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4Files o l inp.files on
  let acts := landWithP inp json ws o l dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

@[csimp] theorem landChecked_eq_landCheckedF : @landChecked = @landCheckedF := rfl

/-! ## C27: a landing planned on the loaded state

`landChecked` reloads the store from its bytes for the snapshot, again for the
merge (`Fast.run`), for P4 (`p4Files`) and for the report (`reportData`),
and copies the object bytes between them (`Disk.performAll`). On Cove's
store (290 MB) each reload is 15-19 GB. The caller already holds the loaded
state `st` (`FState.load o l = .ok st`), and every step appends a batch, so
the state after it is `st.extend` of that batch (`load_append`).

* `afterOn st acts`: the state after `acts`, by `extend`, when `acts` only
  append and what they append is whole frames (checked; `none` otherwise, and
  the caller falls back to the reload). `afterOn_load`: it is the reload.
* `snapOn`, `mergeOn`, `p4FilesOn`, `reportDataOn`: the steps on `st`
  (`run_snapshot_on`, `run_merge_on`, `p4Files_on`, `reportData_on`).
* `landCheckedOn`: `landChecked` with no reload. `landCheckedOn_eq`: equal
  to `landChecked` whenever `FState.load o l = .ok st`. -/

/-- `Fast.run (.snapshot ..)` on the loaded state. -/
def snapOn (st : FState) (files : List (List String × Bytes)) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : List Action :=
  if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshot (mkWorkspace files) on ag it rd with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

theorem run_snapshot_on {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (dir : String)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (files : List (List String × Bytes)) :
    Fast.run (.snapshot dir on ag it rd) o l files = snapOn st files on ag it rd := by
  simp only [Fast.run, h, snapOn]; rfl

/-- Nothing to fold is `snapOn` itself. -/
theorem snapOnFolded_nil (st : FState) (files : List (List String × Bytes))
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapOnFolded st files on ag it rd [] = snapOn st files on ag it rd := by
  unfold snapOnFolded snapOn
  rw [FState.doSnapshotFolded_nil]

/-- **The folded store part with nothing to fold is the store part Mochi already made.**
With `run_snapshot_on`, this is what says the new path changes only WHERE a landing's mode
ops are written, never what a landing without them does. -/
theorem landStoreFolded_nil {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreFolded o l files dir ag it rd on cid [] =
      landStore o l files dir ag it rd on cid := by
  unfold landStoreFolded landStore
  simp only [h, snapOnFolded_nil, run_snapshot_on h]

#print axioms snapOnFolded_nil
#print axioms landStoreFolded_nil

/-- `Fast.run (.merge c)` on the loaded state. -/
def mergeOn (st : FState) (c : ChangeId) : List Action :=
  match st.land c with
  | some _ => [.append logFile (writeRecords Codec.bytes [.land c]), say s!"change {c} landed\n"]
  | none => [.err s!"cannot land change {c}\n"]

theorem run_merge_on {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (c : ChangeId) :
    Fast.run (.merge c) o l [] = mergeOn st c := by
  simp only [Fast.run, h, mergeOn]; rfl

theorem run_merge_error {o l : Bytes} {e : String} (h : FState.load o l = .error e) (c : ChangeId) :
    Fast.run (.merge c) o l [] = [.err (e ++ "\n")] := by
  simp only [Fast.run, h]

/-- `landStore` on the loaded state. -/
def landStoreOnFolded (o l : Bytes) (st : FState) (files : List (List String × Bytes))
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnFolded st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

def landStoreOn (o l : Bytes) (st : FState) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOn st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

theorem landStoreOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreOn o l st files dir ag it rd on cid = landStore o l files dir ag it rd on cid := by
  unfold landStoreOn landStore
  rw [run_snapshot_on h]
  dsimp only
  split
  · rfl
  · congr 1
    split
    · split
      · next st1 ha => rw [run_merge_on (afterOn_load h ha)]
      · next e ha => rw [run_merge_error (afterOn_load h ha)]
      · rfl
    · rfl

/-- `p4Files` on the loaded state. -/
def p4FilesOn (st : FState) (files : List (List String × Bytes)) (on : Option ChangeId) :
    List (List String × Bytes) × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then p4Rebase (st.changeView b) st.headView files else (files, [])
  | none => (files, [])

theorem p4Files_on {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (files : List (List String × Bytes)) (on : Option ChangeId) : p4Files o l files on = p4FilesOn st files on := by
  unfold p4Files p4FilesOn
  rw [h]
  cases on <;> rfl

theorem reportData_on {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (cid : ChangeId) :
    reportData o l cid = reportDataOn st cid := by
  simp only [reportData, h]

/-- `landWithOn` folded, for `landCheckedOn`. -/
def landWithOnFolded (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithP` on the loaded state (with P4's result `pr` given). -/
def landWithOn (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOn o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- The folded twin of `landStoreOn_eq`. -/
theorem landStoreOnFolded_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    landStoreOnFolded o l st files dir ag it rd on cid ms
      = landStoreFolded o l files dir ag it rd on cid ms := by
  unfold landStoreOnFolded landStoreFolded
  rw [h]
  dsimp only
  split
  · rfl
  · congr 1
    split
    · split
      · next st1 ha => rw [run_merge_on (afterOn_load h ha)]
      · next e ha => rw [run_merge_error (afterOn_load h ha)]
      · rfl
    · rfl

theorem landWithOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOn inp json ws o l st dir ag it rd on cid extra pr = landWithP inp json ws o l dir ag it rd on cid extra pr := by
  unfold landWithOn landWithP
  rw [landStoreOn_eq h]
  dsimp only
  split
  · rfl
  · split
    · next st2 ha => simp only [landReply, reportData, afterOn_load h ha]
    · next e ha => simp only [landReply, reportData, afterOn_load h ha]
    · rfl

/-- `landChecked` on the loaded state: no reload of the store. -/
def landCheckedOn (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOn inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

/-- The folded twin of `landWithOn_eq`. -/
theorem landWithOnFolded_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (inp : Input) (json : Bool) (ws dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    landWithOnFolded inp json ws o l st dir ag it rd on cid extra pr ms
      = landWithPFolded inp json ws o l dir ag it rd on cid extra pr ms := by
  unfold landWithOnFolded landWithPFolded
  rw [landStoreOnFolded_eq h]
  dsimp only
  split
  · rfl
  · split
    · next st2 ha => simp only [landReply, reportData, afterOn_load h ha]
    · next e ha => simp only [landReply, reportData, afterOn_load h ha]
    · rfl

theorem landCheckedOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOn inp json ws o l st dir ag it rd b on cid extra = landChecked inp json ws o l st dir ag it rd b on cid extra := by
  rw [landChecked_eq_landCheckedF]
  unfold landCheckedOn landCheckedF
  simp only [p4Files_on h, landWithOn_eq h, landWithOnFolded_eq h]

/-- The live files of a view's tree ops, as `(key, path)`: what a checkout walks. -/
def liveKeys (tops : List Tree.Op) : List (Tree.Inode × List String) :=
  (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"

/-- The lines the workspace has at a path. -/
def wsLines (files : List (List String × Bytes)) (p : List String) : Option (List Bytes) :=
  (files.lookup p).map splitLines

/-- What a landing also read of the files it edits or deletes: the file `main` has at that
path now, if a landing it has not seen removed the base's file and made the path again, as a
merge that settles identical sides does (`Settle.lean`). The edit goes to the removed file, so
it is in no file on `main`; that landing wrote the file now there, so this one is `stale`
(`Mochi.Stale`), and not clean. `old` and `new` are the base's and the workspace's lines. A
file in conflict on the base has no lines to compare: a landing left it alone or named it. -/
def replacedReads (base main : List Tree.Op) (old new : List String → Option (List Bytes)) :
    List (List String) :=
  let seen := Std.HashSet.ofList (base.map (·.id))
  -- most landings: nothing was removed since the base, and no tree is walked
  if main.all fun o => seen.contains o.id || !(o.raw matches .rm _) then [] else
  let now := PathCache.firstMap ((liveKeys main).map fun (g, p) => (p, g))
  (liveKeys base).filterMap fun (f, p) => (now[p]?).bind fun g =>
    if g == f || (old p).isNone || old p == new p then none else some ("" :: fileKey g)

/-- C15b: the build-graph reads of a landing on base `on` with read set `rd`:
the import closure, in Lake's graph `WS/.mochi/imports`, of the Lean files the
workspace writes (`BuildGraph.lean`: `graph_flagged`, `land_graph_sound`).
None without a graph. Before them, `replacedReads`. -/
def buildReads (inp : Input) (st : FState) (on : Option ChangeId) (rd : List (List String)) :
    List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList (fileAt v) (wsLines inp.files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRoots (fileAt v) inp.files) rd

/-- The same plan with one shared path/content cache per view. -/
def buildReadsM (inp : Input) (st : FState) (on : Option ChangeId) (rd : List (List String)) :
    List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let vc := fileCache v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList vc.lookup (wsLines inp.files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRoots vc.lookup inp.files) rd

@[csimp] theorem buildReads_eq_M : @buildReads = @buildReadsM := by
  funext inp st on rd
  unfold buildReadsM
  simp only [fileCache_lookup] <;> rfl


/-- A resolve's text reply: the named ids still open, each with what keeps it open
(the `open` and `open_by` fields `resolveExtra` gives; none for other commands). -/
def stillOpenLines (xj : List (String × J)) : List Action :=
  let strs (xs : List J) : List String := xs.filterMap (fun | .str s => some s | _ => none)
  match xj.lookup "open" with
  | some (.arr ids) =>
    if ids.isEmpty then [] else
    let ob := match xj.lookup "open_by" with | some (.obj kv) => kv | _ => []
    [say ("still open: " ++ ", ".intercalate ((strs ids).map fun id => match ob.lookup id with
      | some (.arr w) => if w.isEmpty then id else s!"{id} (on {", ".intercalate (strs w)})"
      | _ => id) ++ "; mochi conflicts lists each\n")]
  | _ => []

/-- The landing's reply with the build-graph reads `gr` reported (`build_reads`; the
`replacedReads` among them name keys, and show as the stale paths). -/
def withBuildReads (json : Bool) (gr : List (List String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat :=
  fun st S c r =>
    let (ev, xj, code) := extra st S c r
    let gr := gr.filter (·.head? != some "")
    (ev ++ (if json || gr.isEmpty then [] else
        [say s!"build graph: {gr.length} imported file(s) added to the read set\n"]) ++
      (if json then [] else stillOpenLines xj),
     xj ++ [("build_reads", .arr (gr.map fun p => .str (pathStr p)))], code)

/-! ## C15c: the typed field merge of `lean-toolchain` and `lake-manifest.json`

Those two paths have a field document (`Fields/Lake.lean`), and a landing
reports which of its *fields* conflict: the change's base, `main` and the
workspace go into `Fields.hist3`, and the kind's own `conflictKeys` comes out
(`Fields/Three.lean`, whose `hist3_hist` makes that the serial specification
of the two sides' edits). So two agents bumping different dependencies report
nothing, and the same dependency to different revisions reports that one
field and no other.

The file's *bytes* are still merged by the lines kind. Moving the content
itself into the fields kind needs `Registry.kindOf` to be a function of the
tree, which `docs/architecture.md` plans through `.gitattributes`; that is a
cross-cutting change to the path dispatch of the implementation, the forge and
the fast store, reported to the lead rather than made inside C15c. Until then
the typed verdict is derived data beside the landing, as the Lean facts are. -/

/-- `true` for `lake-manifest.json`, `false` for `lean-toolchain`. -/
def typedKind (p : List String) : Option Bool :=
  match p.getLast? with
  | some "lake-manifest.json" => some true
  | some "lean-toolchain" => some false
  | _ => none

def bytesStr (b : Bytes) : Option String := String.fromUTF8? ⟨b.toArray⟩

/-- C15d: the coordination board, read per task and field (`Fields/Board.lean`:
key `[id]` its presence, `[id, name]` its value's text).

The board is one file per item, `coord/tasks/<ID>.json`, each holding one task
in the board's own layout (`tools/board.py`), so every item file is read per
field: two agents appending to one item's `detail` merge, and the same field
changed on both sides is a conflict naming the task and the field. The whole
board at `coord/tasks.json` is still read the same way -- it is what the
layout was written for, and what `tools/board_land_test.sh` checks -- so a
project that keeps one file keeps its typed merge. -/
def isBoard (p : List String) : Bool :=
  p == ["coord", "tasks.json"] ||
    match p with
    | ["coord", "tasks", f] => f.endsWith ".json"
    | _ => false

#guard isBoard ["coord", "tasks.json"]
#guard isBoard ["coord", "tasks", "C27-S4-P8.json"]
#guard !isBoard ["coord", "tasks", "notes.md"]
#guard !isBoard ["tasks.json"]
#guard !isBoard ["coord", "tasks", "sub", "C1.json"]

/-- The board's text with its final newline: an editor that drops it (change 260
did) would otherwise make the board's typed merge decline every landing after it.
`readBoard` reads exactly the `json.dumps(indent=1)` layout, newline included, and
the merge prints that layout, so the merged board gets the newline back. -/
def boardNL (s : String) : String := if s.isEmpty || s.endsWith "\n" then s else s ++ "\n"

#guard boardNL "[]" == "[]\n"
#guard boardNL "[]\n" == "[]\n"
#guard boardNL "" == ""

/-- The fields of a typed file's bytes; `none` if it does not parse, and then
the typed layer declines and the lines merge stands. -/
def typedFields (p : List String) (b : Bytes) : Option Fields.Fs := do
  let s ← bytesStr b
  if isBoard p then (Fields.Board.readBoard (boardNL s)).map Fields.Board.fsOf else
  match typedKind p with
  | some true => (Fields.Lake.manifestOfFile s.toList).map Fields.Lake.Manifest.fields
  | some false => some (Fields.Lake.toolchainFields (s.splitOn "\n"))
  | none => none

/-- A view's fields at a typed path; a file that is not there has no fields. -/
def viewFields (v : FView) (p : List String) : Option Fields.Fs :=
  match fileAt v p with
  | none => some []
  | some ls => typedFields p (joinLines ls)

def cacheFields (c : FileCache) (p : List String) : Option Fields.Fs :=
  match c.lookup p with
  | none => some []
  | some ls => typedFields p (joinLines ls)

theorem cacheFields_eq (v : FView) : cacheFields (fileCache v) = viewFields v := by
  funext p
  unfold cacheFields viewFields
  rw [fileCache_lookup] <;> rfl


/-- The typed paths of a landing: those of the workspace and of `main`. -/
def typedPaths (hv : FView) (files : List (List String × Bytes)) : List (List String) :=
  ((files.map (·.1) ++ ((viewFiles hv).getD []).map (·.1)).filter
    fun p => (typedKind p).isSome || isBoard p).eraseDups

/-- A view's bytes at a path (none if the file is not there). -/
def viewBytes (v : FView) (p : List String) : Option Bytes := (fileAt v p).map joinLines

def cacheBytes (c : FileCache) (p : List String) : Option Bytes := (c.lookup p).map joinLines

theorem cacheBytes_eq (v : FView) : cacheBytes (fileCache v) = viewBytes v := by
  funext p
  unfold cacheBytes viewBytes
  rw [fileCache_lookup]


/-- The text of a typed path's merged document, when the typed merge is clean:
what a resolver has to write. `Lake.printFields` prints the manifest and checks
it by reading it back (`printFields_denotes`), so the text really denotes the
merged document; for the toolchain it is the one field and a newline. -/
def mergedText (p : List String) (ops : List Fields.Op) : Option String :=
  let fs := (Fields.keysOf ops).filterMap fun k => (Fields.docOf ops k).map (k, ·)
  match typedKind p with
  | some true => (Fields.Lake.printFields fs).map String.ofList
  | some false => (Fields.docOf ops Fields.Lake.toolchainKey).map (· ++ "\n")
  | none => none

/-- The conflicted fields of each typed path, and the typed paths that did not
parse (reported, never silently merged). -/
def fieldStatus (st : FState) (on : Option ChangeId) (files : List (List String × Bytes)) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  let bv := match on with | some n => st.changeView n | none => st.headView
  let hv := st.headView
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := viewBytes bv p
    files.lookup p != bb && viewBytes hv p != bb
  let ps := (typedPaths hv files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match viewFields bv p, viewFields hv p,
        (match files.lookup p with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (viewBytes bv p)) (txt (viewBytes hv p)) (txt (files.lookup p))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)

/-- The same plan with one shared path/content cache per view. -/
def fieldStatusM (st : FState) (on : Option ChangeId) (files : List (List String × Bytes)) :
    List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String) :=
  let bv := match on with | some n => st.changeView n | none => st.headView
  let hv := st.headView
  let bc := fileCache bv
  let hc := fileCache hv
  -- the board only when both sides changed it: what could conflict (and it is large)
  let both := fun (p : List String) =>
    let bb := cacheBytes bc p
    files.lookup p != bb && cacheBytes hc p != bb
  let ps := (typedPaths hv files).filter fun p => !isBoard p || both p
  let opsAt := fun (p : List String) =>
    match cacheFields bc p, cacheFields hc p,
        (match files.lookup p with | none => some [] | some b => typedFields p b) with
    | some fb, some fh, some fn => some (fb, fh, fn, Fields.hist3 fb fh fn)
    | _, _, _ => none
  -- C15d: the board's merge, with two appends to one field merged (C15d-D1 (B):
  -- `boardMergeA_merged`, `boardMergeA_conflict`, `appendL_spec`)
  let txt := fun (o : Option Bytes) => boardNL ((o.bind bytesStr).getD "")
  let boardV := fun (p : List String) =>
    Fields.Board.boardMergeAText (txt (cacheBytes bc p)) (txt (cacheBytes hc p)) (txt (files.lookup p))
  let step := fun (p : List String) =>
    match opsAt p with
    | some (_, fh, fn, ops) =>
      let ks := if isBoard p then
          (match boardV p with | .conflict ks => ks | _ => []) else Fields.conflictKeys ops
      if ks.isEmpty then none else some (p, ks.map fun k => (k, Fields.dOf fh k, Fields.dOf fn k))
    | none => none
  (ps.filterMap step,
   ps.filter fun p => (opsAt p).isNone,
   ps.filterMap fun p =>
     match opsAt p with
     | some (fb, fh, fn, ops) =>
       -- only a path some side changed, and only when its fields merge cleanly
       if (Fields.diffKeys fb fh).isEmpty && (Fields.diffKeys fb fn).isEmpty then none
       else if isBoard p then
         -- the board's merge keeps both sides' orders (`boardMergeA_merged`)
         match boardV p with
         | .merged out => some (p, Fields.Board.printBoard out)
         | _ => none
       else if !(Fields.conflictKeys ops).isEmpty then none
       else (mergedText p ops).map (p, ·)
     | none => none)

@[csimp] theorem fieldStatus_eq_M : @fieldStatus = @fieldStatusM := by
  funext st on files
  unfold fieldStatusM
  simp only [cacheBytes_eq, cacheFields_eq] <;> rfl


/-- C15b-D1: why a landing is stale on a file it never opened: for each stale path the
change reached only through imports, a checked import chain from a file it writes
(`importChain_sound`). -/
def staleVia (inp : Input) (st : FState) (r : Report) : List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := match (baseOn st b).1 with | some n => st.changeView n | none => st.headView
    let roots := builtRoots (fileAt v) inp.files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    -- the stale keys as paths, from the head's tree only (not the store: `landExtra_thin`)
    let src := srcWith st []
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath src)
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

/-- The same plan with one shared path/content cache per view. -/
def staleViaM (inp : Input) (st : FState) (r : Report) : List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := match (baseOn st b).1 with | some n => st.changeView n | none => st.headView
    let vc := fileCache v
    let roots := builtRoots vc.lookup inp.files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    -- the stale keys as paths, from the head's tree only (not the store: `landExtra_thin`)
    let src := srcWith st []
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath src)
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

@[csimp] theorem staleVia_eq_M : @staleVia = @staleViaM := by
  funext inp st r
  unfold staleViaM
  simp only [fileCache_lookup] <;> rfl


/-- The landing's reply with C15c's typed field verdict reported: the
conflicted fields per typed path, with both sides' values, as data in the
reply and in the event log. A field conflict flags the landing (exit 3); it
never blocks it (G5). -/
def withFields (inp : Input) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat :=
  fun st S c r =>
    let (ev, xj, code) := extra st S c r
    let fieldStr : Fields.Key → String := fun k => ".".intercalate k
    let valS : Option Fields.Val → String := fun v => v.getD "removed"
    let valJ : Option Fields.Val → J := fun v => match v with | none => .null | some x => .str x
    let fcJ : J := .arr (fc.map fun (p, ks) => .obj
      [("path", .str (pathStr p)),
       ("fields", .arr (ks.map fun (k, a, b) => .obj
         [("field", .str (fieldStr k)), ("main", valJ a), ("mine", valJ b)]))])
    -- the board's values are whole task fields: name the field, not its text
    let conflictLine := fun (p : List String) (k : Fields.Key) (a b : Option Fields.Val) =>
      if isBoard p then
        match k with
        | [i] => s!"field conflict: {pathStr p} task {i} (removed on one side, changed on the other)\n"
        | [i, n] => s!"field conflict: {pathStr p} task {i} field {n} (changed on both sides)\n"
        | _ => s!"field conflict: {pathStr p} {fieldStr k}\n"
      else s!"field conflict: {pathStr p} {fieldStr k} (main {valS a}, yours {valS b})\n"
    let texts : List String := if json then [] else
      (fc.flatMap fun (p, ks) => ks.map fun (k, a, b) => conflictLine p k a b) ++
      (un.map fun p => s!"{pathStr p} did not parse as a typed file; merged as lines\n") ++
      -- C15b-D1: the import edge that made it stale
      (staleVia inp st r).map (fun (_, ch) =>
        s!"stale through imports: {" → ".intercalate (ch.map pathStr)} (the last changed on main since your base)\n") ++
      -- C15d: a line conflict whose fields merge cleanly (the client's follow-up asks for it)
      (if Flag.conflicted ∈ r.flags then
        mg.map fun (p, _) => s!"field merge: {pathStr p} merges cleanly by field\n" else [])
    (ev ++ texts.map say ++
      (if fc.isEmpty then [] else
        [event inp.now "field_conflict" [("workspace", .str c.info.agent),
          ("change", .num c.id), ("paths", fcJ)]]),
     xj ++ [("stale_via", .arr ((staleVia inp st r).map fun (q, ch) => .obj
              [("path", .str (pathStr q)), ("via", .arr (ch.map fun p => .str (pathStr p)))])),
            ("field_conflicts", fcJ),
            ("field_unparsed", .arr (un.map fun p => .str (pathStr p))),
            -- the typed merge of each clean typed path: what a resolver writes
            ("field_merged", .arr (mg.map fun (p, t) => .obj
              [("path", .str (pathStr p)), ("text", .str t)]))],
     max code (if fc.isEmpty then exitOk else exitFlagged))

/-- The theorems P4 restored in landing `c` of workspace `files` on base `b`
(the first reply's `p4_dropped`), for its retry: none when `c`'s snapshot is the
workspace, else P4 again on the state before `c` (`pre c`, `preSt`) (D17). -/
def p4Dropped (st : FState) (pre : ChangeId → Option FState) (files : List (List String × Bytes))
    (b : Base) (c : ChangeId) : List (List String × String) :=
  if viewFiles (st.changeView c) == some (mkWorkspace files) then [] else
  match pre c with
  | some s0 => (p4On s0 files (baseOn s0 b).1).2
  | none => []

/-- `p4Dropped` on the store `(o, l)`, loaded. -/
def retryDropped (inp : Input) (b : Base) (c : ChangeId) (o l : Bytes) : List (List String × String) :=
  match FState.load o l with
  | .ok st => p4Dropped st (preSt st) inp.files b c
  | .error _ => []

/-- A retry: the reply of the landing of `c` on base `b`, from the store as it
was just after it (with the snapshot's and merge's messages, as `landWith`
prints them). -/
def retryActs (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base) (c : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let p := storePrefix o l c
  (if json then [] else match b with
    | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
    | .head _ => [say s!"change {c} landed\n"]) ++
  landReply inp json ws dir c extra (retryDropped inp b c p.1 p.2) true p.1 p.2

/-- `resolve`'s extra: each named item's status after the landing, and its event. -/
def resolveExtra (now : Nat) (ws : String) (ids : List String) (st : FState) (S : List (Change R)) (c : Change R)
    (_ : Report) : List Action × List (String × J) × Nat :=
  -- `S` is the reply's store, `storeOf st` (`landReply`), not a second copy (`itemsWith_eq`)
  let its := match itemsWith st S with | .ok its => its | .error _ => []
  let still := ids.filter fun id => its.any fun it => it.id == id && it.isOpen
  let done := ids.filter (· ∉ still)
  ([event now "resolve" [("workspace", .str ws), ("change", .num c.id), ("ids", .arr (ids.map .str)),
      ("resolved", .arr (done.map .str)), ("open", .arr (still.map .str))]],
   [("resolved", .arr (done.map .str)), ("open", .arr (still.map .str)),
    ("open_by", .obj (still.map fun id => (id, .arr (((its.find? (·.id == id)).map itemOpenBy).getD [] |>.map .str))))],
   if still.isEmpty then exitOk else exitUnresolved)

/-! ## Running a command -/

/-- The checkout a single-head frontier gets: head change `f`, recorded as the base.

ONE implementation. This exact line stood in SIX places -- `headWorkspace`, `headWorkspaceOn`,
`headWorkspaceOnK`, `headWorkspaceT` and twice more inside `MergeOn` -- so the decision it
encodes was six decisions. That decision is the one behind C31-R-stale-base-tree: `--base head`
records a NUMBERED base (`.change f`), which is why `baseOn`'s numbered arm returns
`(some n, true)` unconditionally and why the "main has moved" guard, duplicated about sixty
times, is unreachable in production. Changing what a head checkout records is now a one-line
change here instead of six. -/
def headCheckoutOf (inp : Input) (json : Bool) (n : String) (st : FState) (f : ChangeId) :
    List Action :=
  checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f)

/-- A workspace on the head. With one head change `f`, it is based on `f`.
With several, `merge-heads` first lands a change with no content of its own on
all of them (conflicted or not), and the workspace is based on it, so it lands
like any other: never refused, even if `main` moves. -/

def headWorkspace (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) : List Action :=
  match st.frontier with
  | [f] => headCheckoutOf inp json n st f
  | _ =>
    let cid := st.nextChange
    let a1 := Fast.run (.mergeHeads n "merge heads") o l []
    if !snapAppends a1 then failA json (errText a1) else
    let d1 := (⟨o, l⟩ : Disk).performAll a1
    match FState.load d1.objs d1.log with
    | .error e => failA json e
    | .ok st1 => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))

/-! ## A read-only view of main's heads (C31-G7-head-view)

`workspace new NAME --base head --view` checks out the files a `--base head`
would, without landing the merge change that one lands. What it cannot share is
the marker: `checkoutActs` writes `marker.render` into `WS/.mochi/base`, puts
`marker.toJ` in the report and in the `workspace_new` event, and **every `Base`
round-trips** through `Base.render`/`Base.parse` -- so a marker nothing can be
based on is not a `Base`, and the two action lists differ at the marker and
nowhere else. The statements are in `Mochi/Impl/Agent/HeadView.lean`, which is
downstream of this file because they need `Remote.WsNewB.notAppend`. -/

/-- What a checkout writes as its base: a rendering for `WS/.mochi/base` and the
report, and a JSON form for `--json` and for the `workspace_new` event. A `Base`
gives one (`Marker.ofBase`); so does a view, which is not a `Base`. -/
structure Marker where
  render : String
  toJ : J

def Marker.ofBase (m : Base) : Marker := ⟨m.render, m.toJ⟩

/-- `WS/.mochi/base` of a read-only view: the heads it is of, under a word
`Base.parse` does not take, so nothing can be based on it and nothing can land
from it. Readable on purpose -- a person looking at the file should see what it
is. -/
def viewMark (fr : List ChangeId) : String :=
  "view" ++ String.join (fr.map fun i => s!" {i}") ++ "\n"

def viewMarker (fr : List ChangeId) : Marker :=
  ⟨viewMark fr, .obj [("view", .arr (fr.map .num))]⟩

/-! ## The checkout, with the marker left open -/

/-- `Cli.checkoutOut` over a `Marker`. -/
def checkoutOutMark (json : Bool) (ws dir : String) (m : Marker) (n : Nat)
    (conflicted : List (List String)) : List Action :=
  if json then
    [outJ (.obj [("ok", .bool true), ("workspace", .str ws), ("path", .str dir),
      ("base", m.toJ), ("files", .num n),
      ("conflicted", .arr (conflicted.map fun p => .str (pathStr p))), ("exit", .num exitOk)])]
  else [say s!"workspace {ws} at {dir} with {n} files (base: {m.render.trimAscii})\n"] ++
    conflicted.map fun p => say (s!"conflicted: {pathStr p} (sides in {dir}/.mochi/conflicts/)\n" ++
      s!"  {pathStr p} is conflicted on main: this workspace has its first side only. A landing that " ++
      "writes it replaces every side, so leave it alone unless you are resolving it (C31-G11).\n")

/-- **It is `Cli.checkoutOut`** on a `Base`'s marker. -/
theorem checkoutOutMark_ofBase (json : Bool) (ws dir : String) (m : Base) (n : Nat)
    (conflicted : List (List String)) :
    checkoutOutMark json ws dir (.ofBase m) n conflicted = checkoutOut json ws dir m n conflicted := rfl

/-- `Cli.checkoutActs` over a `Marker`. -/
def checkoutMark (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (m : Marker) : List Action :=
  let tops := (v.get treePath).treeOps.toList
  let t := lenientTree tops
  let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
  let conflicted := (files.filter fun (f, _) => (v.fileLines f).isNone || (treeConflicts tops).contains f).map (·.2)
  [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
   safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActs st v dir) ++
    [safeWrite (baseFile dir) m.render.toUTF8.toList, safeWrite (readsFile dir) [],
     safeWrite (modesFile dir) (modesText tops files)] ++
    checkoutOutMark json ws dir m files.length conflicted ++
    [event now "workspace_new" [("workspace", .str ws), ("base", m.toJ)], .exit exitOk]

/-- **It is `Cli.checkoutActs`** on a `Base`'s marker: the generalisation adds
nothing and loses nothing. -/
theorem checkoutMark_ofBase (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (m : Base) :
    checkoutMark now json ws st v dir (.ofBase m) = checkoutActs now json ws st v dir m := rfl

/-! ## The head checkout, read-only -/

/-- The `merge-heads` batch a `--base head` on several heads lands. -/
def mergeBatch (n : String) (o l : Bytes) : List Action :=
  Fast.run (.mergeHeads n "merge heads") o l []

/-- The state a `--base head` checks out from when main has several heads: the
merge applied to the two files **in memory**, which is what `Cli.headWorkspace`
already computes before it commits anything. -/
def mergedState (o l : Bytes) (a1 : List Action) : Except String FState :=
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  FState.load d1.objs d1.log

/-- A read-only view of main's heads: `Cli.headWorkspace`'s checkout with a marker
nothing can be based on, and the merge never committed. Line for line it is
`headWorkspace` with `Marker.ofBase` replaced by `viewMarker` and `mergeThen json
a1` dropped. -/
def headView (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) : List Action :=
  match st.frontier with
  | [f] => checkoutMark inp.now json n st (st.changeView f) (wsDir n) (viewMarker [f])
  | _ =>
    let cid := st.nextChange
    let a1 := mergeBatch n o l
    if !snapAppends a1 then failA json (errText a1) else
    match mergedState o l a1 with
    | .error e => failA json e
    | .ok st1 =>
      checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker st.frontier)

/-! ## The obligation queue (C14 P6) -/

/-- The open obligations of a state, with their holders. -/
def queue (st : FState) : List (String × DeclFact × Option String) :=
  (obligations (textFacts (Search.fastSource st st.headView))).map fun (k, d) => (k, d, holder (storeOf st) (mainOf st) k)

def holderJ : Option String → Json.J
  | some a => .str a
  | none => .null

def obligationsActs (json : Bool) (st : FState) : List Action :=
  let q := queue st
  let code := if q.isEmpty then exitOk else exitOpen
  (if json then
    [outJ (.obj [("ok", .bool true), ("obligations", .arr (q.map fun (k, d, h) =>
        .obj [("id", .str k), ("decl", .str d.id), ("path", .str (pathStr d.path)), ("line", .num d.line),
          ("holder", holderJ h)])),
      ("unclaimed", .arr ((q.filter (·.2.2.isNone)).map fun x => .str x.1)), ("exit", .num code)])]
  else if q.isEmpty then [say "no obligations\n"]
  else q.map fun (k, d, h) =>
    say s!"{k}  {pathStr d.path}:{d.line}  {match h with | some a => "claimed by " ++ a | none => "unclaimed"}\n") ++
  [.exit code]

/-- Land a claim or release of `o` by `a` (a `merge-heads` change with that
intent), then check on the reloaded store that `o`'s holder is `want`. -/
def noteWith (inp : Input) (json : Bool) (o l : Bytes) (a kind ob : String) (want : Option String) :
    List Action :=
  let intent := if kind = "claim" then claimIntent ob else releaseIntent ob
  let a1 := Fast.run (.mergeHeads a intent) o l []
  if !snapAppends a1 then failA json (errText a1) else
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  match FState.load d1.objs d1.log with
  | .error e => failA json e
  | .ok st1 =>
    let h := holder (storeOf st1) (mainOf st1) ob
    if h ≠ want then failA json s!"internal error: {ob} is not {kind}ed after landing" else
    noOut json a1 ++
    [if json then outJ (.obj [("ok", .bool true), ("obligation", .str ob), ("holder", holderJ h),
        ("change", .num (st1.nextChange - 1)), ("exit", .num exitOk)])
     else say s!"{ob}: {match h with | some x => "claimed by " ++ x | none => "released"}\n",
     event inp.now kind [("workspace", .str a), ("obligation", .str ob), ("change", .num (st1.nextChange - 1))],
     .exit exitOk]

/-- `claim`: refused if another agent holds `o`; nothing to do if `a` holds it. -/
def claimActs (inp : Input) (json : Bool) (o l : Bytes) (st : FState) (ob a : String) : List Action :=
  match (queue st).find? (·.1 == ob) with
  | none => failA json s!"unknown obligation {ob} (see mochi obligations)"
  | some (_, _, some h) =>
    if h = a then [if json then outJ (.obj [("ok", .bool true), ("obligation", .str ob), ("holder", .str a),
        ("exit", .num exitOk)]) else say s!"{ob}: already claimed by {a}\n", .exit exitOk]
    else failA json s!"{ob} is claimed by {h}"
  | some (_, _, none) => noteWith inp json o l a "claim" ob (some a)

/-- `release`: only by the holder. -/
def releaseActs (inp : Input) (json : Bool) (o l : Bytes) (st : FState) (ob a : String) : List Action :=
  match (queue st).find? (·.1 == ob) with
  | some (_, _, some h) =>
    if h = a then noteWith inp json o l a "release" ob none else failA json s!"{ob} is claimed by {h}, not {a}"
  | some (_, _, none) => failA json s!"{ob} is not claimed"
  | none => failA json s!"unknown obligation {ob} (see mochi obligations)"

/-! ## Refresh

`mochi refresh WS` moves a workspace onto the head of `main` and keeps its
edits, without landing anything: the cheap path after a stale flag with no
conflict, so the agent re-runs its tests on `main` instead of handing off.

The workspace is landed in memory exactly as `land` would land it
(`landStore`: snapshot on its base, merge), and its files become that
landing's `main`; the store is not written (`refresh_store`: nothing, or one
`merge-heads` when `main` has several heads, as `workspace new --base head`).
It is refused, and the workspace left alone, if that landing would conflict,
if `main` already has an open conflict (exit 4, `refuseOpen`, `refresh_open`), or if a file read since the last landing (the pending read set) would change:
the next landing's read set names files of its base, so every pending read
must still be what the agent read (`refresh_reads`). It lists what changed
between the old base and the new one in the files the base change read, as
hunks, and the other changed files by name. -/

/-- The files whose content differs between views `u` and `v`, as paths. -/
def changedPaths (u v : FView) : List (List String) :=
  let paths (w : FView) : List (List String) :=
    let tops := (w.get treePath).treeOps.toList
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => ((liveFiles tops t).filter fun (_, p) => !p.contains ".mochi").map (·.2)
  ((paths u ++ paths v).eraseDups).filter fun p => fileAt u p != fileAt v p

/-! ### C27-R-refreshcost: `changedPaths` without a tree flatten per path

`changedPaths` above filters by `fileAt u p != fileAt v p`, and `fileAt w p`
(line 845) re-reads `w`'s tree ops, re-flattens the whole tree (`TreeK.flatten`),
re-enumerates every live file and searches that list for `p` before reading the one
file. So the filter costs a whole-tree flatten per path.

Measured with `landprof STORE WS refresh` on a copy of change 672: a refresh of a
1,254-file workspace spent **156,990 ms** in `changedPaths`, which returned the empty
list (the two views were identical), while every other term of that plan was about
1.5 s -- `undecided` 693/816 ms, `viewFilesAny` 1,116/1,000 ms, `landStoreOnK`
1,520 ms, `reportAfterK` 1,591 ms. In production this call is the 766-902 s of a
refresh, against 2.6-8.7 s for one on a small workspace.

`changedPathsF` flattens each tree once and reuses that list for every path. It is
the shape `Foot.RefreshRd.changedIndexed` already uses for the footprint view
(`changedIndexed_eq`); this is the `FView` the daemon's planners use.

The `@[csimp]` lemma replaces `changedPaths` in compiled code, as
`Sha1.hashWith_eq_fast` and `addC_eq_addCF` do for theirs, so **no definition and no
theorem statement changes and every proof about `changedPaths` still applies**. That
matters here: `refreshOn` below, and `refreshOnFIK`, `refreshOnFI`, `refreshMergeOn`,
`PlanI`, `PlanT` and `MergeOn` all call it, and several theorems unfold them. It sits
beside the definition rather than in its own module because the compiler applies a
`csimp` lemma only where it is in scope, and `refreshOn` is in this file.

Still quadratic, and left alone deliberately: the per-path search of the flattened
list, and `eraseDups` over both views' paths. Both are cheap beside a tree flatten,
and keeping the structure identical to `changedIndexed` keeps the proof two lines.
-/

/-- `w`'s live files, flattened once. -/
def pathIndexF (w : FView) : Option (List (Tree.Inode × List String)) :=
  (TreeK.flatten ⟨(w.get treePath).treeOps.toList⟩).map (liveFiles (w.get treePath).treeOps.toList)

/-- `fileAt` against an already-flattened index. -/
def indexedFileF (w : FView) (ix : Option (List (Tree.Inode × List String)))
    (p : List String) : Option (List Bytes) :=
  match ix with
  | none => none
  | some fs => match fs.find? (·.2 == p) with
    | none => none
    | some (f, _) => (w.fileLines f).map (·.map (·.2))

theorem indexedFileF_eq (w : FView) (p : List String) :
    indexedFileF w (pathIndexF w) p = fileAt w p := by
  simp only [indexedFileF, pathIndexF, fileAt]
  cases h : TreeK.flatten ⟨(w.get treePath).treeOps.toList⟩ <;> simp only [h, Option.map_some, Option.map_none] <;> rfl

theorem indexedPathsF_eq (w : FView) :
    (((pathIndexF w).getD []).filter fun (_, p) => !p.contains ".mochi").map (·.2)
      = (match TreeK.flatten ⟨(w.get treePath).treeOps.toList⟩ with
         | none => []
         | some t => ((liveFiles (w.get treePath).treeOps.toList t).filter
             fun (_, p) => !p.contains ".mochi").map (·.2)) := by
  unfold pathIndexF
  cases h : TreeK.flatten ⟨(w.get treePath).treeOps.toList⟩
  · simp [h]
  · rfl

/-- `changedPaths` with each tree flattened once instead of once per path. -/
def changedPathsF (u v : FView) : List (List String) :=
  let ui := pathIndexF u
  let vi := pathIndexF v
  let ps := fun ix => (((ix : Option (List (Tree.Inode × List String))).getD []).filter
    fun (_, p) => !p.contains ".mochi").map (·.2)
  ((ps ui ++ ps vi).eraseDups).filter fun p => indexedFileF u ui p != indexedFileF v vi p

@[csimp] theorem changedPaths_eq_F : @changedPaths = @changedPathsF := by
  funext u v
  simp only [changedPathsF, indexedPathsF_eq, indexedFileF_eq, changedPaths]

/-- The workspace's writes to become `W`: changed or new files, and files `W` does not have removed. -/
def syncActs (dir : String) (have_ W : List (List String × Bytes)) : List Action :=
  (W.flatMap fun (p, b) => if have_.lookup p == some b then [] else [mkParent dir p, safeWrite (underDir dir p) b]) ++
  (have_.filterMap fun (p, _) => if (W.lookup p).isSome then none else some (.rmtree (underDir dir p)))

/-- The workspace's own bytes at a path the view it is being synced to does not have: an
edit, or a file the workspace wrote, at a path `main` has removed or re-created. `syncActs`
deletes a path `W` does not have, and these bytes are in no change -- the workspace never
landed them -- so they would be left in no file on the machine
(C27-R-refresh-drops-edit, found by `tools/fuzz`). `land` keeps them and opens a dropped
item; `refresh` keeps the file and names it: the kept entries are appended to the view the
sync runs against, so the sync neither deletes a kept edit nor writes over it, and `syncActs`
itself is unchanged.

`baseAt` is the workspace's own base view, rendered as the checkout wrote it
(`joinLines`): a file still holding its base's checkout bytes is not an edit, and syncing it
away loses nothing, since those bytes are the base change's. -/
def keptEdits (files : List (List String × Bytes)) (baseAt : List String → Option Bytes)
    (W : List (List String × Bytes)) : List (List String × Bytes) :=
  files.filter fun (p, b) => (W.lookup p).isNone && baseAt p != some b && !p.contains ".mochi"

/-- Paths `main` now holds **at a different key** than the workspace's base did: it removed
the path and re-created it, so a landing of the workspace's edit cannot reach main's file and
drops it. `land` has the guard and says so in as many words ("another landing removed or
re-created it without them; they are open as F<n>"); `refresh` reads the same condition off
the two views, which every layer can do -- the read paths carry head-only sources
(`LogF.srcH`, whose store is empty), so a history scan would silently find nothing
(C27-R-refresh-drops-edit-recreated, found by `tools/fuzz`). -/
def recreated (baseTops newTops : List Tree.Op) : List (List String) :=
  -- `liveKeys newTops` walks the whole tree history, so it is bound ONCE here: inside the
  -- loop it was one walk per base file, which cost production 28 minutes a refresh
  -- (C27-R-refresh-recreated-cost): 46,051 ms to 52 ms on a 2,059-file tree.
  let newKeys := liveKeys newTops
  (liveKeys baseTops).filterMap fun x =>
    match newKeys.find? fun q => q.2 == x.2 with
    | some y => if y.1 == x.1 then none else some x.2
    | none => none

/-- The view with the re-created paths **the workspace holds its own bytes at** taken out, so
that there the workspace's file is what the sync sees: `keptEdits` keeps it and nothing writes
over it. A re-created path the workspace has not edited stays in the view and is updated as
before -- resolving a conflict re-creates the path too, and a workspace that only holds a side
of it must still get `main`'s resolved file. -/
def dropView (W files : List (List String × Bytes)) (baseAt : List String → Option Bytes)
    (lost : List (List String)) : List (List String × Bytes) :=
  W.filter fun q =>
    !(lost.contains q.1 && (files.lookup q.1).isSome && baseAt q.1 != files.lookup q.1)

def changedCaches (u v : FileCache) : List (List String) :=
  let ps := fun (c : FileCache) => (c.paths.get.filter fun (_, p) => !p.contains ".mochi").map (·.2)
  ((ps u ++ ps v).eraseDups).filter fun p => u.lookup p != v.lookup p

theorem changedCaches_eq (u v : FView) : changedCaches (fileCache u) (fileCache v) = changedPaths u v := by
  unfold changedCaches
  rw [fileCache_lookup, fileCache_lookup]
  simp only [changedPaths, fileCache, Thunk.get]
  cases TreeK.flatten ⟨(u.get treePath).treeOps.toList⟩ <;>
    cases TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ <;> rfl


/-! `List.eraseDups` keeps the first occurrence of each element, and tests
membership against the accumulator with `List.any` -- quadratic. `refresh`'s
`changedCaches` runs it over both views' path lists together: on a copy of
production at change 1145 that is 2,302 + 2,346 = 4,648 paths, about 10.8 M
list-of-string comparisons, and 6,404 ms, the third largest term of a refresh.
A hash set standing in for that membership test keeps the same accumulator and
so the same output, including the order of first occurrence. -/

/-- `List.eraseDupsBy.loop (· == ·)` with a hash set alongside the accumulator,
answering the membership test it already asks. -/
def eraseDupsHLoop {α : Type} [BEq α] [Hashable α] :
    List α → List α → Std.HashSet α → List α
  | [], bs, _ => bs.reverse
  | a :: as, bs, s =>
    match s.contains a with
    | true => eraseDupsHLoop as bs s
    | false => eraseDupsHLoop as (a :: bs) (s.insert a)

/-- The set holds exactly what the accumulator does, so the two loops agree. -/
theorem eraseDupsHLoop_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] :
    ∀ (as bs : List α) (s : Std.HashSet α),
      (∀ x, s.contains x = bs.any (fun b => x == b)) →
      eraseDupsHLoop as bs s = List.eraseDupsBy.loop (· == ·) as bs
  | [], bs, _, _ => rfl
  | a :: as, bs, s, h => by
    simp only [eraseDupsHLoop, List.eraseDupsBy.loop, h a]
    cases hb : bs.any (fun b => a == b) with
    | true => exact eraseDupsHLoop_eq as bs s h
    | false =>
      refine eraseDupsHLoop_eq as (a :: bs) (s.insert a) ?_
      intro x
      rw [Std.HashSet.contains_insert, h x, List.any_cons]
      cases hx : (x == a) with
      | true => simp only [eq_of_beq hx, BEq.refl, Bool.true_or]
      | false =>
        have : (a == x) = false := by
          cases hy : (a == x) with
          | true => rw [eq_of_beq hy, BEq.refl] at hx; exact absurd hx (by simp)
          | false => rfl
        simp only [this, Bool.false_or]

/-- `List.eraseDups`, with the accumulator's membership test answered by a hash
set rather than a scan. -/
def eraseDupsH {α : Type} [BEq α] [Hashable α] (as : List α) : List α :=
  eraseDupsHLoop as [] ∅

theorem eraseDupsH_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (as : List α) :
    eraseDupsH as = as.eraseDups := by
  refine eraseDupsHLoop_eq as [] ∅ ?_
  intro x
  simp only [Std.HashSet.contains_empty, List.any_nil]

/-- `changedCaches` with the quadratic dedup replaced. -/
def changedCachesH (u v : FileCache) : List (List String) :=
  let ps := fun (c : FileCache) => (c.paths.get.filter fun (_, p) => !p.contains ".mochi").map (·.2)
  (eraseDupsH (ps u ++ ps v)).filter fun p => u.lookup p != v.lookup p

/-- **Same list, including the order of first occurrence.** -/
@[csimp] theorem changedCaches_eq_H : @changedCaches = @changedCachesH := by
  funext u v
  simp only [changedCaches, changedCachesH, eraseDupsH_eq]

#print axioms eraseDupsH_eq
#print axioms changedCaches_eq_H

/-- The open flagged landings of workspace `w`. -/
def openOf (st : FState) (w : String) : List String :=
  match items st with
  | .ok its => (its.filter fun it => it.isOpen && it.id.startsWith "L" &&
      (match it.json with
       | .obj fs => match fs.lookup "workspace" with
         | some (.str x) => x == w
         | _ => false
       | _ => false)).map (·.id)
  | .error _ => []

/-- Refresh refused because `main` itself has open conflicts `cs` (file
conflicts as `(F id, path)`), which the workspace's own edits did not make:
a workspace holds one content per file, and `main` has none for a conflicted
file, so there is nothing to refresh onto. Exit 4 (`exitOpen`);
only prints (`refuseOpen_prints`). -/
def refuseOpen (json : Bool) (ws : String) (cs : List (Nat × List String)) : List Action :=
  let shown := if cs.isEmpty then "the tree" else ", ".intercalate (cs.map fun (f, p) => s!"F{f} {pathStr p}")
  (if json then
    [outJ (.obj [("ok", .bool false), ("workspace", .str ws),
      ("error", .str "main has open conflicts (not from your edits); resolve them first, or land your edits"),
      ("conflicts", .arr (cs.map fun (f, p) => .obj [("id", .str s!"F{f}"), ("path", .str (pathStr p))])),
      ("exit", .num exitOpen)])]
   else
    [.err (s!"refresh refused: main has open conflicts that are not from your edits ({shown}), so there is no " ++
      s!"single main to move the workspace onto. Resolve them first (mochi conflicts; in a new workspace " ++
      s!"on main, mochi resolve ID --workspace NEW), or land your edits as they are (mochi land {ws}); " ++
      "your workspace is unchanged\n")]) ++ [.exit exitOpen]

/-! A historical conflict has no line document to replay against. Compare
the checkout, not a synthetic landing. Only copy independent workspace changes
onto a strict, resolved target. A missing local path is a deletion. -/
namespace HistoricalRefresh

abbrev Names := List (List String)

def names {α : Type} (w : List (List String × α)) : Names := w.map Prod.fst

def same {α : Type} (eq : α → α → Bool) (a b : List (List String × α)) :
    List String → Bool :=
  let u := PathCache.firstMap a
  let v := PathCache.firstMap b
  fun p => match u[p]?, v[p]? with
    | some x, some y => eq x y
    | none, none => true
    | _, _ => false

def edits (base mine : Names) (unchanged : List String → Bool) : Names :=
  (base ++ mine).filter fun p => !unchanged p

def overlay {α : Type} (localPaths : Names) (files target : List (List String × α)) :=
  (target.filter fun x => !localPaths.contains x.1) ++
  (files.filter fun x => localPaths.contains x.1)

/-- A server cannot observe the client's path comparison. Require a
distinguishing pair of ASCII components even after case folding. Other
components may be aliases, including after Unicode normalization. -/
def separate : List String → List String → Bool
  | a :: ps, b :: qs =>
    (a.length == a.utf8ByteSize && b.length == b.utf8ByteSize &&
     a.toLower != b.toLower) || separate ps qs
  | _, _ => false

theorem separate_prefix {p q : List String} (h : separate p q = true) :
    (p.map String.toLower).isPrefixOf (q.map String.toLower) = false ∧
    (q.map String.toLower).isPrefixOf (p.map String.toLower) = false := by
  induction p generalizing q with
  | nil => simp [separate] at h
  | cons a ps ih =>
    cases q with
    | nil => simp [separate] at h
    | cons b qs =>
      by_cases e : a.toLower = b.toLower
      · have recCall : separate ps qs = true := by simpa [separate, e] using h
        simpa [List.isPrefixOf, e] using ih recCall
      · simp [List.isPrefixOf, e, Ne.symm e]

/-- A conflict may be re-keyed by resolution. Other edited paths must
still name the very same file with the same bytes and kind. A local addition
must not collide with a file or directory on the target. -/
def independent (a b : List Tree.Op) (target : Names) (stable : List String → Bool)
    (paths : Names) : Bool :=
  let old := liveKeys a
  let new := liveKeys b
  paths.all fun p =>
    stable p && !p.contains ".mochi" &&
    (target.all fun q => separate p q || paths.contains q) &&
    match old.find? (·.2 == p), new.find? (·.2 == p) with
    | none, none => target.all fun q => !p.isPrefixOf q && !q.isPrefixOf p
    | some (i,_), some (j,_) => i == j && (TreeK.modeOf a i).isSome &&
        TreeK.modeOf a i == TreeK.modeOf b j
    | _, _ => false

/-- Every target file the overlay can install is separate from each
preserved edit, including additions and deletions. An exact local edit
of the target path is safe because the overlay never installs that row. -/
theorem independent_separate {a b target stable paths p q}
    (h : independent a b target stable paths = true) (hp : p ∈ paths)
    (hq : q ∈ target) (ht : q ∉ paths) :
    separate p q = true := by
  have ok := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true] at ok
  simpa [ht] using List.all_eq_true.mp ok.1.2 q hq

#print axioms separate_prefix
#print axioms independent_separate

def allowed (us uh : List (Nat × List String)) (a b : List Tree.Op)
    (base mine target paths : Names) (stable : List String → Bool) : Bool :=
  !us.isEmpty && uh.isEmpty &&
  (TreeK.flatten ⟨a⟩).isSome && (TreeK.flatten ⟨b⟩).isSome &&
  (recreated a a).isEmpty &&
  (us.all fun x => !paths.contains x.2 && base.contains x.2 && target.contains x.2) &&
  independent a b target stable paths &&
  mine.all fun p => paths.contains p || (base.contains p && target.contains p)

theorem resolved {us uh a b base mine target paths stable}
    (h : allowed us uh a b base mine target paths stable = true) :
    uh = [] ∧ ∀ x ∈ us, x.2 ∉ paths ∧ x.2 ∈ base ∧ x.2 ∈ target := by
  simp only [allowed, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  refine ⟨h.1.1.1.1.1.1.2, fun x hx => ?_⟩
  simpa [and_assoc] using h.1.1.2 x hx

theorem covered {us uh a b base mine target paths stable}
    (h : allowed us uh a b base mine target paths stable = true) :
    recreated a a = [] ∧ ∀ p ∈ mine, p ∈ paths ∨ (p ∈ base ∧ p ∈ target) := by
  simp only [allowed, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  exact ⟨h.1.1.1.2, fun p hp => by simpa using h.2 p hp⟩

theorem retains {α : Type} (paths : Names) (files target : List (List String × α))
    (p : List String) (hp : p ∈ paths) :
    (overlay paths files target).filter (·.1 == p) = files.filter (·.1 == p) := by
  simp only [overlay, List.filter_append, List.filter_filter]
  have no : (target.filter fun x => x.1 == p && !paths.contains x.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _
    by_cases hx : x.1 = p <;> simp [hx, hp]
  rw [no, List.nil_append]
  apply List.filter_congr
  intro x _
  by_cases hx : x.1 = p <;> simp [hx, hp]

def proposed {α : Type} (eq : α → α → Bool) (base files : List (List String × α)) :=
  edits (names base) (names files) (same eq base files)

def check {α : Type} (eq : α → α → Bool) (us uh : List (Nat × List String))
    (a b : List Tree.Op) (base files target : List (List String × α)) : Bool :=
  allowed us uh a b (names base) (names files) (names target)
    (proposed eq base files) (same eq base target)

def destination {α : Type} (eq : α → α → Bool) (dirty : Bool)
    (base files target : List (List String × α)) :=
  if dirty then overlay (proposed eq base files) files target else target

private def byPath (keys : List (Tree.Inode × List String)) :=
  PathCache.firstMap (keys.map fun x => (x.2, x.1))

private theorem findPath (keys : List (Tree.Inode × List String)) (p : List String) :
    ((byPath keys)[p]?).map (fun f => (f,p)) = keys.find? (·.2 == p) := by
  unfold byPath
  rw [PathCache.firstMap_get]
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f,q⟩ := x
    by_cases hp : p = q
    · subst q
      simp
    · have hne : (p == q) = false := beq_eq_false_iff_ne.mpr hp
      simp [List.lookup_cons, hne, Ne.symm hp, ih]

def overlayFast {α : Type} (localPaths : Names) (files target : List (List String × α)) :=
  let localSet := Std.HashSet.ofList localPaths
  (target.filter fun x => !localSet.contains x.1) ++
  (files.filter fun x => localSet.contains x.1)

@[csimp] theorem overlay_eq_fast : @overlay = @overlayFast := by
  funext α localPaths files target
  simp only [overlayFast, overlay, Std.HashSet.contains_ofList]

def independentFast (a b : List Tree.Op) (target : Names) (stable : List String → Bool)
    (paths : Names) : Bool :=
  let old := byPath (liveKeys a)
  let new := byPath (liveKeys b)
  let am := TreeK.groups a
  let bm := TreeK.groups b
  let localSet := Std.HashSet.ofList paths
  paths.all fun p =>
    stable p && !p.contains ".mochi" &&
    (target.all fun q => separate p q || localSet.contains q) &&
    match old[p]?.map (fun i => (i,p)), new[p]?.map (fun i => (i,p)) with
    | none, none => target.all fun q => !p.isPrefixOf q && !q.isPrefixOf p
    | some (i,_), some (j,_) =>
      let k := ModeIndex.lookup am i
      i == j && k.isSome && k == ModeIndex.lookup bm j
    | _, _ => false

@[csimp] theorem independent_eq_fast : @independent = @independentFast := by
  funext a b target stable paths
  simp only [independentFast, independent, findPath, ModeIndex.lookup_groups,
    Std.HashSet.contains_ofList] <;> rfl

/-- Index the name coverage checks and the identity comparison on
the base. Keep the first occurrence even on a malformed view. -/
def allowedFast (us uh : List (Nat × List String)) (a b : List Tree.Op)
    (base mine target paths : Names) (stable : List String → Bool) : Bool :=
  let old := liveKeys a
  let byName := PathCache.firstMap (old.map fun x => (x.2, x.1))
  let before := Std.HashSet.ofList base
  let after := Std.HashSet.ofList target
  let changed := Std.HashSet.ofList paths
  !us.isEmpty && uh.isEmpty &&
  (TreeK.flatten ⟨a⟩).isSome && (TreeK.flatten ⟨b⟩).isSome &&
  (old.filterMap fun x => match byName[x.2]? with
    | some f => if f == x.1 then none else some x.2
    | none => none).isEmpty &&
  (us.all fun x => !changed.contains x.2 && before.contains x.2 && after.contains x.2) &&
  independent a b target stable paths &&
  mine.all fun p => changed.contains p || (before.contains p && after.contains p)

@[csimp] theorem allowed_eq_fast : @allowed = @allowedFast := by
  funext us uh a b base mine target paths stable
  have one (x : Tree.Inode × List String) :
      (match (PathCache.firstMap ((liveKeys a).map fun x => (x.2, x.1)))[x.2]? with
       | some f => if f == x.1 then none else some x.2
       | none => none) =
      (match (liveKeys a).find? fun q => q.2 == x.2 with
       | some y => if y.1 == x.1 then none else some x.2
       | none => none) := by
    rw [PathCache.firstMap_get]
    have ht := PathCache.lookup_paths (liveKeys a) id x.2
    dsimp only [id] at ht
    rw [ht]
    cases (liveKeys a).find? fun q => q.2 == x.2 <;> rfl
  simp only [allowedFast, allowed, recreated, Std.HashSet.contains_ofList, one] <;> rfl

/-- Bind the two maps before entering a path loop. Partially applying
`same` can place both calls to `firstMap` inside the generated worker. -/
@[noinline] def indexed {α : Type} (eq : α → α → Bool)
    (u v : Std.HashMap (List String) α) (p : List String) : Bool :=
  match u[p]?, v[p]? with
  | some x, some y => eq x y
  | none, none => true
  | _, _ => false

/-- Compare the bytes once per distinct path. Preserve the order and
multiplicity of the reference edit list. -/
def proposedFast {α : Type} (eq : α → α → Bool) (base files : List (List String × α)) :=
  let keys := names base ++ names files
  let u := PathCache.firstMap base
  let v := PathCache.firstMap files
  let changed := Std.HashSet.ofList ((eraseDupsH keys).filter fun p => !indexed eq u v p)
  keys.filter fun p => changed.contains p

@[csimp] theorem proposed_eq_fast : @proposed = @proposedFast := by
  funext α eq base files
  unfold proposed proposedFast edits
  apply List.filter_congr
  intro p hp
  apply Bool.eq_iff_iff.mpr
  simp [eraseDupsH_eq, hp, same, indexed] <;> rfl

def checkPaths {α : Type} (eq : α → α → Bool) (us uh : List (Nat × List String))
    (a b : List Tree.Op) (base files target : List (List String × α)) (paths : Names) :=
  allowed us uh a b (names base) (names files) (names target) paths (same eq base target)

def checkPathsFast {α : Type} (eq : α → α → Bool) (us uh : List (Nat × List String))
    (a b : List Tree.Op) (base files target : List (List String × α)) (paths : Names) :=
  let u := PathCache.firstMap base
  let v := PathCache.firstMap target
  allowed us uh a b (names base) (names files) (names target) paths (indexed eq u v)

@[csimp] theorem checkPaths_eq_fast : @checkPaths = @checkPathsFast := rfl

def checkFast {α : Type} (eq : α → α → Bool) (us uh : List (Nat × List String))
    (a b : List Tree.Op) (base files target : List (List String × α)) :=
  checkPathsFast eq us uh a b base files target (proposedFast eq base files)

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext α eq us uh a b base files target
  rw [checkFast, ← proposed_eq_fast]
  rfl

theorem checkPaths_proposed {α : Type} (eq : α → α → Bool) (us uh a b)
    (base files target : List (List String × α)) :
    checkPaths eq us uh a b base files target (proposed eq base files) =
      check eq us uh a b base files target := rfl

def applyPaths {α : Type} (dirty : Bool) (paths : Thunk Names)
    (files target : List (List String × α)) :=
  if dirty then overlay paths.get files target else target

theorem applyPaths_proposed {α : Type} (eq : α → α → Bool) (dirty : Bool)
    (base files target : List (List String × α)) :
    applyPaths dirty (Thunk.mk fun _ => proposed eq base files) files target =
      destination eq dirty base files target := rfl

/-- Index each workspace once, preserving the first entry and action
order. Only the conflicted refresh route uses these indexes. -/
def syncIndexed {α : Type} (eq : α → α → Bool) (bytes : α → Bytes)
    (dir : String) (files target : List (List String × α)) : List Action :=
  let src := PathCache.firstMap files
  let want := PathCache.firstMap target
  (target.flatMap fun (p,b) =>
    if src[p]?.any (fun a => eq a b) then []
    else [mkParent dir p, safeWrite (underDir dir p) (bytes b)]) ++
  (files.filterMap fun (p,_) =>
    if want[p]?.isSome then none else some (.rmtree (underDir dir p)))

theorem syncIndexed_eq (dir : String) (files target : Workspace) :
    syncIndexed (· == ·) id dir files target = syncActs dir files target := by
  have cmp (p : List String) (b : Bytes) :
      (files.lookup p).any (fun a => a == b) = (files.lookup p == some b) := by
    cases files.lookup p <;> rfl
  simp only [syncIndexed, syncActs, PathCache.firstMap_get, cmp, id]

def sync (dir : String) (files target : Workspace) := syncActs dir files target

def syncFast (dir : String) (files target : Workspace) :=
  syncIndexed (· == ·) id dir files target

@[csimp] theorem sync_eq_fast : @sync = @syncFast := by
  funext dir files target
  exact (syncIndexed_eq dir files target).symm

def refusal (n : Nat) (us : List (Nat × List String)) : String :=
  s!"refresh refused: ambiguous historical conflicts or overlapping edits (including path aliases) from base {n} (" ++
    ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
    "). Compare your edits with main and reconcile overlapping paths before retrying."

def explain (ws : String) (n : Nat) (us uh : List (Nat × List String)) : String :=
  if uh.isEmpty then refusal n us else
    s!"refresh refused: main still has conflicts (" ++
      ", ".intercalate (uh.map fun (f, p) => s!"F{f} {pathStr p}") ++
      "). Run mochi conflicts, reconcile the sides, then run mochi resolve F<n> ... --workspace " ++
      wsId ws ++ "."

def movedText (dirty : Bool) (ws : String) (n h : Nat) : String :=
  s!"workspace {wsId ws} moved from change {n} to change {h}" ++
    if dirty then " (kept independent edits)\n" else " (it had no edits)\n"

end HistoricalRefresh

/-- Both loaded planners use the same guard. Defer the target until the
open-head refusal has been ruled out. -/
def conflictedOn (st : FState) (inp : Input) (json : Bool) (ws : String) (n h : Nat)
    (us uh : List (Nat × List String)) : List Action :=
  let dir := wsDir ws
  let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
  let base := viewFilesAny st (st.changeView n)
  let dirty := mine != base
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let target := Thunk.mk fun _ => viewFilesAny st (st.changeView h)
  let paths := Thunk.mk fun _ => HistoricalRefresh.proposed (· == ·) base inp.files
  if dirty && !(uh.isEmpty && HistoricalRefresh.checkPaths (· == ·) us uh
      ((st.changeView n).get treePath).treeOps.toList
      ((st.changeView h).get treePath).treeOps.toList base inp.files target.get paths.get) then
    if us.isEmpty then refuseOpen json (wsId ws) uh else
    failA json (HistoricalRefresh.explain ws n us uh)
  else if !((parseReads inp.reads).filter fun p =>
      nc.lookup p != hc.lookup p).isEmpty then
    failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
  else
    HistoricalRefresh.sync dir inp.files (HistoricalRefresh.applyPaths dirty paths inp.files target.get) ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
        ("base", .num h), ("conflicted", .arr (uh.map fun (_, p) => .str (pathStr p))), ("exit", .num exitOk)])]
     else [say (HistoricalRefresh.movedText dirty ws n h)] ++
       uh.map fun (_, p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
    [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]

/-- Refresh onto head `h` of the store `o`/`l` (state `st`), from base `n`. -/
def refreshOn (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let dir := wsDir ws
  let cid := st.nextChange
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    conflictedOn st inp json ws n h us uh
  else
  let sa := landStore o l inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  match reportData d2.objs d2.log cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := srcOfF st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOf (storeOf st2) i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabel (storeOf st2) i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := (conflictFiles st2 ++ conflictFilesLenient st2).map (·.2) ++ ((treeConflicts (srcOfF st2).tree).eraseDups.filterMap
      fun f => lastPathOf (srcOfF st2) f)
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
    let S := storeOf st
    let src := srcOfF st
    let based := ((S.find? (·.id == n)).map fun c0 =>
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
def refreshOnM (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    conflictedOn st inp json ws n h us uh
  else
  let sa := landStore o l inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  match reportData d2.objs d2.log cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := srcOfF st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOf (storeOf st2) i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabel (storeOf st2) i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := (conflictFiles st2 ++ conflictFilesLenient st2).map (·.2) ++ ((treeConflicts (srcOfF st2).tree).eraseDups.filterMap
      fun f => lastPathOf (srcOfF st2) f)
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
    let S := storeOf st
    let src := srcOfF st
    let based := ((S.find? (·.id == n)).map fun c0 =>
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

@[csimp] theorem refreshOn_eq_M : @refreshOn = @refreshOnM := by
  funext inp json ws o l st n h
  unfold refreshOnM
  simp only [fileCache_lookup, changedCaches_eq] <;> rfl


/-- `mochi refresh WS`. -/
def refreshActs (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOn inp json ws o l st n h
    | _ =>
      let a1 := Fast.run (.mergeHeads (wsId ws) "merge heads") o l []
      if !snapAppends a1 then failA json (errText a1) else
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      match FState.load d1.objs d1.log with
      | .error e => failA json e
      | .ok st1 =>
        mergeThen json a1 (refreshOn inp json ws d1.objs d1.log st1 n (st1.nextChange - 1))

/-! ## Workspace status (`docs/disk.md`) -/

/-- The workspace's files against its base change's: paths whose bytes differ,
paths only the workspace has, paths only the base has. All empty: everything in
the workspace is on `main` (its base is landed), so removing it loses nothing. -/
def wsDiff (mine base : List (List String × Bytes)) : List (List String) × List (List String) × List (List String) :=
  ((mine.filter fun (p, b) => match base.lookup p with | some b' => b != b' | none => false).map (·.1),
   (mine.filter fun (p, _) => (base.lookup p).isNone).map (·.1),
   (base.filter fun (p, _) => (mine.lookup p).isNone).map (·.1))

def wsDiffM (mine base : List (List String × Bytes)) : List (List String) × List (List String) × List (List String) :=
  let mi := PathCache.firstMap mine
  let bi := PathCache.firstMap base
  ((mine.filter fun (p, b) => match bi[p]? with | some b' => b != b' | none => false).map (·.1),
   (mine.filter fun (p, _) => (bi[p]?).isNone).map (·.1),
   (base.filter fun (p, _) => (mi[p]?).isNone).map (·.1))

@[csimp] theorem wsDiff_eq_M : @wsDiff = @wsDiffM := by
  funext mine base
  unfold wsDiffM
  simp only [PathCache.firstMap_get] <;> rfl


/-- `mochi workspace status WS`: the workspace's edits against its base change.
Prints only (`statusActs_all`). `clean` is true exactly when the files are the
base change's files (`wsDiff`). -/
def statusActs (json : Bool) (ws : String) (inp : Input) (st : FState) : List Action :=
  let dir := wsDir ws
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    -- C31-G11: a base with a conflicted file is compared as `workspace new` wrote it (the
    -- first side, `viewFilesAny`), and says which files are conflicted; it is never `clean`,
    -- so `workspace gc` keeps it.
    let v := st.changeView n
    let (W, conf) : List (List String × Bytes) × List (List String) := match viewFiles v with
      | some W => (W, [])
      | none =>
        let tops := (v.get treePath).treeOps.toList
        (viewFilesAny st v, ((liveFiles tops (lenientTree tops)).filter fun (x : Tree.Inode × List String) =>
          (v.fileLines x.1).isNone && !x.2.contains ".mochi").map (·.2))
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    let (chg, add, rem) := wsDiff mine W
    let clean := chg.isEmpty && add.isEmpty && rem.isEmpty && conf.isEmpty
    let ps (l : List (List String)) : J := .arr (l.map fun p => .str (pathStr p))
    let confLines := conf.map fun p =>
      say s!"  conflicted on main: {pathStr p} (this workspace has its first side; the others are in .mochi/conflicts/; a landing that writes it replaces every side)\n"
    (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("base", .num n),
      ("clean", .bool clean), ("changed", ps chg), ("added", ps add), ("removed", ps rem),
      ("base_conflicted", ps conf), ("exit", .num exitOk)])]
    else if clean then [say s!"{wsId ws}: no edits on change {n} (all of it is on main)\n"]
    else [say s!"{wsId ws}: on change {n}, {chg.length} changed, {add.length} added, {rem.length} removed\n"] ++
      (chg.map fun p => say s!"  M {pathStr p}\n") ++ (add.map fun p => say s!"  A {pathStr p}\n") ++
      (rem.map fun p => say s!"  D {pathStr p}\n") ++ confLines) ++ [.exit exitOk]

/-- An agent command on the loaded state `st` of the store `o`/`l` (C18:
`mochid` keeps `st` loaded; `runA` loads it). -/
def runAOn (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  let json := cmd.json
    match cmd with
    | .wsNew n at_ _ =>
      if !validWsName n then failA json s!"invalid workspace name {n}" else
      if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
      match at_ with
      | some i =>
        if st.mainSet.contains i then checkoutActs inp.now json n st (st.changeView i) (wsDir n) (.change i)
        else failA json s!"change {i} has not landed"
      | none => headWorkspace inp json n o l st
    -- C31-G7-head-view: the same checkout with a marker nothing can be based on
    -- and no merge committed (`HeadView.headWorkspace_view`). Defined beside
    -- `headWorkspace` rather than here, so this file keeps one shape per command.
    | .wsView n _ =>
      if !validWsName n then failA json s!"invalid workspace name {n}" else
      if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
      headView inp json n o l st
    | .wsRm n _ =>
      if !validWsName n then failA json s!"invalid workspace name {n}" else
      if inp.base.isEmpty then failA json s!"no workspace {n}" else
      [.rmtree (wsDir n),
       if json then outJ (.obj [("ok", .bool true), ("workspace", .str n), ("exit", .num exitOk)])
       else say s!"removed workspace {n}\n",
       event inp.now "workspace_rm" [("workspace", .str n)], .exit exitOk]
    | .land ws ag it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        match priorLanding st (ag.getD (wsId ws)) it b inp.files with
        | some c => retryActs inp json (wsId ws) dir o l b c fun _ _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 []
          if !us.isEmpty then failA json (undecidedMsg us) else
          landChecked inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
            b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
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
        match items st with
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
          landChecked inp json (wsId ws) o l st dir (wsId ws) rit
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 (resolveExtra inp.now (wsId ws) ids)))
    | .conflicts _ => conflictsActs json st
    | .obligations _ => obligationsActs json st
    | .claim ob ws _ => claimActs inp json o l st ob (wsId ws)
    | .release ob ws _ => releaseActs inp json o l st ob (wsId ws)
    | .refresh ws _ => refreshActs inp json ws o l st
    | .status ws _ => statusActs json ws inp st

/-- An agent command on the store `o`/`l`. -/
def runA (cmd : ACmd) (inp : Input) (o l : Bytes) : List Action :=
  match FState.load o l with
  | .error e => failA cmd.json e
  | .ok st => runAOn cmd inp o l st

/-- `runAOn` with landings planned on the loaded state (`landCheckedOn`, C27):
no reload of the store. `runAOnF_eq`: the same, when `st` is the load of
`o`/`l`, which is how `runA` and the daemon call it. -/
def runAOnF (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  let json := cmd.json
    match cmd with
    | .land ws ag it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        match priorLanding st (ag.getD (wsId ws)) it b inp.files with
        | some c => retryActs inp json (wsId ws) dir o l b c fun _ _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 []
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOn inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
            b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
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
        match items st with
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
    | cmd => runAOn cmd inp o l st

theorem runAOnF_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (cmd : ACmd) (inp : Input) :
    runAOnF cmd inp o l st = runAOn cmd inp o l st := by
  cases cmd <;> simp only [runAOnF, runAOn, landCheckedOn_eq h]

/-- `runA` through `runAOnF` (`runA_eq_runAF`). -/
def runAF (cmd : ACmd) (inp : Input) (o l : Bytes) : List Action :=
  match FState.load o l with
  | .error e => failA cmd.json e
  | .ok st => runAOnF cmd inp o l st

@[csimp] theorem runA_eq_runAF : @runA = @runAF := by
  funext cmd inp o l
  unfold runA runAF
  cases h : FState.load o l with
  | error e => rfl
  | ok st => exact (runAOnF_eq h cmd inp).symm

end Mochi.Impl.Agent
