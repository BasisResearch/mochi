import Mochi.Impl.Agent.Engine
import Mochi.Impl.Agent.Expand
import Mochi.Impl.Agent.Queue
import Mochi.Impl.Agent.Decls
import Mochi.Impl.Agent.P4
import Mochi.Impl.Fast.LoadAppend
import Mochi.Facts.Land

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
  | wsRm (name : String) (json : Bool)
  | land (ws : String) (agent : Option String) (intent : String) (rd : List (List String)) (json : Bool)
  | resolve (ids : List String) (ws : String) (intent : String) (rd : List (List String)) (json : Bool)
  | conflicts (json : Bool)
  /-- C14 P6: the open `sorry` obligations and their holders. -/
  | obligations (json : Bool)
  | claim (o : String) (ws : String) (json : Bool)
  | release (o : String) (ws : String) (json : Bool)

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
  | .wsRm n _ => some (wsDir n)
  | .land ws .. => some (wsDir ws)
  | .resolve _ ws .. => some (wsDir ws)
  | .conflicts _ | .obligations _ | .claim .. | .release .. => none

def ACmd.json : ACmd → Bool
  | .wsNew _ _ j | .wsRm _ j | .land _ _ _ _ j | .resolve _ _ _ _ j | .conflicts j | .obligations j
  | .claim _ _ j | .release _ _ j => j

/-- `mochi workspace new NAME --base N|head | workspace rm NAME |
land [--agent A] [--intent I] [--read PATH]... WS | conflicts |
resolve ID... --workspace WS [--intent I] [--read PATH]...`, each with `--json`. -/
def parseA (args : List String) : Option ACmd :=
  let json := args.contains "--json"
  let args := args.filter (· != "--json")
  match args with
  | ["workspace", "new", n, "--base", "head"] => some (.wsNew n none json)
  | ["workspace", "new", n, "--base", b] => b.toNat?.map fun k => .wsNew n (some k) json
  | ["workspace", "rm", n] => some (.wsRm n json)
  | ["conflicts"] => some (.conflicts json)
  | ["obligations"] => some (.obligations json)
  | ["claim", o, "--workspace", w] => some (.claim o w json)
  | ["release", o, "--workspace", w] => some (.release o w json)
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
  "usage: mochi workspace new NAME --base N|head | workspace rm NAME | " ++
  "land [--agent A] [--intent I] [--read PATH]... WS | conflicts | " ++
  "resolve ID... --workspace WS [--intent I] [--read PATH]... | obligations | " ++
  "claim O --workspace WS | release O --workspace WS   (each with --json)\n"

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
def eventsFile : String := ".mochi/events.jsonl"

def Base.render : Base → String
  | .change n => s!"{n}\n"
  | .head fr => "head" ++ String.join (fr.map fun i => s!" {i}") ++ "\n"

def Base.parse (b : Bytes) : Option Base :=
  match String.fromUTF8? b.toByteArray with
  | none => none
  | some s =>
    match (s.splitOn " ").map String.trim |>.filter (· != "") with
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

/-- The last location the tree ops give inode `f` (its `mk`, or its last `mv`). -/
def lastLoc (ops : List Tree.Op) (f : Tree.Inode) : Option Tree.Loc :=
  ops.foldl (fun acc o => match o.raw with
    | .mk p n _ => if o.id == f then some (p, n) else acc
    | .mv g p n => if g == f then some (p, n) else acc
    | .rm _ => acc) none

/-- The last known path of inode `f`, even if it is removed, conflicted or the
tree is not clean (display only). -/
def lastPath (ops : List Tree.Op) : Nat → Tree.Inode → Option (List String)
  | 0, _ => none
  | k + 1, f => do
    let (p, n) ← lastLoc ops f
    match p with
    | .root => pure [n]
    | .inode d => (lastPath ops k d).map (· ++ [n])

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

/-- The engine's report on the landing of `cid`, the last change on `main` of
the store `o`/`l`: replay the store with `main` as it was before, and land
`cid` through the engine. -/
def reportData (o l : Bytes) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  match FState.load o l with
  | .error e => .error e
  | .ok st =>
    let S := storeOf st
    let M := mainOf st
    if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
    match S.find? (·.id == cid) with
    | none => .error s!"change {cid} is missing"
    | some c =>
      match landReport S M.dropLast c with
      | .error _ => .error "internal error: the landing engine refused the store"
      | .ok (_, r) => .ok (st, c, r)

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

def landExit (r : Report) : Nat := if r.flags == [.clean] then exitOk else exitFlagged

/-- The three actions of a successful snapshot (both appends, then the message). -/
def snapAppends : List Action → Bool
  | [.append f _, .append g _, .out _] => f == objFile && g == logFile
  | _ => false

/-- Drop stdout messages (with `--json`, stdout carries only the JSON object). -/
def noOut (json : Bool) (acts : List Action) : List Action :=
  if json then acts.filter fun a => match a with | .out _ => false | _ => true else acts

/-- The error messages of actions, joined. -/
def errText (acts : List Action) : String :=
  String.join (acts.filterMap fun a => match a with | .err m => some m.trim | _ => none)

/-! ## Workspaces -/

/-- The sides of a conflicted file: each landed change writing it that no
other such change has in its past, with the file's text in its snapshot. -/
def sides (st : FState) (f : Tree.Inode) : List (ChangeId × Bytes) :=
  let S := storeOf st
  let ws := (S.filter fun c => decide (c.id ∈ mainOf st) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB (depPairs S) j i
  top.filterMap fun i => ((st.changeView i).fileLines f).map fun ls => (i, joinLines (ls.map (·.2)))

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
  else [say s!"workspace {ws} at {dir} with {n} files (base: {marker.render.trim})\n"] ++
    conflicted.map fun p => say s!"conflicted: {pathStr p} (sides in {dir}/.mochi/conflicts/)\n"

/-- Write view `v` into `dir` as a workspace on base `marker`. -/
def checkoutActs (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (marker : Base) : List Action :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => failA json "the tree is conflicted; nothing checked out"
  | some t =>
    let files := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    let conflicted := (files.filter fun (f, _) => (v.fileLines f).isNone).map (·.2)
    [.mkdir (dir ++ "/.mochi"), safeWrite (dir ++ "/" ++ createdMark) [],
     safeWrite (startFile dir) (createdMark ++ "\n").toUTF8.toList] ++ files.flatMap (fileActs st v dir) ++
      [safeWrite (baseFile dir) marker.render.toUTF8.toList, safeWrite (readsFile dir) []] ++
      checkoutOut json ws dir marker files.length conflicted ++
      [event now "workspace_new" [("workspace", .str ws), ("base", marker.toJ)], .exit exitOk]

/-! ## Conflicts and resolution -/

/-- A stale landing is resolved by a landed change that saw it and every
change it had not seen, and read again each path it was flagged on. -/
def resolvedBy (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) : Option ChangeId :=
  ((S.filter fun r => decide (r.id ∈ M) && reachB (depPairs S) r.id c.id &&
    wit.all fun (j, ps) => reachB (depPairs S) r.id j && ps.all (· ∈ r.reads)).map (·.id)).head?

/-- The conflicted files on `main` that are live, with their paths (the forge's
`conflicts` query). -/
def conflictFiles (st : FState) : List (Nat × List String) :=
  (Repo.conflicts (srcOfF st)).filterMap fun f => (Api.pathOf (srcOfF st) f).map (f, ·)

/-- One item `mochi conflicts` lists. -/
structure Item where
  id : String
  isOpen : Bool
  json : J
  text : List String

def fileItem (f : Nat) (p : List String) : Item :=
  ⟨s!"F{f}", true, .obj [("id", .str s!"F{f}"), ("kind", .str "file"), ("path", .str (pathStr p)),
    ("open", .bool true)], [s!"F{f} conflicted file: {pathStr p}"]⟩

/-- A flagged landing: open while its stale flag is unresolved or a file it
wrote is still conflicted on `main`. -/
def landingItem (st : FState) (S : List (Change R)) (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleBy S (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolvedBy S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (conflictFiles st).any fun (f, _) => fileKey f ∈ c.writes
  let isOpen := staleOpen || confOpen
  let src := srcOfF st
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJ src S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null)],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKey src))} unseen"⟩

/-- Every item, or an error if the engine refuses the store. -/
def items (st : FState) : Except String (List Item) :=
  let S := storeOf st
  let M := mainOf st
  match replay S M with
  | .error _ => .error "internal error: the landing engine refused the store"
  | .ok is =>
    .ok ((conflictFiles st).map (fun (f, p) => fileItem f p) ++
      (flagged is).filterMap fun (i, fs) => landingItem st S M i fs)

def conflictsActs (json : Bool) (st : FState) : List Action :=
  match items st with
  | .error e => failA json e
  | .ok its =>
    let code := if its.any (·.isOpen) then exitOpen else exitOk
    (if json then
      [outJ (.obj [("ok", .bool true), ("items", .arr (its.map (·.json))),
        ("open", .arr ((its.filter (·.isOpen)).map fun it => .str it.id)), ("exit", .num code)])]
    else if its.isEmpty then [say "nothing to resolve\n"]
    else its.flatMap fun it => it.text.map fun t => say (t ++ "\n")) ++ [.exit code]

/-! ## Landing -/

/-- Where a workspace lands: on change `N` (snapshot on it, then merge), or on
the head if the head is still the one it was checked out from. -/
def baseOn (st : FState) : Base → Option ChangeId × Bool
  | .change n => (some n, true)
  | .head fr => (none, decide (fr = st.frontier))

/-- The store part of a landing: `snapshot` the workspace (on `on`), and
`merge` the new change `cid` if it was only submitted. -/
def landStore (o l : Bytes) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := Fast.run (.snapshot dir on ag it rd) o l files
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
def landReply (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool) (o2 l2 : Bytes) : List Action :=
  match reportData o2 l2 cid with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let S := storeOf st
    let src := srcWith st S
    let (xev, xj, xcode) := extra st c r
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
    let gv := Facts.gateVerdict (Facts.parsePolicy inp.pinned) (Facts.parseFactsFile inp.facts)
      (Facts.parseFactsFile inp.wsFacts) (M'.getLast?) wsBase r.flags
    let code := max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (agentOf S j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
      ("dropped", p4J)]]) ++
    (if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ reportJ src S c r ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gv.fields)] ++ xj ++
      [("exit", .num code)]))]
     else reportLines src S r ++ gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {changeLabel S j} changed {", ".intercalate ds}, which this change uses\n") ++
      dropped.map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !retry then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event inp.now "gate" ([("workspace", .str ws),
      ("change", .num c.id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id),
      ("flag", .str "gate"), ("gate", .obj gv.fields)]] else []) ++
    [safeWrite (baseFile dir) (Base.change cid).render.toUTF8.toList, safeWrite (readsFile dir) []] ++
    -- the next landing's captured reads start at this one's barrier
    (if inp.mark.isEmpty then [] else [safeWrite (startFile dir) (inp.mark ++ "\n").toUTF8.toList]) ++
    (if retry then [event inp.now "land_retry" [("workspace", .str ws), ("change", .num c.id)]]
     else landEvents inp.now ws src S c r ++ xev) ++ [.exit code]

/-- Land a workspace: the store part, then (if it landed) the reply. -/
def landWith (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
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

/-- The landed change a landing by `ag` with intent `it` on base `b` of the
workspace `files` would repeat, if any: the first on `main`. -/
def priorLanding (st : FState) (ag it : String) (b : Base) (files : List (List String × Bytes)) :
    Option ChangeId :=
  let W := mkWorkspace files
  st.main.toList.find? fun i => match st.changes[i]? with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        viewFiles (st.changeView i) == some W
    | none => false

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

/-- `landWith`, made only if a retry of it would find it: otherwise refused
(no batch). Not checked when P4 changed the workspace (its snapshot is then
not the workspace). -/
def landChecked (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let acts := landWith inp json ws o l dir ag it rd on cid extra
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if (x.isEmpty && y.isEmpty) || !(p4Files o l inp.files on).2.isEmpty then acts else
  -- the store after the landing, without replaying the store before it (`load_append`)
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    if priorLanding st2 ag it b inp.files = some cid then acts
    else failA json "internal error: a retry would not recognise this landing; nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

/-- `landWith` with P4's result `pr` (`p4Files`) given. -/
def landWithP (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → Change R → Report → List Action × List (String × J) × Nat)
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
    (extra : FState → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4Files o l inp.files on
  let acts := landWithP inp json ws o l dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if (x.isEmpty && y.isEmpty) || !pr.2.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    if priorLanding st2 ag it b inp.files = some cid then acts
    else failA json "internal error: a retry would not recognise this landing; nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

@[csimp] theorem landChecked_eq_landCheckedF : @landChecked = @landCheckedF := rfl

/-- A retry: the reply of the landing of `c` on base `b`, from the store as it
was just after it (with the snapshot's and merge's messages, as `landWith`
prints them). -/
def retryActs (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base) (c : ChangeId)
    (extra : FState → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let p := storePrefix o l c
  (if json then [] else match b with
    | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
    | .head _ => [say s!"change {c} landed\n"]) ++
  landReply inp json ws dir c extra [] true p.1 p.2

/-- `resolve`'s extra: each named item's status after the landing, and its event. -/
def resolveExtra (now : Nat) (ws : String) (ids : List String) (st : FState) (c : Change R) (_ : Report) :
    List Action × List (String × J) × Nat :=
  let its := match items st with | .ok its => its | .error _ => []
  let still := ids.filter fun id => its.any fun it => it.id == id && it.isOpen
  let done := ids.filter (· ∉ still)
  ([event now "resolve" [("workspace", .str ws), ("change", .num c.id), ("ids", .arr (ids.map .str)),
      ("resolved", .arr (done.map .str)), ("open", .arr (still.map .str))]],
   [("resolved", .arr (done.map .str)), ("open", .arr (still.map .str))],
   if still.isEmpty then exitOk else exitUnresolved)

/-! ## Running a command -/

/-- A workspace on the head. With one head change `f`, it is based on `f`.
With several, `merge-heads` first lands a change with no content of its own on
all of them (conflicted or not), and the workspace is based on it, so it lands
like any other: never refused, even if `main` moves. -/
def headWorkspace (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) : List Action :=
  match st.frontier with
  | [f] => checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f)
  | _ =>
    let cid := st.nextChange
    let a1 := Fast.run (.mergeHeads n "merge heads") o l []
    if !snapAppends a1 then noOut json a1 ++ failA json (errText a1) else
    let d1 := (⟨o, l⟩ : Disk).performAll a1
    match FState.load d1.objs d1.log with
    | .error e => noOut json a1 ++ failA json e
    | .ok st1 => noOut json a1 ++ checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid)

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
  if !snapAppends a1 then noOut json a1 ++ failA json (errText a1) else
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  match FState.load d1.objs d1.log with
  | .error e => noOut json a1 ++ failA json e
  | .ok st1 =>
    let h := holder (storeOf st1) (mainOf st1) ob
    if h ≠ want then noOut json a1 ++ failA json s!"internal error: {ob} is not {kind}ed after landing" else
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
        | some c => retryActs inp json (wsId ws) dir o l b c fun _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else landChecked inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ parseReads inp.reads)
          b (baseOn st b).1 st.nextChange fun _ _ _ => ([], [], exitOk)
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
        else landChecked inp json (wsId ws) o l st dir (wsId ws) rit
          (rd ++ parseReads inp.reads) b (baseOn st b).1 st.nextChange (resolveExtra inp.now (wsId ws) ids)
    | .conflicts _ => conflictsActs json st
    | .obligations _ => obligationsActs json st
    | .claim ob ws _ => claimActs inp json o l st ob (wsId ws)
    | .release ob ws _ => releaseActs inp json o l st ob (wsId ws)

/-- An agent command on the store `o`/`l`. -/
def runA (cmd : ACmd) (inp : Input) (o l : Bytes) : List Action :=
  match FState.load o l with
  | .error e => failA cmd.json e
  | .ok st => runAOn cmd inp o l st

end Mochi.Impl.Agent
