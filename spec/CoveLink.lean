import Mochi.Link.Adapter
import Lean.Data.Json
import Std.Time

/-!
# `cove-link`: the I/O shell (L2: the Claude Code adapter)

L2 ships the agent layer over today's carrier (ssh and `cove-remote`); the
link daemon, `hold` and `attach` come in L3. Subcommands:

* `cove-link hook <Event>`: a Claude Code hook. Reads the hook's JSON on
  stdin and appends a typed event `{session, seq, harness, kind, at, payload}`
  to `$COVE/link/events/<session>.jsonl`. For `UserPromptSubmit` it is the
  commit point of the typed send (`Adapter.hook`): it may answer
  `{"decision":"block",...}`.
* `cove-link send <session> <text> [--id N]`: record a typed send as
  `injected` (`Adapter.deliver`) and print `<id> new` or `<id> known`. The
  caller then types the text into the pty.
* `cove-link status <session> <id>`: print the message's status.
* `cove-link expire <session> <seconds>`: mark `injected` messages older than
  that `failed` (`Adapter.expire`) and print the ids that changed.

`$COVE` is `$KITTY_COVE_DIR`, else `/tmp/cove`. The session is the argument,
else `$COVE_SESSION`, else the hook's `session_id`.

Every change to a table happens under the table's `flock`, and the table is
written durably (temporary file, `fsync`, `rename`, `fsync` of the
directory) before anything is answered: a hook's `allow` is only printed once
`submitted` is on disk. The pure functions are in `Mochi.Link.Adapter`, with
lemmas that each is the corresponding step of the model in `Spec` §3.
-/

open Lean Mochi.Link Mochi.Link.Adapter

namespace CoveLink

@[extern "mochi_lock_path"] opaque lockPath (p : @& String) (block : UInt8) : IO UInt32
@[extern "mochi_unlock_fd"] opaque unlockFd (fd : UInt32) : IO Unit
@[extern "mochi_write_path"] opaque writePath (p : @& String) (b : @& ByteArray) (how : UInt8) : IO UInt32
@[extern "mochi_fsync_path"] opaque fsyncPath (p : @& String) : IO Bool

def coveDir : IO System.FilePath := do
  match ← IO.getEnv "KITTY_COVE_DIR" with
  | some d => if d.isEmpty then return "/tmp/cove" else return d
  | none => return "/tmp/cove"

def nowSec : IO Nat := return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat / 1000

/-- A session name becomes a file name: only `[A-Za-z0-9._-]`, never `..`. -/
def safeName (s : String) : Option String :=
  if s.isEmpty || s == "." || s == ".." || s.length > 128 then none
  else if s.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') then some s else none

/-- Run `act` holding the lock on `p`. -/
def withLock {β} (p : System.FilePath) (act : IO β) : IO β := do
  if let some dir := p.parent then IO.FS.createDirAll dir
  let fd ← lockPath p.toString 1
  if fd == 0xFFFFFFFF || fd == 0xFFFFFFFE then throw (IO.userError s!"cannot lock {p}")
  try act finally unlockFd fd

/-- Replace `p` durably: write a temporary file, fsync it, rename, fsync the directory. -/
def writeDurable (p : System.FilePath) (b : ByteArray) : IO Unit := do
  let tmp := p.toString ++ ".tmp"
  let e ← writePath tmp b 2
  if e != 0 then throw (IO.userError s!"cannot write {tmp} (errno {e})")
  unless ← fsyncPath tmp do throw (IO.userError s!"cannot fsync {tmp}")
  IO.FS.rename tmp p
  let dir := (p.parent.getD ".").toString
  unless ← fsyncPath dir do throw (IO.userError s!"cannot fsync {dir}")

/-- Append one line (the lock is held by the caller). -/
def appendLine (p : System.FilePath) (line : String) : IO Unit := do
  let e ← writePath p.toString (line ++ "\n").toUTF8 3
  if e != 0 then throw (IO.userError s!"cannot append to {p} (errno {e})")

/-! ## The table on disk -/

def stName : St → String
  | .queued => "queued" | .injected => "injected" | .submitted => "submitted" | .failed => "failed"

def stOf : String → Option St
  | "queued" => some .queued | "injected" => some .injected
  | "submitted" => some .submitted | "failed" => some .failed | _ => none

def msgJson (m : Msg) : Json :=
  Json.mkObj [("id", toJson m.id), ("st", toJson (stName m.st)), ("text", toJson m.text),
    ("since", toJson m.since), ("inBox", toJson m.inBox)]

def msgOf (j : Json) : Except String Msg := do
  let st ← (stOf (← j.getObjValAs? String "st")).elim (.error "bad status") .ok
  return { id := ← j.getObjValAs? Nat "id", st, text := ← j.getObjValAs? String "text",
           since := ← j.getObjValAs? Nat "since", inBox := ← j.getObjValAs? Bool "inBox" }

structure Paths where
  table : System.FilePath
  lock : System.FilePath
  events : System.FilePath

def paths (sess : String) : IO Paths := do
  let d ← coveDir
  return { table := d / "link" / "msgs" / (sess ++ ".json"), lock := d / "link" / "msgs" / (sess ++ ".lock"),
           events := d / "link" / "events" / (sess ++ ".jsonl") }

/-- Read the table. A missing file is empty; a corrupt one is an error (never silently reset). -/
def readTable (p : System.FilePath) : IO Table := do
  unless ← p.pathExists do return []
  let s ← IO.FS.readFile p
  match Json.parse s >>= fun j => j.getArr? >>= fun a => a.toList.mapM msgOf with
  | .ok t => return t
  | .error e => throw (IO.userError s!"corrupt message table {p}: {e}")

def writeTable (p : System.FilePath) (t : Table) : IO Unit :=
  writeDurable p (Json.compress (Json.arr (t.map msgJson).toArray) ++ "\n").toUTF8

/-- Prompts are compared without surrounding whitespace (the pty may add a newline). -/
def norm (s : String) : String := s.trimAscii.toString

/-! ## Subcommands -/

def die {β} (msg : String) : IO β := do
  IO.eprintln s!"cove-link: {msg}"; IO.Process.exit 2

def needSess (s : Option String) : IO String := do
  match s.bind safeName with
  | some s => return s
  | none => die "no valid session (argument, $COVE_SESSION or the hook's session_id)"

def cmdSend (sess text : String) (id? : Option Nat) : IO Unit := do
  let ps ← paths sess
  let now ← nowSec
  let (id, fresh) ← withLock ps.lock do
    let t ← readTable ps.table
    let id := id?.getD (nextId t)
    let (t', fresh) := deliver t id (norm text) now
    if fresh then writeTable ps.table t'
    return (id, fresh)
  IO.println s!"{id} {if fresh then "new" else "known"}"

def cmdStatus (sess : String) (id : Nat) : IO Unit := do
  let ps ← paths sess
  let t ← withLock ps.lock (readTable ps.table)
  IO.println ((status t id).elim "unknown" stName)

def cmdExpire (sess : String) (limit : Nat) : IO Unit := do
  let ps ← paths sess
  let now ← nowSec
  let changed ← withLock ps.lock do
    let t ← readTable ps.table
    let t' := expire t now limit
    let changed := (t.zip t').filterMap fun (a, b) => if a.st != b.st then some a.id else none
    unless changed.isEmpty do writeTable ps.table t'
    return changed
  for id in changed do IO.println id

/-- The hook's `kind` for the typed event stream (`docs/link-protocol.md` §4). -/
def kindOf : String → String
  | "UserPromptSubmit" => "turn/started"
  | "Stop" => "turn/completed"
  | "StopFailure" => "turn/failed"
  | "Notification" => "waiting"
  | "PermissionRequest" => "permission/asked"
  | "PreCompact" => "compaction/started"
  | "PostCompact" => "compaction/completed"
  | "PreToolUse" => "tool/started"
  | "PostToolUse" => "tool/completed"
  | e => "hook/" ++ e

def countLines (p : System.FilePath) : IO Nat := do
  unless ← p.pathExists do return 0
  return ((← IO.FS.readFile p).splitOn "\n").filter (· ≠ "") |>.length

def cmdHook (event : String) : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let j := (Json.parse input).toOption.getD (Json.mkObj [])
  let envSess ← IO.getEnv "COVE_SESSION"
  let sess := (envSess.filter (· ≠ "")).orElse fun _ => (j.getObjValAs? String "session_id").toOption
  -- A hook must never break the harness: with no usable session, record nothing and allow.
  let some sess := sess.bind safeName | return
  let ps ← paths sess
  let now ← nowSec
  let verdict ← withLock ps.lock do
    let verdict ← if event == "UserPromptSubmit" then do
        let prompt := norm ((j.getObjValAs? String "prompt").toOption.getD "")
        let t ← readTable ps.table
        let (t', v) := hook t prompt
        if t' != t then writeTable ps.table t'
        pure v
      else pure (.allow none)
    if let some dir := ps.events.parent then IO.FS.createDirAll dir
    let seq ← countLines ps.events
    let extra : List (String × Json) := match verdict with
      | .allow (some id) => [("msg_id", toJson id), ("send", toJson "submitted")]
      | .block id => [("msg_id", toJson id), ("send", toJson "blocked")]
      | .allow none => []
    let base : List (String × Json) := [("session", toJson sess), ("seq", toJson seq), ("harness", toJson "claude"),
      ("kind", toJson (kindOf event)), ("at", toJson now), ("payload", j)]
    appendLine ps.events (Json.compress (Json.mkObj (base ++ extra)))
    return verdict
  match verdict with
  | .block id =>
    IO.println (Json.compress (Json.mkObj [("decision", "block"),
      ("reason", s!"cove: message {id} was already reported as not sent; it was not resubmitted")]))
  | .allow _ => pure ()

def usage : String :=
  "usage: cove-link hook <Event> | send <session> <text> [--id N] | status <session> <id> | expire <session> <seconds>"

end CoveLink

open CoveLink in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["hook", ev] => cmdHook ev
  | ["send", s, text] => cmdSend (← needSess s) text none
  | ["send", s, text, "--id", n] =>
    match n.toNat? with
    | some n => cmdSend (← needSess s) text (some n)
    | none => die usage
  | ["status", s, n] =>
    match n.toNat? with
    | some n => cmdStatus (← needSess s) n
    | none => die usage
  | ["expire", s, n] =>
    match n.toNat? with
    | some n => cmdExpire (← needSess s) n
    | none => die usage
  | _ => die usage
  return 0
