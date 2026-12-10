import Mochi.Link.Adapter
import CoveLink.Rpc
import CoveLink.Udp
import CoveLink.Hold
import CoveLink.TestRelay
import CoveLink.Link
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
  caller then types the text into the pty. If the session's probe says the
  typed path is off, it records nothing and prints `<id> pty <reason>`: the
  caller types the text and reports it `typed`, not `submitted`.
* `cove-link probe <session>`: `typed`, or `pty <reason>`.
* `cove-link status <session> <id>`: print the message's status.
* `cove-link fail <session> <id>`: give up on one message (`injected` becomes
  `failed`; `Adapter.fail`) and print its status, which is final.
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

/-! ## The JSON mapping: tolerant by design (`docs/link-protocol.md` §4)

Nothing a harness sends is fatal. An event this version doesn't know is kind
`unknown` with its raw name; the payload is always kept whole; input that
isn't JSON is kept as a string. Only the proved core blocks a prompt. -/

/-- The typed kind of a Claude Code hook event, or `none` if this version doesn't know it. -/
def kindOf : String → Option String
  | "SessionStart" => some "session/started"
  | "SessionEnd" => some "session/ended"
  | "UserPromptSubmit" => some "turn/started"
  | "Stop" => some "turn/completed"
  | "StopFailure" => some "turn/failed"
  | "SubagentStop" => some "subagent/completed"
  | "Notification" => some "waiting"
  | "PermissionRequest" => some "permission/asked"
  | "PreCompact" => some "compaction/started"
  | "PostCompact" => some "compaction/completed"
  | "PreToolUse" => some "tool/started"
  | "PostToolUse" => some "tool/completed"
  | _ => none

def countLines (p : System.FilePath) : IO Nat := do
  unless ← p.pathExists do return 0
  return ((← IO.FS.readFile p).splitOn "\n").filter (· ≠ "") |>.length

/-- Append a typed event (the caller holds the session's lock). -/
def emit (ps : Paths) (sess kind : String) (fields : List (String × Json)) (harness := "claude") : IO Unit := do
  if let some dir := ps.events.parent then IO.FS.createDirAll dir
  let seq ← countLines ps.events
  let base : List (String × Json) := [("session", toJson sess), ("seq", toJson seq),
    ("harness", toJson harness), ("kind", toJson kind), ("at", toJson (← nowSec))]
  appendLine ps.events (Json.compress (Json.mkObj (base ++ fields)))

/-! ## The probe: which path a session is on

`$COVE/link/probe/<session>.json` says whether the session's typed path works:
`{harness, version, typed, reason, at}`. The `SessionStart` hook writes it
(the hooks are installed and firing, so the typed path is on). A hook that
finds the shape it needs missing turns it off and says why
(`adapter/degraded`). `send` uses the typed path only when the probe says so;
otherwise the caller types into the pty and the send's status is `typed`,
not `submitted`. -/

def probePath (sess : String) : IO System.FilePath := return (← coveDir) / "link" / "probe" / (sess ++ ".json")

def harnessVersion (harness := "claude") : IO String := do
  try
    let o ← IO.Process.output { cmd := harness, args := #["--version"] }
    return if o.exitCode == 0 then o.stdout.trimAscii.toString else "unknown"
  catch _ => return "unknown"

def writeProbe (sess version : String) (typed : Bool) (reason : String) (harness := "claude") : IO Unit := do
  let p ← probePath sess
  if let some dir := p.parent then IO.FS.createDirAll dir
  writeDurable p (Json.compress (Json.mkObj [("harness", toJson harness), ("version", toJson version),
    ("typed", toJson typed), ("reason", toJson reason), ("at", toJson (← nowSec))]) ++ "\n").toUTF8

/-- `(typed, reason)`: the typed path is on only with a probe that says so. -/
def readProbe (sess : String) : IO (Bool × String) := do
  let p ← probePath sess
  unless ← p.pathExists do return (false, "no probe: the session's cove-link hooks have not fired")
  match Json.parse (← IO.FS.readFile p) with
  | .ok j =>
    let typed := (j.getObjValAs? Bool "typed").toOption.getD false
    return (typed, (j.getObjValAs? String "reason").toOption.getD "")
  | .error _ => return (false, "unreadable probe")

def degrade (ps : Paths) (sess version reason : String) (harness := "claude") : IO Unit := do
  writeProbe sess version false reason harness
  emit ps sess "adapter/degraded" [("version", toJson version), ("reason", toJson reason)] harness

/-! ## Subcommands -/

def die {β} (msg : String) : IO β := do
  IO.eprintln s!"cove-link: {msg}"; IO.Process.exit 2

def needSess (s : Option String) : IO String := do
  match s.bind safeName with
  | some s => return s
  | none => die "no valid session (argument, $COVE_SESSION or the hook's session_id)"

def cmdStatus (sess : String) (id : Nat) : IO Unit := do
  let ps ← paths sess
  let t ← withLock ps.lock (readTable ps.table)
  IO.println ((status t id).elim "unknown" stName)

def cmdFail (sess : String) (id : Nat) : IO Unit := do
  let ps ← paths sess
  let st ← withLock ps.lock do
    let t ← readTable ps.table
    let t' := fail t id
    if t' != t then writeTable ps.table t'
    return status t' id
  IO.println (st.elim "unknown" stName)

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

def hookBody (event input : String) (sess : String) (ps : Paths) (harness := "claude") : IO Verdict := withLock ps.lock do
  let (j, parsed) := match Json.parse input with
    | .ok j => (j, true)
    | .error _ => (Json.str input, false)
  let raw : List (String × Json) := [("event", toJson event), ("payload", j)] ++
    (if parsed then [] else [("parse", toJson "failed")])
  let kind := (kindOf event).getD "unknown"
  if event == "SessionStart" then
    writeProbe sess (← harnessVersion harness) true "" harness
  if event != "UserPromptSubmit" then
    emit ps sess kind raw harness
    return .allow none
  match j.getObjValAs? String "prompt" with
  | .error _ =>
    -- This version's hook doesn't carry the prompt: the typed path can't commit.
    -- Say so and let the prompt through; sends go by the pty from now on.
    degrade ps sess (← harnessVersion harness) "UserPromptSubmit payload has no string field prompt" harness
    emit ps sess kind raw harness
    return .allow none
  | .ok p =>
    let t ← readTable ps.table
    let (t', v) := hook t (norm p)
    if t' != t then writeTable ps.table t'
    let extra : List (String × Json) := match v with
      | .allow (some id) => [("msg_id", toJson id), ("send", toJson "submitted")]
      | .block id => [("msg_id", toJson id), ("send", toJson "blocked")]
      | .allow none => []
    emit ps sess kind (raw ++ extra) harness
    return v

def cmdHook (event : String) (harness := "claude") : IO Unit := do
  let input ← (try (← IO.getStdin).readToEnd catch _ => pure "")
  let envSess ← IO.getEnv "COVE_SESSION"
  let jsess := match Json.parse input with
    | .ok j => (j.getObjValAs? String "session_id").toOption
    | .error _ => none
  let sess := (envSess.filter (· ≠ "")).orElse fun _ => jsess
  -- A hook must never break the harness: with no usable session, record nothing and allow.
  let some sess := sess.bind safeName | return
  let ps ← paths sess
  let verdict ← try hookBody event input sess ps harness catch e => do
    -- Never fatal: record why (best effort, without the lock) and allow.
    try degrade ps sess "unknown" s!"hook {event} failed: {e}" harness catch _ => pure ()
    pure (.allow none)
  match verdict with
  | .block id =>
    IO.println (Json.compress (Json.mkObj [("decision", toJson "block"),
      ("reason", toJson s!"cove: message {id} was already reported as not sent; it was not resubmitted")]))
  | .allow _ => pure ()

def cmdProbe (sess : String) : IO Unit := do
  let (typed, reason) ← readProbe sess
  IO.println (if typed then "typed" else s!"pty {reason}")

/-! ## Codex (L6): the app-server path (`docs/link-protocol.md` §4)

The session's thread lives in the Codex daemon of its `CODEX_HOME`;
`cove-link codex start` creates it and records `{thread, home}` in
`$COVE/link/codex/<session>.json`, and the terminal runs `codex resume
<thread>`. A send records `injected` (`deliver`), then `turn/start` with
`clientUserMessageId = cove:<session>:<id>`; the reply commits it (`commit`).
A retry, or a call that broke, reads the thread's history for that id first,
so a message is never started twice, and is `failed` only once the history
says it never arrived. -/

structure CodexSess where
  thread : String
  home : Option String

def codexPath (sess : String) : IO System.FilePath := return (← coveDir) / "link" / "codex" / (sess ++ ".json")

def readCodex (sess : String) : IO (Option CodexSess) := do
  let p ← codexPath sess
  unless ← p.pathExists do return none
  match Json.parse (← IO.FS.readFile p) with
  | .ok j =>
    match j.getObjValAs? String "thread" with
    | .ok thread => return some { thread, home := (j.getObjValAs? String "home").toOption }
    | .error _ => return none
  | .error _ => return none

def writeCodex (sess : String) (c : CodexSess) : IO Unit := do
  let p ← codexPath sess
  if let some dir := p.parent then IO.FS.createDirAll dir
  writeDurable p (Json.compress (Json.mkObj ([("thread", toJson c.thread)] ++
    (match c.home with | some h => [("home", toJson h)] | none => []))) ++ "\n").toUTF8

def envCodexHome : IO (Option String) := return (← IO.getEnv "CODEX_HOME").filter (· ≠ "")

/-- Connect and initialize; the connection and the app-server's user agent. -/
def openCodex (home : Option String) : IO (Except String (Rpc.Conn × String)) := do
  try
    let c ← Rpc.connect home
    match ← Rpc.handshake c with
    | .ok v => return .ok (c, v)
    | .error e => Rpc.close c; return .error e
  catch e => return .error s!"{e}"

/-- How long after a `turn/start` the history is trusted to show it (seconds):
the one assumption of the Codex path without hooks (`docs/link-protocol.md` §4). -/
def settleSec : Nat := 5

def codexClientId (sess : String) (id : Nat) : String := s!"cove:{sess}:{id}"

/-- Is a user message with this `clientId` in the thread's recent history?
Tolerant of where the field sits: `.item.clientId` (0.174) or `.clientId`. -/
def historyHas (c : Rpc.Conn) (thread cid : String) : IO (Except String Bool) := do
  let r ← Rpc.call c "thread/items/list" (Json.mkObj [("threadId", toJson thread), ("limit", toJson 200),
    ("sortDirection", toJson "desc")])
  let r ← match r with
    | .ok r => pure (.ok r)
    | .error _ => Rpc.call c "thread/items/list" (Json.mkObj [("threadId", toJson thread)])
  match r with
  | .error e => return .error e
  | .ok j =>
    let items := (j.getObjValAs? (Array Json) "data").toOption.getD #[]
    return .ok (items.any fun it =>
      let inner := (it.getObjVal? "item").toOption.getD it
      (inner.getObjValAs? String "clientId").toOption == some cid ||
        (it.getObjValAs? String "clientId").toOption == some cid)

def commitMsg (ps : Paths) (id : Nat) : IO (Option St) := withLock ps.lock do
  let t ← readTable ps.table
  let t' := commit t id
  if t' != t then writeTable ps.table t'
  return status t' id

def failMsg (ps : Paths) (id : Nat) : IO (Option St) := withLock ps.lock do
  let t ← readTable ps.table
  let t' := fail t id
  if t' != t then writeTable ps.table t'
  return status t' id

def cmdCodexStart (sess cwd : String) : IO Unit := do
  let ps ← paths sess
  let home ← envCodexHome
  let pty := fun (why : String) => do
    try withLock ps.lock (degrade ps sess (← harnessVersion "codex") why "codex") catch _ => pure ()
    IO.println s!"pty {why}"
  match ← openCodex home with
  | .error e => pty s!"no Codex app-server: {e}"
  | .ok (c, v) =>
    let r ← Rpc.call c "thread/start" (Json.mkObj [("cwd", toJson cwd)])
    let tid := r.toOption.bind fun j => ((j.getObjVal? "thread").toOption.bind fun t => (t.getObjValAs? String "id").toOption)
    -- A thread has no rollout (so `codex resume` can't find it) until something
    -- is written to it: naming it writes one, and labels it in Codex's picker.
    let named ← match tid with
      | some t => Rpc.call c "thread/name/set" (Json.mkObj [("threadId", toJson t), ("name", toJson s!"cove {sess}")])
      | none => pure (.error "")
    Rpc.close c
    match tid, named with
    | none, _ => pty s!"thread/start: {match r with | .error e => e | .ok j => Json.compress j}"
    | some _, .error e => pty s!"thread/name/set (needed so the thread can be resumed): {e}"
    | some thread, .ok _ =>
      writeCodex sess { thread, home }
      writeProbe sess v true "" "codex"
      withLock ps.lock (emit ps sess "session/started" [("thread", toJson thread), ("version", toJson v)] "codex")
      IO.println s!"thread {thread}"

/-- Delete the thread `codex start` made for this session, and forget it (for
scratch sessions: the contract test). -/
def cmdCodexDelete (sess : String) : IO Unit := do
  let some cs ← readCodex sess | die s!"{sess} has no Codex thread"
  match ← openCodex cs.home with
  | .error e => die s!"no Codex app-server: {e}"
  | .ok (c, _) =>
    let r ← Rpc.call c "thread/delete" (Json.mkObj [("threadId", toJson cs.thread)])
    Rpc.close c
    match r with
    | .ok _ => IO.FS.removeFile (← codexPath sess); IO.println s!"deleted {cs.thread}"
    | .error e => die s!"thread/delete: {e}"

/-- The Codex typed send. Prints `<id> submitted`, `<id> failed`, `<id> unknown <why>`
(left `injected`: a later retry with the same id settles it), or `0 pty <why>`
when the app-server can't be reached (nothing recorded: type it instead). -/
def codexSend (sess text : String) (id? : Option Nat) (cs : CodexSess) : IO Unit := do
  let ps ← paths sess
  let now ← nowSec
  match ← openCodex cs.home with
  | .error e => IO.println s!"{id?.getD 0} pty no Codex app-server: {e}"
  | .ok (c, _) =>
    -- Rejoin the thread (loads it if the TUI isn't running), without its history.
    if let .error e ← Rpc.call c "thread/resume" (Json.mkObj [("threadId", toJson cs.thread), ("excludeTurns", toJson true)]) then
      Rpc.close c; IO.println s!"{id?.getD 0} pty thread/resume: {e}"; return
    let (id, fresh, st, since) ← withLock ps.lock do
      let t ← readTable ps.table
      let id := id?.getD (nextId t)
      let (t', fresh) := deliver t id (norm text) now
      if fresh then writeTable ps.table t'
      return (id, fresh, status t' id, ((t'.find? (·.id == id)).map (·.since)).getD now)
    if st != some .injected then
      Rpc.close c; IO.println s!"{id} {(st.elim "unknown" stName)}"; return
    let cid := codexClientId sess id
    let done := fun (st : Option St) => IO.println s!"{id} {st.elim "unknown" stName}"
    -- A retry of one that may already have arrived: the history decides, once
    -- the settle window has passed since it was recorded (a started message
    -- reaches the history in about 0.3 s, measured on 0.174, idle or mid-tool).
    if !fresh then
      let age := (← nowSec) - since
      if age < settleSec then IO.sleep ((settleSec - age) * 1000).toUInt32
      if let .ok true ← historyHas c cs.thread cid then
        Rpc.close c; done (← commitMsg ps id); return
    let r ← Rpc.call c "turn/start" (Json.mkObj [("threadId", toJson cs.thread),
      ("input", Json.arr #[Json.mkObj [("type", toJson "text"), ("text", toJson text)]]),
      ("clientUserMessageId", toJson cid)])
    Rpc.close c
    match r with
    | .ok _ => done (← commitMsg ps id)
    | .error e =>
      -- Unknown whether it arrived: reconnect, wait, and let the history decide.
      IO.sleep (settleSec * 1000).toUInt32
      match ← openCodex cs.home with
      | .error e2 => IO.println s!"{id} unknown turn/start: {e}; reconnect: {e2}"
      | .ok (c2, _) =>
        let h ← historyHas c2 cs.thread cid
        Rpc.close c2
        match h with
        | .ok true => done (← commitMsg ps id)
        | .ok false => done (← failMsg ps id)
        | .error e2 => IO.println s!"{id} unknown turn/start: {e}; history: {e2}"

/-- The typed kind of an app-server notification or server request, or `none`
to skip it (streaming deltas: one per token). Anything else is `unknown`. -/
def codexKind (method : String) : Option String :=
  if method.endsWith "Delta" || method.endsWith "/delta" || method.endsWith "delta" then none else
  some <| match method with
  | "turn/started" => "turn/started"
  | "turn/completed" => "turn/completed"
  | "thread/status/changed" => "thread/status"
  | "account/rateLimits/updated" => "usage/limits"
  | "thread/tokenUsage/updated" => "usage/tokens"
  | "thread/compacted" => "compaction/completed"
  | "item/started" => "item/started"
  | "item/completed" => "item/completed"
  | "item/commandExecution/requestApproval" | "item/fileChange/requestApproval"
  | "item/permissions/requestApproval" | "applyPatchApproval" | "execCommandApproval" => "permission/asked"
  | "item/tool/requestUserInput" => "waiting"
  | "error" => "turn/failed"
  | "hook/started" => "hook/started"
  | "hook/completed" => "hook/completed"
  | "account/updated" => "account/updated"
  | _ => "unknown"

/-- Follow the session's thread and append its notifications as typed events,
until the daemon goes away. Never answers a server request (the TUI does). -/
def cmdWatch (sess : String) : IO Unit := do
  let ps ← paths sess
  let some cs ← readCodex sess | die s!"{sess} has no Codex thread (cove-link codex start)"
  match ← openCodex cs.home with
  | .error e => die s!"no Codex app-server: {e}"
  | .ok (c, _) =>
    if let .error e ← Rpc.call c "thread/resume" (Json.mkObj [("threadId", toJson cs.thread), ("excludeTurns", toJson true)]) then
      Rpc.close c; die s!"thread/resume: {e}"
    let mine := fun (j : Json) =>
      match (j.getObjVal? "params").toOption.bind fun p => (p.getObjValAs? String "threadId").toOption with
      | some t => t == cs.thread
      | none => true   -- account-level (rate limits): every session on the account
    repeat
      let got ← Rpc.take c fun j => (j.getObjValAs? String "method").isOk
      let evs := got.filter mine |>.filterMap fun j =>
        let m := (j.getObjValAs? String "method").toOption.getD ""
        (codexKind m).map fun k => (k, m, (j.getObjVal? "params").toOption.getD Json.null)
      unless evs.isEmpty do
        withLock ps.lock do
          for (k, m, p) in evs do
            emit ps sess k [("event", toJson m), ("payload", p)] "codex"
      if (← c.closed.get).isSome then break
      IO.sleep 50
    Rpc.close c

def cmdSend (sess text : String) (id? : Option Nat) : IO Unit := do
  let ps ← paths sess
  if let some cs ← readCodex sess then return ← codexSend sess text id? cs
  let (typed, reason) ← readProbe sess
  unless typed do
    -- The typed path is off: the caller types into the pty, and the status is `typed`.
    IO.println s!"{id?.getD 0} pty {reason}"; return
  let now ← nowSec
  let (id, fresh) ← withLock ps.lock do
    let t ← readTable ps.table
    let id := id?.getD (nextId t)
    let (t', fresh) := deliver t id (norm text) now
    if fresh then writeTable ps.table t'
    return (id, fresh)
  IO.println s!"{id} {if fresh then "new" else "known"}"


def usage : String :=
  "usage: cove-link hook <Event> [--harness codex] | codex start|delete <session> [<cwd>] | watch <session> | probe <session> | send <session> <text> [--id N] | status <session> <id> | fail <session> <id> | expire <session> <seconds> | hold <session> [--cwd D] [--size RxC] -- <cmd...> | attach <session> | attach --host H [--addr IP] [--port N] [--cwd D] [--create] <session> [-- cmd...] | daemon [--bind IP] [--port N] | linkd H [--addr IP] [--port N] | reach --host H [--addr IP] [--port N] [--ms N] | ls"

end CoveLink

open CoveLink in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["hook", ev] => cmdHook ev
  | ["hook", ev, "--harness", h] => cmdHook ev h
  | ["codex", "start", s, cwd] => cmdCodexStart (← needSess s) cwd
  | ["codex", "delete", s] => cmdCodexDelete (← needSess s)
  | ["watch", s] => cmdWatch (← needSess s)
  | ["probe", s] => cmdProbe (← needSess s)
  | "hold" :: s :: rest =>
    let s ← needSess s
    let rec opts (cwd : String) (r c : UInt16) (env : List (String × String)) :
        List String → Option (String × UInt16 × UInt16 × List (String × String) × List String)
      | "--cwd" :: d :: t => opts d r c env t
      | "--env" :: kv :: t =>
        match kv.splitOn "=" with
        | k :: v => opts cwd r c (env ++ [(k, "=".intercalate v)]) t
        | _ => none
      | "--size" :: z :: t =>
        match z.splitOn "x" with
        | [a, b] => match a.toNat?, b.toNat? with
          | some a, some b => opts cwd a.toUInt16 b.toUInt16 env t
          | _, _ => none
        | _ => none
      | "--" :: cmd => if cmd.isEmpty then none else some (cwd, r, c, env, cmd)
      | _ => none
    match opts "" 24 80 [] rest with
    | some (cwd, r, c, env, cmd) => return (← Hold.hold s cwd r c cmd.toArray env)
    | none => die usage
  | ["attach", s] => return (← Hold.attach (← needSess s))
  | "attach" :: "--host" :: host :: rest =>
    let rec aopts (addr : Option String) (port : Nat) (cwd : String) (create : Bool) :
        List String → Option (Option String × Nat × String × Bool × String × List String)
      | "--addr" :: a :: t => aopts (some a) port cwd create t
      | "--port" :: p :: t => p.toNat?.bind fun p => aopts addr p cwd create t
      | "--cwd" :: d :: t => aopts addr port d create t
      | "--create" :: t => aopts addr port cwd true t
      | [s] => some (addr, port, cwd, create, s, [])
      | s :: "--" :: cmd => some (addr, port, cwd, create, s, cmd)
      | _ => none
    match aopts none Link.defaultPort "" false rest with
    | some (addr, port, cwd, create, s, cmd) =>
      let s ← needSess s
      let here ← IO.currentDir
      let cwd := if cwd == "" then here.toString else cwd
      return (← Link.attachRemote host addr port s cwd create cmd.toArray)
    | none => die usage
  | "daemon" :: rest =>
    let rec dopts (bind : Option String) (port : Nat) (any : Bool) : List String → Option (Option String × Nat × Bool)
      | "--bind" :: b :: t => dopts (some b) port any t
      | "--port" :: p :: t => p.toNat?.bind fun p => dopts bind p any t
      | "--allow-any" :: t => dopts bind port true t
      | [] => some (bind, port, any)
      | _ => none
    match dopts none Link.defaultPort false rest with
    | some (bind, port, any) =>
      if any && (← IO.getEnv "COVE_LINK_TEST") != some "1" then
        die "cove-link daemon: --allow-any is for tests only (COVE_LINK_TEST=1)"
      let bind ← match bind with
        | some b => pure b
        | none => do pure (← Link.tailscale #["ip", "-4"]).trimAscii.toString
      return (← Link.daemon bind port any)
    | none => die usage
  | "linkd" :: host :: rest =>
    let rec lopts (addr : Option String) (port : Nat) : List String → Option (Option String × Nat)
      | "--addr" :: a :: t => lopts (some a) port t
      | "--port" :: p :: t => p.toNat?.bind fun p => lopts addr p t
      | [] => some (addr, port)
      | _ => none
    match lopts none Link.defaultPort rest with
    | some (addr, port) => return (← Link.linkd host addr port)
    | none => die usage
  | "reach" :: "--host" :: host :: rest =>
    let rec ropts (addr : Option String) (port ms : Nat) : List String → Option (Option String × Nat × Nat)
      | "--addr" :: a :: t => ropts (some a) port ms t
      | "--port" :: p :: t => p.toNat?.bind fun p => ropts addr p ms t
      | "--ms" :: m :: t => m.toNat?.bind fun m => ropts addr port m t
      | [] => some (addr, port, ms)
      | _ => none
    match ropts none Link.defaultPort 3000 rest with
    | some (addr, port, ms) => return (← try Link.reach host addr port ms catch _ => pure 1)
    | none => die usage
  | ["ls"] => Hold.ls; return 0
  | ["selftest", "relay", sock, listen, loss] => return (← TestRelay.run sock listen (loss.toNat?.getD 0))
  | ["attach-sock", s, sock] =>
    return (← Hold.attachWith (← needSess s) (Sys.unixConnect sock))
  | "selftest" :: "udp" :: rest =>
    let size := (rest[0]?.bind String.toNat?).getD 200000
    let loss := (rest[1]?.bind String.toNat?).getD 20
    let r ← Udp.run size loss
    IO.println s!"udp selftest: {size} bytes, {loss}% loss (+{loss / 2}% duplicated): {r.detail}; {r.datagrams} datagrams, {r.ms} ms"
    return (if r.ok then 0 else 1)
  | ["send", s, text] => cmdSend (← needSess s) text none
  | ["send", s, text, "--id", n] =>
    match n.toNat? with
    | some n => cmdSend (← needSess s) text (some n)
    | none => die usage
  | ["status", s, n] =>
    match n.toNat? with
    | some n => cmdStatus (← needSess s) n
    | none => die usage
  | ["fail", s, n] =>
    match n.toNat? with
    | some n => cmdFail (← needSess s) n
    | none => die usage
  | ["expire", s, n] =>
    match n.toNat? with
    | some n => cmdExpire (← needSess s) n
    | none => die usage
  | _ => die usage
  return 0
