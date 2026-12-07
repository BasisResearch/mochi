import Mochi.Impl.Fast.CkptB
import Mochi.Crash.Cli
import Mochi.Crash.Ckpt
import Mochi.Search.Cli
import Mochi.Forge.Api
import Mochi.Shell.ReadHook
import Mochi.Impl.Agent.Cli
import Mochi.Forge.Fast
import Std.Time

/-!
# The `mochi` executable: the I/O shell

The only unverified code. These functions read and write bytes; the few
decisions they make (when to print, when to exit, refusing a missing store)
are listed in `docs/TCB.md`. Every command is one process of the proved store protocol
`Mochi.Crash.wal` (`runProc` follows `walNext`; `Mochi.Crash.cli_t10`), and
`Mochi.Impl.Fast.runCB` decides what the command does with the store it
loaded and the checkpoint `.mochi/head`: it is `runC` with the checkpoint as a
`ByteArray` (`runCB_eq`), `runC` emits exactly the actions of `Fast.run`
(`runC_refines`), and `Fast.run` prints exactly what the reference
`Mochi.Impl.Cli.run` prints (`Fast.twin_outputs`). A checkpoint is written
after the command's batch is acknowledged, by `Mochi.Crash.ckNext`
(`ckpt_atomic`). Each function is listed in `docs/TCB.md`.
-/

open Mochi.Impl Mochi.Impl.Cli

/-- Read a file as a `ByteArray`; an absent file reads as empty. -/
def readArr (p : System.FilePath) : IO ByteArray := do
  if ← p.pathExists then IO.FS.readBinFile p else return ByteArray.empty

/-- Every regular file under `root`, as (path components, bytes). Directories
for which `skipDir` holds are not entered. -/
partial def walk (root : System.FilePath) (rel : List String) : IO (List (List String × Bytes)) := do
  let dir := rel.foldl (· / ·) root
  let mut out := []
  for e in ← dir.readDir do
    match (← e.path.metadata).type with
    | .dir => if !skipDir e.fileName then out := out ++ (← walk root (rel ++ [e.fileName]))
    | .file => out := out ++ [(rel ++ [e.fileName], (← IO.FS.readBinFile e.path).toList)]
    | _ => pure ()
  return out

/-- Perform one action; `false` if it reports an error. -/
def perform : Action → IO Bool
  | .out b => do (← IO.getStdout).write b.toByteArray; return true
  | .err m => do (← IO.getStderr).putStr m; return false
  | .mkdir d => do IO.FS.createDirAll d; return true
  | .append f b => do
    let h ← IO.FS.Handle.mk f .append
    h.write b.toByteArray
    h.flush
    return true
  | .write f b => do IO.FS.writeBinFile f b.toByteArray; return true
  | .appendAfter f b => do
    let h ← IO.FS.Handle.mk f .append
    h.write b.toByteArray
    h.flush
    return true
  | .rmtree d => do
    if ← (d : System.FilePath).isDir then IO.FS.removeDirAll d
    return true
  | .exit _ => return true

/-! ## The store protocol

`runProc` follows `Mochi.Crash.walNext` from its boot state, performing each
system call it asks for with `sys`. `Mochi.Crash.Run`/`CliTrace` are this loop
as relations (`cli_exec`, `cli_t10`, `cli_recover_disk`); `sys` is trusted to
behave as the model's `Step`. -/

@[extern "mochi_fsync_path"] opaque fsyncPath (p : @& String) : IO Bool
@[extern "mochi_truncate_path"] opaque truncatePath (p : @& String) (n : UInt64) : IO Bool

/-- A name in the model's one directory is a file in `.mochi`. -/
def inStore (f : Mochi.Crash.Name) : System.FilePath := (mochiDir : System.FilePath) / f

/-- Perform one system call of the model. Any exception is `err`. -/
def sys (c : Mochi.Crash.Call) : IO Mochi.Crash.Ret := do
  let exists_ (f : Mochi.Crash.Name) : IO Bool := (inStore f).pathExists
  try
    match c with
    | .read f =>
      if ← exists_ f then return .data (← IO.FS.readBinFile (inStore f)).toList else return .enoent
    | .create f =>
      if ← exists_ f then return .eexist
      IO.FS.writeBinFile (inStore f) ByteArray.empty
      return .ok
    | .rename a b =>
      unless ← exists_ a do return .enoent
      IO.FS.rename (inStore a) (inStore b)
      return .ok
    | .write f off d =>
      unless ← exists_ f do return .enoent
      if off ≠ 0 then return .err   -- the protocol only writes at offset 0
      let h ← IO.FS.Handle.mk (inStore f) .readWrite
      h.write d.toByteArray
      h.flush
      return .wrote d.length
    | .append f d =>
      unless ← exists_ f do return .enoent
      let h ← IO.FS.Handle.mk (inStore f) .append
      h.write d.toByteArray
      h.flush
      return .wrote d.length
    | .trunc f n =>
      unless ← exists_ f do return .enoent
      return if ← truncatePath (inStore f).toString n.toUInt64 then .ok else .err
    | .fsync f =>
      unless ← exists_ f do return .enoent
      return if ← fsyncPath (inStore f).toString then .ok else .err
    | .fsyncdir =>
      return if ← fsyncPath mochiDir then .ok else .err
    | .unlink f =>
      unless ← exists_ f do return .enoent
      IO.FS.removeFile (inStore f)
      return .ok
    | .mkdir =>
      if ← (mochiDir : System.FilePath).pathExists then return .eexist
      IO.FS.createDir mochiDir
      return .ok
    | .fsyncparent =>
      return if ← fsyncPath "." then .ok else .err
  catch _ => return .err

/-! ## The checkpoint

`ckWrite` follows `Mochi.Crash.ckNext` from `.begin b`, performing each system
call with `sys`, until the write reports or stops. `Mochi.Crash.ckpt_atomic`
is about this program: whatever a crash leaves, `head` is never torn or mixed.
A failed write is not an error for the command: the next load replays. -/

partial def ckLoop (c : Mochi.Crash.CkCtl) : IO Bool :=
  match Mochi.Crash.ckNext c with
  | .call x k => do ckLoop (k (← sys x))
  | .emit .done _ => pure true
  | .emit _ k => ckLoop k
  | _ => pure false

/-- Write the checkpoints (the crash model's writer takes a byte list). -/
def ckWrite (hs : List ByteArray) : IO Unit :=
  for b in hs do discard <| ckLoop (.begin b.toList)

/-- Perform the command's messages; `false` if one is an error. -/
def performAll (acts : List Action) : IO Bool := do
  let mut ok := true
  for a in acts do ok := (← perform a) && ok
  return ok

/-- The exit code of performed messages: the core's `exit` if it gave one,
else 0 unless a message was an error. -/
def codeOf (msgs : List Action) (ok : Bool) : UInt32 :=
  match exitOf msgs with
  | some n => n.toUInt32
  | none => if ok then 0 else 1

/-- One `mochi` process: `Mochi.Crash.wal` from its boot state. `make` gives
the command's batch and messages from the bytes the boot reported. The batch
is supplied once, when `wal` asks for it; the messages are printed only after
the batch is acknowledged (or straight away if there is none), and the
checkpoints written after them, so a checkpoint never covers records that are
not durable. The process
exits when `wal` asks for another batch, or stops. -/
partial def runProc (make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray) :
    Mochi.Crash.Ctl → (Option Mochi.Crash.Batch × List Action × List ByteArray) → Bool → IO UInt32
  | c, pend, begun =>
    match Mochi.Crash.walNext c with
    | .call x k => do runProc make (k (← sys x)) pend begun
    | .emit (.recovered _ _) k => do
      let some (co, cl) := Mochi.Crash.loadedOf c | return 1
      match make co cl with
      | (none, msgs, hs) => do
        let ok ← performAll msgs
        ckWrite hs
        return codeOf msgs ok
      | (some b, msgs, hs) => runProc make k (some b, msgs, hs) false
    | .emit (.begin _) k => runProc make k pend true
    | .emit .ack k => do
      let ok ← performAll pend.2.1
      ckWrite pend.2.2
      let code := codeOf pend.2.1 ok
      runProc make k (none, [], []) false |>.map fun e => if e = 0 then code else e
    | .recv k =>
      match pend, begun with
      | (some b, msgs, hs), false => runProc make (k b) (some b, msgs, hs) false
      | (none, _, _), _ => return 0
      | (some _, _, _), true => do
        (← IO.getStderr).putStr "error: the change could not be made durable; nothing was changed\n"
        return 1
    | .stop => do
      (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"
      return 1

/-- `mochi forge QUERY`: one read-only process of the store protocol. Its
`make` runs `Forge.Fast.serveC` as `shellServe` does: through the checkpoint
`.mochi/head` without the objects first, with them if asked
(`Forge.Fast.serveC_eq`: it prints exactly `Forge.Api.serve`, which never has a
batch, `Forge.Api.forge_readonly`). -/
def forge (qs : List String) : IO UInt32 := do
  let some q := Mochi.Forge.Api.parseQuery qs | do
    (← IO.getStderr).putStr Mochi.Forge.Api.usage; return 2
  unless ← (mochiDir : System.FilePath).pathExists do
    (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  let ck := (← readArr (inStore Mochi.Crash.headF)).toList
  let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
    let acts := match Mochi.Forge.Fast.serveC q ck cl none with
      | [.needObjects] => Mochi.Forge.Fast.serveC q ck cl (some co)
      | acts => acts
    let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
    let (b, m) := Mochi.Crash.batchOf plain
    (b, m, [])
  runProc make .bootO (none, [], []) false

/-- The bytes of a file, or `[]` if it does not exist. -/
def readOrEmpty (f : System.FilePath) : IO Bytes := do
  if ← f.pathExists then return (← IO.FS.readBinFile f).toList else return []

/-- The agent commands (C13): one process of the store protocol with `make` =
`batchOf` of `Agent.runA` and no checkpoint. The shell walks the command's
directory (`ACmd.dir?`) if it exists, reads its `.mochi/base` and `.mochi/reads`
(empty if absent) and the clock; the core decides everything else. -/
def agent (cmd : Mochi.Impl.Agent.ACmd) : IO UInt32 := do
  let mut inp : Mochi.Impl.Agent.Input := {}
  if let some d := cmd.dir? then
    if ← (d : System.FilePath).isDir then
      inp := { inp with files := ← walk d [], base := ← readOrEmpty (Mochi.Impl.Agent.baseFile d),
                        reads := ← readOrEmpty (Mochi.Impl.Agent.readsFile d) }
  let now ← Std.Time.Timestamp.now
  inp := { inp with now := now.toMillisecondsSinceUnixEpoch.toInt.toNat }
  let inp' := inp
  runProc (fun co cl => let (b, m) := Mochi.Crash.batchOf (Mochi.Impl.Agent.runA cmd inp' co cl); (b, m, []))
    .bootO (none, [], []) false

/-- Hold an exclusive lock on `.mochi/lock` for the rest of the process, so
`mochi` processes run one at a time (the store protocol's model has one). -/
def lockStore : IO (Option IO.FS.Handle) := do
  if ← (mochiDir : System.FilePath).isDir then
    let h ← IO.FS.Handle.mk ((mochiDir : System.FilePath) / "lock") .append
    h.lock (exclusive := true)
    return some h
  return none

def run (args : List String) : IO UInt32 := do
  -- agent workflow commands (C13)
  if let some cmd := Mochi.Impl.Agent.parseA args then
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    return ← agent cmd
  -- `mochi search`: read-only, one process of the protocol with no batch
  if let "search" :: rest := args then
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    return ← runProc (fun co cl => (none, Mochi.Search.run rest co cl, [])) .bootO (none, [], []) false
  if let "forge" :: qs := args then return ← forge qs
  let some cmd := parse args | do
    (← IO.getStderr).putStr usage; (← IO.getStderr).putStr Mochi.Impl.Agent.usageA; return 2
  match cmd with
  | .init => pure ()
  | .recover => pure ()
  | _ =>
    unless ← (mochiDir : System.FilePath).pathExists do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  let files ← match cmd with
    | .snapshot dir .. => walk dir []
    | _ => pure []
  let ck ← readArr (inStore Mochi.Crash.headF)
  let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
    match cmd with
    | .init => (none, [say "initialised .mochi\n"], [])
    | .recover => (none, [say "recovered\n"], [])
    | cmd =>
      -- as `shellRun`: without the objects first, with them only if asked
      let acts := match Mochi.Impl.Fast.runCB cmd ck cl none files with
        | [.needObjects] => Mochi.Impl.Fast.runCB cmd ck cl (some co) files
        | acts => acts
      let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
      let hs := acts.filterMap fun a => match a with | .writeHead b => some b | _ => none
      let (b, msgs) := Mochi.Crash.batchOf plain
      (b, msgs, hs)
  runProc make .bootO (none, [], []) false

def main (args : List String) : IO UInt32 := do
  ReadHook.registerPid   -- Linux read-set capture: mochi's own reads are not the agent's (docs/linux.md)
  let lock ← lockStore
  let code ← run args
  -- the handle is used here, so it stays open (and locked) until now
  if let some h := lock then h.unlock
  return code
