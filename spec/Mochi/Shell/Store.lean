import Mochi.Impl.Cli
import Mochi.Crash.Cli
import Mochi.Crash.Ckpt
import Mochi.Shell.Cas

/-!
# The store shell shared by `mochi` and `mochid`

The I/O functions that perform the store protocol's system calls (`sys`), a
command's actions (`perform`), the checkpoint writer and one `mochi`
process (`runProc`). Unverified; each is listed in `docs/TCB.md` (moved here
unchanged from `spec/Main.lean`, so `mochid` can use them).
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
  -- a workspace file: a clone from the per-machine object cache, holding
  -- exactly these bytes (`Cas.materialize`); store files are written as before
  | .write f b => do
    if (f.splitOn "/").contains ".mochi" then IO.FS.writeBinFile f b.toByteArray
    else Mochi.Shell.Cas.materialize f b.toByteArray
    return true
  | .appendAfter f b => do
    let h ← IO.FS.Handle.mk f .append
    h.write b.toByteArray
    h.flush
    return true
  | .rmtree d => do
    if ← (d : System.FilePath).isDir then IO.FS.removeDirAll d
    else if ← (d : System.FilePath).pathExists then IO.FS.removeFile d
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

/-- The bytes of a file, or `[]` if it does not exist. -/
def readOrEmpty (f : System.FilePath) : IO Bytes := do
  if ← f.pathExists then return (← IO.FS.readBinFile f).toList else return []

/-- Hold an exclusive lock on `.mochi/lock` for the rest of the process, so
`mochi` processes run one at a time (the store protocol's model has one). -/
def lockStore : IO (Option IO.FS.Handle) := do
  if ← (mochiDir : System.FilePath).isDir then
    let h ← IO.FS.Handle.mk ((mochiDir : System.FilePath) / "lock") .append
    h.lock (exclusive := true)
    return some h
  return none

/-- Take the lock on `.mochi/lock` if no other process holds it (`.ok none`
when there is no store), without waiting; `.error ()` if another holds it. -/
def tryLockStore : IO (Except Unit (Option IO.FS.Handle)) := do
  if ← (mochiDir : System.FilePath).isDir then
    let h ← IO.FS.Handle.mk ((mochiDir : System.FilePath) / "lock") .append
    if ← h.tryLock (exclusive := true) then return .ok (some h)
    return .error ()
  return .ok none

