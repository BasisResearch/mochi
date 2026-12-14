import Mochi.Impl.Cli
import Mochi.Crash.Cli
import Mochi.Crash.Ckpt
import Mochi.Shell.Cas
import Mochi.Shell.Retry

/-!
# The store shell shared by `mochi` and `mochid`

The I/O functions that perform the store protocol's system calls (`sys`), a
command's actions (`perform`), the checkpoint writer and one `mochi`
process (`runProc`). Unverified; each is listed in `docs/TCB.md` (moved here
unchanged from `spec/Main.lean`, so `mochid` can use them).
-/

open Mochi.Impl Mochi.Impl.Cli Mochi.Shell

/-- Write bytes to a file (`how`: 0 at offset 0 of an existing file, 1 appended to an
existing one, 2 a new or emptied file, 3 appended, creating it): 0 or the errno.
Retries `EINTR` and continues partial writes (`c/mochi_fs.c`, `Mochi.Shell.Retry`). -/
@[extern "mochi_write_path"] opaque writePath (p : @& String) (b : @& ByteArray) (how : UInt8) : IO UInt32

/-- `writePath`, failing with the errno. -/
def writeFileR (f : System.FilePath) (b : ByteArray) (how : UInt8) : IO Unit := do
  let e ← writePath f.toString b how
  unless e == 0 do throw (IO.Error.otherError e s!"cannot write {f}")

/-- Read a file as a `ByteArray`; an absent file reads as empty. -/
def readArr (p : System.FilePath) : IO ByteArray := do
  if ← pathExistsR p then retryIntr (IO.FS.readBinFile p) else return ByteArray.empty

/-- Every regular file under `root`, as (path components, bytes). Directories
for which `skipDir` holds are not entered. -/
partial def walk (root : System.FilePath) (rel : List String) : IO (List (List String × Bytes)) := do
  let dir := rel.foldl (· / ·) root
  let mut out := []
  for e in ← retryIntr dir.readDir do
    match (← retryIntr e.path.metadata).type with
    | .dir => if !skipDir e.fileName then out := out ++ (← walk root (rel ++ [e.fileName]))
    | .file => out := out ++ [(rel ++ [e.fileName], (← retryIntr (IO.FS.readBinFile e.path)).toList)]
    | _ => pure ()
  return out

/-- Perform one action; `false` if it reports an error. -/
def perform : Action → IO Bool
  | .out b => do (← IO.getStdout).write b.toByteArray; return true
  | .err m => do (← IO.getStderr).putStr m; return false
  | .mkdir d => do retryIntr (IO.FS.createDirAll d); return true
  | .append f b => do writeFileR f b.toByteArray 3; return true
  -- a workspace file: a clone from the per-machine object cache, holding
  -- exactly these bytes (`Cas.materialize`); store files are written as before
  | .write f b => do
    if (f.splitOn "/").contains ".mochi" then writeFileR f b.toByteArray 2
    else Mochi.Shell.Cas.materialize f b.toByteArray
    return true
  | .appendAfter f b => do writeFileR f b.toByteArray 3; return true
  | .rmtree d => do
    if ← isDirR d then retryIntr (IO.FS.removeDirAll d)
    else if ← pathExistsR d then retryIntr (IO.FS.removeFile d)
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

/-- Perform one system call of the model. Any exception is `err`. A call that a
signal interrupts is made again (`retryIntr`, `writePath`): `EINTR` is never `err`. -/
def sys (c : Mochi.Crash.Call) : IO Mochi.Crash.Ret := do
  let exists_ (f : Mochi.Crash.Name) : IO Bool := pathExistsR (inStore f)
  let write (f : Mochi.Crash.Name) (d : Bytes) (how : UInt8) : IO Mochi.Crash.Ret := do
    return if (← writePath (inStore f).toString d.toByteArray how) == 0 then .wrote d.length else .err
  try
    match c with
    | .read f =>
      if ← exists_ f then return .data (← retryIntr (IO.FS.readBinFile (inStore f))).toList else return .enoent
    | .create f =>
      if ← exists_ f then return .eexist
      return if (← writePath (inStore f).toString ByteArray.empty 2) == 0 then .ok else .err
    | .rename a b =>
      unless ← exists_ a do return .enoent
      retryIntr (IO.FS.rename (inStore a) (inStore b))
      return .ok
    | .write f off d =>
      unless ← exists_ f do return .enoent
      if off ≠ 0 then return .err   -- the protocol only writes at offset 0
      write f d 0
    | .append f d =>
      unless ← exists_ f do return .enoent
      write f d 1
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
      retryIntr (IO.FS.removeFile (inStore f))
      return .ok
    | .mkdir =>
      if ← pathExistsR mochiDir then return .eexist
      retryIntr (IO.FS.createDir mochiDir)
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
  if ← pathExistsR f then return (← retryIntr (IO.FS.readBinFile f)).toList else return []

/-- Hold an exclusive lock on `.mochi/lock` for the rest of the process, so
`mochi` processes run one at a time (the store protocol's model has one). -/
def lockStore : IO (Option StoreLock) := do
  if ← isDirR mochiDir then
    let some l ← lockFile ((mochiDir : System.FilePath) / "lock") true |
      throw (IO.userError "cannot lock .mochi/lock")
    return some l
  return none

/-- Release the store lock. -/
def unlockStore (l : StoreLock) : IO Unit := l.unlock

/-! ## Telling that the lock we hold is still the store's lock

`flock` is held on the open file, not on the name, so a `.mochi/lock` that
another process removes (a leftover file looks stale, and removing it is the
obvious thing to try) no longer excludes anyone: the next `mochi` creates a new
file at the same name and locks that, and both processes then believe they hold
the store. That is how two `mochi pull`s appended the same records to one clone
and left it unloadable ("duplicate change 1175"); `docs/TCB.md` records the
one-process assumption this breaks. The holder writes a mark into the file it
locked, so before it writes to the store it can see that the file is gone or
belongs to someone else. -/

/-- The mark this process writes into the lock file it holds. -/
def lockMark (l : StoreLock) : IO String := do
  return s!"mochi-lock {l.fd} {← IO.monoNanosNow}\n"

/-- Write the mark into the held lock file. Failure is not fatal: the mark is a
detector, never a lock. -/
def writeLockMark (mark : String) : IO Unit := do
  try IO.FS.writeFile ((mochiDir : System.FilePath) / "lock") mark catch _ => pure ()

/-- Is `.mochi/lock` still the file this process marked? `false` if it was
removed, replaced, or marked by another process. -/
def lockMarkIs (mark : String) : IO Bool := do
  try return (← IO.FS.readFile ((mochiDir : System.FilePath) / "lock")) == mark
  catch _ => return false

/-- Take the lock on `.mochi/lock` if no other process holds it (`.ok none`
when there is no store), without waiting; `.error ()` if another holds it. -/
def tryLockStore : IO (Except Unit (Option StoreLock)) := do
  if ← isDirR mochiDir then
    match ← lockFile ((mochiDir : System.FilePath) / "lock") false with
    | some l => return .ok (some l)
    | none => return .error ()
  return .ok none

