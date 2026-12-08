/-!
# Interrupted system calls (trusted; `docs/TCB.md`)

A system call that a signal interrupts before it did anything fails with `EINTR`
(Lean: `IO.Error.interrupted`), and the caller is meant to make it again. The store
shell does, for every call it makes on `.mochi` (reads, renames, removals,
existence checks); the lock (`lockFile`) and writes and appends go through `mochi_write_path`
(`c/mochi_fs.c`), which retries `EINTR` itself and continues a partial write where
it stopped, so a retry never writes a byte twice. `tools/remote/eintr_test.sh` checks
this under injected `EINTR`s and under a storm of real signals.
-/

namespace Mochi.Shell

/-- Run `act` again while it fails with `EINTR`. Only for actions that did nothing
when interrupted (one system call, or reads). -/
partial def retryIntr (act : IO α) : IO α := do
  match ← act.toBaseIO with
  | .ok a => return a
  | .error (.interrupted ..) => retryIntr act
  | .error e => throw e

/-- `FilePath.pathExists`, retried on `EINTR` (which `pathExists` reports as "absent"). -/
partial def pathExistsR (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok _ => return true
  | .error (.interrupted ..) => pathExistsR p
  | .error _ => return false

/-- `FilePath.isDir`, retried on `EINTR`. -/
partial def isDirR (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok m => return m.type == .dir
  | .error (.interrupted ..) => isDirR p
  | .error _ => return false

/-- The store lock: a descriptor holding an exclusive `flock` on `.mochi/lock`. -/
structure StoreLock where
  fd : UInt32

@[extern "mochi_lock_path"] opaque lockPath (p : @& String) (block : UInt8) : IO UInt32
@[extern "mochi_unlock_fd"] opaque unlockFd (fd : UInt32) : IO Unit

/-- Take the lock on `path` (`c/mochi_fs.c`: open and `flock`, each retried on `EINTR`),
waiting for it if `block`: `.ok (some l)`, `.ok none` if another process holds it
(only without `block`), or an error. -/
def lockFile (path : System.FilePath) (block : Bool) : IO (Option StoreLock) := do
  let r ← lockPath path.toString (if block then 1 else 0)
  if r == 0xFFFFFFFF then return none
  if r == 0xFFFFFFFE then throw (IO.userError s!"cannot lock {path}")
  return some ⟨r⟩

def StoreLock.unlock (l : StoreLock) : IO Unit := unlockFd l.fd

end Mochi.Shell
