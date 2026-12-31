/-!
# The client shell's file calls (trusted; `docs/TCB.md`)

A system call that a signal interrupts before it did anything fails with `EINTR`
(Lean: `IO.Error.interrupted`), and the caller is meant to make it again. Lean's
`IO.FS` does not, and two of its functions hide it: `pathExists` and `isDir` report an
interrupted `stat` as "absent". So the shell makes its file calls here, in `Mochi.Shell.Fs`,
and nowhere else: each function is `IO.FS`'s of the same name, made again on `EINTR`. A caller
has nothing to remember. The lock (`lockFile`) and writes and appends (`writeFileR`) are
`c/mochi_fs.c`, which retries `EINTR` itself and continues a partial write where it
stopped, so a retry never writes a byte twice. `tools/remote/eintr_test.sh` interrupts
every one of these calls in turn, and checks a storm of real signals.
-/

/-- Write bytes to a file (`how`: 0 at offset 0 of an existing file, 1 appended to an
existing one, 2 a new or emptied file, 3 appended, creating it): 0 or the errno.
Retries `EINTR` and continues partial writes (`c/mochi_fs.c`). -/
@[extern "mochi_write_path"] opaque writePath (p : @& String) (b : @& ByteArray) (how : UInt8) : IO UInt32

/-- `writePath`, failing with the errno. -/
def writeFileR (f : System.FilePath) (b : ByteArray) (how : UInt8) : IO Unit := do
  let e ← writePath f.toString b how
  unless e == 0 do throw (IO.Error.otherError e s!"cannot write {f}")

namespace Mochi.Shell.Fs
open System (FilePath)

/-- Run `act` again while it fails with `EINTR`. Private: only for the actions below, which
did nothing when interrupted (one system call), only read, or carry on from what they did. -/
private partial def again (act : IO α) : IO α := do
  match ← act.toBaseIO with
  | .ok a => return a
  | .error (.interrupted ..) => again act
  | .error e => throw e

def metadata (p : FilePath) : IO IO.FS.Metadata := again p.metadata
def symlinkMetadata (p : FilePath) : IO IO.FS.Metadata := again p.symlinkMetadata
def readDir (p : FilePath) : IO (Array IO.FS.DirEntry) := again p.readDir
def readBinFile (p : FilePath) : IO ByteArray := again (IO.FS.readBinFile p)
def readFile (p : FilePath) : IO String := again (IO.FS.readFile p)
/-- At most the first `n` bytes. -/
def readPrefix (p : FilePath) (n : USize) : IO ByteArray :=
  again (IO.FS.withFile p .read fun h => h.read n)
def createDir (p : FilePath) : IO Unit := again (IO.FS.createDir p)
def removeFile (p : FilePath) : IO Unit := again (IO.FS.removeFile p)
def removeDir (p : FilePath) : IO Unit := again (IO.FS.removeDir p)
/-- Interrupted part way, it lists what is left and carries on. -/
def removeDirAll (p : FilePath) : IO Unit := again (IO.FS.removeDirAll p)
def rename (a b : FilePath) : IO Unit := again (IO.FS.rename a b)
def writeBinFile (p : FilePath) (b : ByteArray) : IO Unit := writeFileR p b 2
def writeFile (p : FilePath) (s : String) : IO Unit := writeFileR p s.toUTF8 2

def pathExists (p : FilePath) : IO Bool := do
  try discard (metadata p); return true catch _ => return false

def isDir (p : FilePath) : IO Bool := do
  try return (← metadata p).type == .dir catch _ => return false

/-- `IO.FS.createDirAll` over this module's calls: retrying Lean's own would not do, since it
turns an interrupted `stat` of a directory that is there into "already exists". -/
partial def createDirAll (p : FilePath) : IO Unit := do
  if ← isDir p then return
  if let some parent := p.parent then createDirAll parent
  try createDir p catch e => unless ← isDir p do throw e

end Mochi.Shell.Fs

namespace Mochi.Shell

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
