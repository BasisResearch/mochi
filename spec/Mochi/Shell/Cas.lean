import Mochi.Impl.Fast.Sha256Dense
import Mochi.BuildCache.Core

/-!
# The per-machine object cache (trusted shell; `docs/TCB.md`, `docs/disk.md`)

One content-addressed directory per machine, shared by every workspace and
every Lake build on it: `blobs/HH/HASH` holds bytes by SHA-256, in the build
cache's layout (`Shell/BuildCache.lean`), so the same directory is also a local
build cache (`index`).

Files are placed by copy-on-write clone of a blob (`clonefile` on APFS,
`FICLONE` on btrfs/XFS), so N workspaces with the same file use its blocks
once, and editing one workspace's copy changes nothing else. Where the file
system cannot clone, a workspace file is written as before; only build
outputs that Lean replaces rather than rewrites (`.olean`, `.ilean`: Lean
unlinks them before writing) may instead be hard links to a read-only blob.

**What the shell guarantees** (`materialize`, tested by
`tools/disk_test.sh`): after `materialize f b`, the file `f` holds exactly
`b`, however it was placed. A blob is used only after its bytes are checked
against what is wanted (equality with `b`, or its SHA-256 for build outputs),
it is written once through a rename and made read-only, and a clone is a
snapshot of it. So the proved core's file writes mean what they meant: a
workspace's files equal its base snapshot plus its edits.
-/

namespace Mochi.Shell.Cas

open System Mochi.BuildCache

@[extern "mochi_clone_file"] opaque cloneFile' (src dst : @& String) : IO Bool
@[extern "mochi_link_file"] opaque linkFile (src dst : @& String) : IO Bool
@[extern "mochi_free_bytes"] opaque freeBytes (path : @& String) : IO UInt64

/-- A clone, unless `MOCHI_CAS_NOCLONE=1` (tests: act as a file system that cannot clone). -/
def cloneFile (src dst : String) : IO Bool := do
  if (← IO.getEnv "MOCHI_CAS_NOCLONE") == some "1" then return false
  cloneFile' src dst

/-- Files smaller than this are written, not cloned (a clone saves no block). -/
def minClone : Nat := 8192

/-- The cache directory: `$MOCHI_CACHE`, else `~/.cache/mochi/cas`. -/
def cacheDir : IO FilePath := do
  if let some d := ← IO.getEnv "MOCHI_CACHE" then if !d.isEmpty then return d
  let home := (← IO.getEnv "HOME").getD "/tmp"
  return FilePath.mk home / ".cache" / "mochi" / "cas"

/-- Cloning is on unless `MOCHI_CAS=0`. -/
def enabled : IO Bool := return (← IO.getEnv "MOCHI_CAS") != some "0"

def blobPath (dir : FilePath) (h : String) : FilePath := dir / "blobs" / (h.take 2).toString / h

def readOnly : IO.AccessRight := { read := true }
def fileRights (w : Bool) : IO.FileRight :=
  { user := { read := true, write := w }, group := readOnly, other := readOnly }

def tmpName (f : FilePath) : IO FilePath := return f.toString ++ s!".mochi-tmp{← IO.Process.getPID}"

def removeIfExists (f : FilePath) : IO Unit := do
  try IO.FS.removeFile f catch _ => pure ()

/-- Write bytes through a temporary file and a rename, so no reader sees half. -/
def writeAtomic (f : FilePath) (b : ByteArray) : IO Unit := do
  if let some d := f.parent then IO.FS.createDirAll d
  let tmp ← tmpName f
  IO.FS.writeBinFile tmp b
  IO.FS.rename tmp f

/-- Use the existing verified dense implementation to name workspace blobs.
The independent byte comparison on a cache hit remains mandatory. -/
def blobName (b : ByteArray) : String :=
  Hash.Sha256.Hex.encode (Mochi.Impl.Fast.Sha256Dense.sha256 b)

theorem blobName_eq (b : ByteArray) : blobName b = sha256Hex b := by
  rw [blobName, Mochi.Impl.Fast.Sha256Dense.sha256_eq, Mochi.Impl.Fast.Sha256R.sha256_eq]
  rfl

#print axioms blobName_eq

/-- A blob holding exactly `b`, in `dir`: the existing one if its bytes are `b`,
else written (once, read-only). `none` if it could not be written. -/
def putBytes (dir : FilePath) (b : ByteArray) : IO (Option FilePath) := do
  let h := blobName b
  let f := blobPath dir h
  try
    if ← f.pathExists then
      if (← IO.FS.readBinFile f) == b then return some f
      -- a damaged blob: replace it
      try IO.setAccessRights f (fileRights true) catch _ => pure ()
    writeAtomic f b
    IO.setAccessRights f (fileRights false)
    return some f
  catch _ => return none

/-- Add file `src` (whose SHA-256 is `h`) to the cache by cloning it, so the
cache shares its blocks; a copy where the file system cannot clone. -/
def putFile (dir : FilePath) (src : FilePath) (h : String) : IO Bool := do
  let f := blobPath dir h
  if ← f.pathExists then
    if sha256Hex (← IO.FS.readBinFile f) == h then return true
    try IO.setAccessRights f (fileRights true) catch _ => pure ()
  try
    if let some d := f.parent then IO.FS.createDirAll d
    let tmp ← tmpName f
    removeIfExists tmp
    if !(← cloneFile src.toString tmp.toString) then IO.FS.writeBinFile tmp (← IO.FS.readBinFile src)
    -- the clone is a snapshot: check it is the bytes hashed
    if sha256Hex (← IO.FS.readBinFile tmp) != h then removeIfExists tmp; return false
    IO.setAccessRights tmp (fileRights false)
    IO.FS.rename tmp f
    return true
  catch _ => return false

/-- Place blob `blob` at `f` (replacing `f`): a writable clone, or, if
`linkOk` and the file system cannot clone, a hard link to the read-only blob.
False if neither worked (the caller writes). -/
def placeBlob (blob f : FilePath) (linkOk : Bool) : IO Bool := do
  if let some d := f.parent then IO.FS.createDirAll d
  let tmp ← tmpName f
  removeIfExists tmp
  if ← cloneFile blob.toString tmp.toString then
    IO.setAccessRights tmp (fileRights true)
    IO.FS.rename tmp f
    return true
  if linkOk then
    if ← linkFile blob.toString tmp.toString then
      IO.FS.rename tmp f
      return true
  return false

/-- **Make `f` hold exactly `b`**: a clone of the cache's blob for `b` when
cloning is on and `b` is large enough, else a plain write. -/
def materialize (f : FilePath) (b : ByteArray) : IO Unit := do
  if b.size < minClone || !(← enabled) then IO.FS.writeBinFile f b; return
  let dir ← cacheDir
  match ← putBytes dir b with
  | some blob =>
    if ← (try placeBlob blob f false catch _ => pure false) then return
    IO.FS.writeBinFile f b
  | none => IO.FS.writeBinFile f b

/-- Lean replaces these build outputs (unlink, then write), so a hard link to a
read-only blob is safe for them; it rewrites the others in place. C29 added the module
system's `.olean.private`, `.olean.server`, `.ir`, `.ir.sig` and the `.c` file: tested on
v4.34.1 and v4.37.0-rc1 (`tools/multilean_test.sh`, section 6: a rebuild over linked
outputs leaves the blob as it was). On ext4 they are most of a Mathlib workspace. -/
def linkSafe (p : String) : Bool :=
  [".olean", ".ilean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".c"].any (fun (e : String) => p.endsWith e)

/-- Total size of the regular files under `d` (apparent bytes) and their count. -/
partial def duApparent (d : FilePath) : IO (Nat × Nat) := do
  if !(← d.pathExists) then return (0, 0)
  let mut n := 0
  let mut k := 0
  for ent in ← d.readDir do
    let md ← try some <$> ent.path.symlinkMetadata catch _ => pure none
    match md with
    | some m =>
      if m.type == .dir then
        let (a, b) ← duApparent ent.path
        n := n + a; k := k + b
      else if m.type == .file then
        n := n + m.byteSize.toNat; k := k + 1
    | none => pure ()
  return (n, k)

end Mochi.Shell.Cas
