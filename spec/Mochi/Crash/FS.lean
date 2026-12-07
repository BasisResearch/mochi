import Mochi.Impl.Codec

/-!
# A crash model of one directory of files (Ferrite-style) [trusted]

Each file has *durable* bytes (on disk), *cached* bytes (what reads see) and
the operations issued since its last `fsync` (*pending*). The directory has
durable entries, cached entries and pending directory operations.

* `write` puts bytes at an offset; it may write only a prefix (a short write)
  or fail with no effect. `append` writes at the end of the cached bytes.
* `read`, `create`, `rename`, `trunc` may fail with no effect.
* `fsync f` makes `f`'s pending operations durable. It may fail; then the
  kernel has persisted *some* prefix of them, the last possibly torn, and drops
  the rest: the cache keeps the new bytes, and a later `fsync` has nothing to
  write (Linux after `EIO`, "fsyncgate"). `fsyncdir` is the same for the
  directory.
* The store directory itself (`.mochi`) lives in a parent directory: `rdur`,
  `rcache` say whether it exists durably and in the cache, `rpend` whether its
  `mkdir` is pending. `fsyncparent` makes a pending `mkdir` durable. A failed
  `fsyncparent` persists it or leaves it pending (retried by a later
  `fsyncparent`); unlike `fsyncdir`, it does not drop it. This is an
  assumption, trusted (motivated, unchecked, by ext4 aborting its journal when
  a metadata write fails; not argued for macOS); `tools/crash_cli_check.py`
  variant `drop-parent` shows the protocol needs it. `Mochi.Swap` drops this
  assumption (ext4 and macOS) with a protocol that swaps store directories. Operations inside the store directory do not consult
  `rcache`: when it does not exist, the store directory is empty.
* `Crash fs fs'` (Perennial's `ExtSemantics.crash`): either the process was
  killed and nothing changes (the page cache survives), or the power was lost
  (`PowerLoss`): the directory and every file keep their durable state plus a
  prefix of their pending operations, the last one possibly torn, and the cache
  is the durable state. If the store directory was not durable and its pending
  `mkdir` is not persisted, it is gone, with everything in it.

Assumptions, as in Ferrite's ext4 `data=ordered` model and FSCQ: the operations
on one file persist in order, and so do the operations on the directory; a torn
`write` persists a prefix of its bytes; a truncate is atomic; nothing orders
different files, or a file against the directory.

Compared with Perennial's `crashfs` (`refs/perennial/.../Ext/Fs/Impl.lean`):
there, writes are whole-file, atomic and immediately durable, nothing fails,
and a crash changes nothing.

Checked against Mochi's WAL protocol by brute force in `tools/crash_check.py`
and `tools/crash_cli_check.py`.
-/

namespace Mochi.Crash

abbrev Bytes := List UInt8
abbrev Ino := Nat
abbrev Name := String

/-! ## Files -/

inductive FOp where
  | write (off : Nat) (d : Bytes)
  | trunc (n : Nat)
  deriving DecidableEq, Repr

/-- Writing past the end zero-fills the gap. -/
def FOp.apply : FOp → Bytes → Bytes
  | .write off d, b =>
    let b := b ++ List.replicate (off - b.length) 0
    b.take off ++ d ++ b.drop (off + d.length)
  | .trunc n, b => b.take n

def applyOps (ops : List FOp) (b : Bytes) : Bytes := ops.foldl (fun b o => o.apply b) b

/-- What a crash (or a failed `fsync`) can leave of `b` with pending `ops`: a
prefix of the ops, the next one possibly a torn write. -/
def Persist (b : Bytes) (ops : List FOp) (b' : Bytes) : Prop :=
  ∃ k, k ≤ ops.length ∧
    (b' = applyOps (ops.take k) b ∨
     ∃ off d j, ops[k]? = some (.write off d) ∧ j < d.length ∧
       b' = (FOp.write off (d.take j)).apply (applyOps (ops.take k) b))

structure File where
  dur : Bytes
  cache : Bytes
  pend : List FOp

def File.empty : File := ⟨[], [], []⟩

/-! ## The directory -/

abbrev Dir := Name → Option Ino

inductive DOp where
  | create (n : Name) (i : Ino)
  | rename (a b : Name)
  | unlink (n : Name)
  deriving DecidableEq, Repr

def DOp.apply : DOp → Dir → Dir
  | .create n i, d => fun m => if m = n then some i else d m
  | .rename a b, d => match d a with
    | none => d
    | some i => fun m => if m = b then some i else if m = a then none else d m
  | .unlink n, d => fun m => if m = n then none else d m

def applyDOps (ops : List DOp) (d : Dir) : Dir := ops.foldl (fun d o => o.apply d) d

structure FS where
  ddur : Dir
  dcache : Dir
  dpend : List DOp
  files : Ino → File
  next : Ino
  /-- The store directory exists durably, in the cache, has a pending `mkdir`. -/
  rdur : Bool
  rcache : Bool
  rpend : Bool

def FS.empty : FS := ⟨fun _ => none, fun _ => none, [], fun _ => File.empty, 0, false, false, false⟩

def FS.setFile (fs : FS) (i : Ino) (f : File) : FS :=
  { fs with files := fun j => if j = i then f else fs.files j }

/-! ## System calls -/

inductive Call where
  | read (f : Name)
  | create (f : Name)
  | rename (a b : Name)
  | write (f : Name) (off : Nat) (d : Bytes)
  | append (f : Name) (d : Bytes)
  | trunc (f : Name) (n : Nat)
  | fsync (f : Name)
  | fsyncdir
  | unlink (f : Name)
  /-- Create the store directory; `fsyncparent` syncs its parent. -/
  | mkdir
  | fsyncparent
  deriving DecidableEq, Repr

inductive Ret where
  | ok
  | wrote (n : Nat)
  | short (n : Nat)
  | data (b : Bytes)
  | err
  | enoent
  | eexist
  deriving DecidableEq, Repr

/-- The file a call needs to exist. -/
def Call.file? : Call → Option Name
  | .read f | .write f .. | .append f _ | .trunc f _ | .fsync f | .unlink f => some f
  | .rename a _ => some a
  | _ => none

/-- Writing the first `j` bytes of `d` at `off` (`j < d.length` is a short write). -/
def writeRet (d : Bytes) (j : Nat) : Ret := if j = d.length then .wrote j else .short j

/-- One system call: `Step fs c r fs'`. -/
inductive Step : FS → Call → Ret → FS → Prop
  | read {fs f i} : fs.dcache f = some i → Step fs (.read f) (.data (fs.files i).cache) fs
  | create {fs f} : fs.dcache f = none →
      Step fs (.create f) .ok
        { fs with dcache := (DOp.create f fs.next).apply fs.dcache,
                  dpend := fs.dpend ++ [.create f fs.next],
                  files := fun j => if j = fs.next then File.empty else fs.files j,
                  next := fs.next + 1 }
  | eexist {fs f i} : fs.dcache f = some i → Step fs (.create f) .eexist fs
  | rename {fs a b i} : fs.dcache a = some i →
      Step fs (.rename a b) .ok
        { fs with dcache := (DOp.rename a b).apply fs.dcache, dpend := fs.dpend ++ [.rename a b] }
  | write {fs f i off d j} : fs.dcache f = some i → j ≤ d.length →
      Step fs (.write f off d) (writeRet d j)
        (fs.setFile i { fs.files i with
          cache := (FOp.write off (d.take j)).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.write off (d.take j)] })
  | append {fs f i d j} : fs.dcache f = some i → j ≤ d.length →
      Step fs (.append f d) (writeRet d j)
        (fs.setFile i { fs.files i with
          cache := (FOp.write (fs.files i).cache.length (d.take j)).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.write (fs.files i).cache.length (d.take j)] })
  | trunc {fs f i n} : fs.dcache f = some i →
      Step fs (.trunc f n) .ok
        (fs.setFile i { fs.files i with
          cache := (FOp.trunc n).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.trunc n] })
  | fsync {fs f i} : fs.dcache f = some i →
      Step fs (.fsync f) .ok
        (fs.setFile i { fs.files i with
          dur := applyOps (fs.files i).pend (fs.files i).dur, pend := [] })
  | fsyncFail {fs f i b} : fs.dcache f = some i → Persist (fs.files i).dur (fs.files i).pend b →
      Step fs (.fsync f) .err (fs.setFile i { fs.files i with dur := b, pend := [] })
  | fsyncdir {fs} : Step fs .fsyncdir .ok { fs with ddur := applyDOps fs.dpend fs.ddur, dpend := [] }
  | fsyncdirFail {fs k} : k ≤ fs.dpend.length →
      Step fs .fsyncdir .err { fs with ddur := applyDOps (fs.dpend.take k) fs.ddur, dpend := [] }
  | unlink {fs f i} : fs.dcache f = some i →
      Step fs (.unlink f) .ok
        { fs with dcache := (DOp.unlink f).apply fs.dcache, dpend := fs.dpend ++ [.unlink f] }
  | mkdir {fs} : fs.rcache = false → Step fs .mkdir .ok { fs with rcache := true, rpend := true }
  | mkdirExists {fs} : fs.rcache = true → Step fs .mkdir .eexist fs
  | fsyncparent {fs} : Step fs .fsyncparent .ok { fs with rdur := fs.rdur || fs.rpend, rpend := false }
  /-- A failed `fsyncparent` that persisted the `mkdir` (or left it pending: `fail`). -/
  | fsyncparentFail {fs} : Step fs .fsyncparent .err { fs with rdur := fs.rdur || fs.rpend, rpend := false }
  /-- A missing file. -/
  | enoent {fs c f} : c.file? = some f → fs.dcache f = none → Step fs c .enoent fs
  /-- Any call but `fsync`/`fsyncdir` may fail with no effect. -/
  | fail {fs c} : c ≠ .fsyncdir → (∀ f, c ≠ .fsync f) → Step fs c .err fs

/-! ## Crashes -/

def PowerLoss (fs fs' : FS) : Prop :=
  (fs'.rdur = fs.rdur ∨ fs'.rdur = (fs.rdur || fs.rpend)) ∧ fs'.rcache = fs'.rdur ∧ fs'.rpend = false ∧
  fs'.dcache = fs'.ddur ∧ fs'.dpend = [] ∧ fs'.next = fs.next ∧
  (fs'.rdur = false → fs'.ddur = fun _ => none) ∧
  (fs'.rdur = true →
    (∃ k, k ≤ fs.dpend.length ∧ fs'.ddur = applyDOps (fs.dpend.take k) fs.ddur) ∧
    ∀ i, Persist (fs.files i).dur (fs.files i).pend (fs'.files i).dur ∧
      (fs'.files i).cache = (fs'.files i).dur ∧ (fs'.files i).pend = [])

/-- A crash: the process is killed (the page cache survives), or the power is lost. -/
def Crash (fs fs' : FS) : Prop := fs' = fs ∨ PowerLoss fs fs'

end Mochi.Crash
