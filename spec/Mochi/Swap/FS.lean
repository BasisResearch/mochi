import Mochi.Crash.FS

/-!
# A crash model of a parent directory of store directories, for ext4 and macOS [trusted]

Generalises `Mochi.Crash.FS` (one store directory whose parent only ever gains
it) to a parent directory holding several store directories by name, so that
recovery can build a new store directory and rename it into place.

* **Names.** The parent's entries that the model sees are `DName`s: the store
  `.mochi`, staging directories `.mochi-s<k>` and retired ones `.mochi-o<k>`
  (`Main.lean` renders them; other entries of the parent are not touched).
* **Store directories** are as in `Mochi.Crash.FS`: durable entries, cached
  entries, pending operations; `fsyncdir d` persists them and a failed one
  persists a prefix and drops the rest. Files are global, by inode, as there:
  `fsync` failure persists a prefix (the last op possibly torn) and drops the
  rest.
* **The parent** has durable entries, cached entries and pending operations
  (`mkdir n`, `renamedir a b`, `rmdir n`). `renamedir` refuses an existing
  target (the shell uses `RENAME_NOREPLACE` on Linux, `RENAME_EXCL` on macOS);
  `rmdir` refuses a non-empty directory. `fsyncparent` persists the pending
  operations. A failed `fsyncparent` persists a prefix of them, then:
  - `ext4` keeps the rest pending, so a later `fsyncparent` persists them;
  - `macos` either keeps the rest pending or drops it (dropped operations stay
    in the cache but never become durable), chosen afresh at each failure.
  So `macos` allows every `ext4` behaviour. Neither is checked against a
  kernel: `ext4` is motivated by its journal (a failed commit aborts the
  journal and the metadata stays dirty in memory). `macos` is meant as the
  case where `fsync(2)` on a directory promises nothing after an error, but
  the model still assumes the parent's operations persist in issue order (a
  prefix, here and on power loss); that is not argued for APFS.
* `list` returns the cached entries of the parent.
* Every call but `fsync`, `fsyncdir` and `fsyncparent` may fail with no effect.
* **Crash**: a kill keeps everything (the page cache survives). A power loss
  keeps a prefix of the parent's pending operations, of each store
  directory's, and of each file's (the last possibly torn); caches become the
  durable state. A store directory whose name is not durable is unreachable.

Renames in the parent persist by name, as the checker models them: a durable
`renamedir a b` moves whatever is durably called `a`.

Checked against the swap protocol by brute force in `tools/crash_swap_check.py`.
-/

namespace Mochi.Swap

open Mochi.Crash (Bytes Ino Name FOp applyOps Persist File Dir DOp applyDOps)

inductive Plat where
  | ext4
  | macos
  deriving DecidableEq, Repr

/-- The parent's entries the model sees. -/
inductive DName where
  /-- `.mochi` -/
  | store
  /-- `.mochi-s<k>`: a store being built by recovery. -/
  | stg (k : Nat)
  /-- `.mochi-o<k>`: a store recovery has replaced. -/
  | old (k : Nat)
  deriving DecidableEq, Repr

abbrev DId := Nat
abbrev PDir := DName → Option DId

inductive POp where
  | mk (n : DName) (d : DId)
  | mv (a b : DName)
  | rm (n : DName)
  deriving DecidableEq, Repr

def POp.apply : POp → PDir → PDir
  | .mk n x, p => fun m => if m = n then some x else p m
  | .mv a b, p => match p a with
    | none => p
    | some x => fun m => if m = b then some x else if m = a then none else p m
  | .rm n, p => fun m => if m = n then none else p m

def applyPOps (ops : List POp) (p : PDir) : PDir := ops.foldl (fun p o => o.apply p) p

/-- A store directory. -/
structure SDir where
  dur : Dir
  cache : Dir
  pend : List DOp

def SDir.empty : SDir := ⟨fun _ => none, fun _ => none, []⟩

structure FS where
  pdur : PDir
  pcache : PDir
  ppend : List POp
  dirs : DId → SDir
  files : Ino → File
  next : Ino
  dnext : DId

def FS.empty : FS :=
  ⟨fun _ => none, fun _ => none, [], fun _ => SDir.empty, fun _ => File.empty, 0, 0⟩

def FS.setFile (fs : FS) (i : Ino) (f : File) : FS :=
  { fs with files := fun j => if j = i then f else fs.files j }

def FS.setDir (fs : FS) (x : DId) (s : SDir) : FS :=
  { fs with dirs := fun y => if y = x then s else fs.dirs y }

/-- The cached entries of store directory `d` (none if it is missing). -/
def FS.ents (fs : FS) (d : DName) : Dir :=
  match fs.pcache d with
  | some x => (fs.dirs x).cache
  | none => fun _ => none

/-! ## System calls -/

inductive Call where
  | read (d : DName) (f : Name)
  | create (d : DName) (f : Name)
  | rename (d : DName) (a b : Name)
  | write (d : DName) (f : Name) (off : Nat) (b : Bytes)
  | append (d : DName) (f : Name) (b : Bytes)
  | trunc (d : DName) (f : Name) (n : Nat)
  | fsync (d : DName) (f : Name)
  | fsyncdir (d : DName)
  | unlink (d : DName) (f : Name)
  | list
  | mkdir (d : DName)
  | renamedir (a b : DName)
  | rmdir (d : DName)
  | fsyncparent
  deriving DecidableEq, Repr

inductive Ret where
  | ok
  | wrote (n : Nat)
  | short (n : Nat)
  | data (b : Bytes)
  | names (l : List DName)
  | err
  | enoent
  | eexist
  | enotempty
  deriving DecidableEq, Repr

/-- The store directory and file a call needs to exist. -/
def Call.file? : Call → Option (DName × Name)
  | .read d f | .write d f .. | .append d f _ | .trunc d f _ | .fsync d f | .unlink d f => some (d, f)
  | .rename d a _ => some (d, a)
  | _ => none

/-- Calls that may fail with no effect: all but the syncs. -/
def Call.mayFail : Call → Bool
  | .fsync .. | .fsyncdir _ | .fsyncparent => false
  | _ => true

def writeRet (d : Bytes) (j : Nat) : Ret := if j = d.length then .wrote j else .short j

/-- Apply a change to the cached entries of directory `x`, recording the op. -/
def FS.dop (fs : FS) (x : DId) (o : DOp) : FS :=
  fs.setDir x { fs.dirs x with cache := o.apply (fs.dirs x).cache, pend := (fs.dirs x).pend ++ [o] }

/-- Apply a change to the parent's cache, recording the op. -/
def FS.pop (fs : FS) (o : POp) : FS :=
  { fs with pcache := o.apply fs.pcache, ppend := fs.ppend ++ [o] }

/-- One system call on platform `p`: `Step p fs c r fs'`. -/
inductive Step (p : Plat) : FS → Call → Ret → FS → Prop
  | read {fs d f x i} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Step p fs (.read d f) (.data (fs.files i).cache) fs
  | create {fs d f x} : fs.pcache d = some x → (fs.dirs x).cache f = none →
      Step p fs (.create d f) .ok
        { fs.dop x (.create f fs.next) with
          files := fun j => if j = fs.next then File.empty else fs.files j, next := fs.next + 1 }
  | eexist {fs d f x i} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Step p fs (.create d f) .eexist fs
  | rename {fs d a b x i} : fs.pcache d = some x → (fs.dirs x).cache a = some i →
      Step p fs (.rename d a b) .ok (fs.dop x (.rename a b))
  | write {fs d f x i off b j} : fs.pcache d = some x → (fs.dirs x).cache f = some i → j ≤ b.length →
      Step p fs (.write d f off b) (writeRet b j)
        (fs.setFile i { fs.files i with
          cache := (FOp.write off (b.take j)).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.write off (b.take j)] })
  | append {fs d f x i b j} : fs.pcache d = some x → (fs.dirs x).cache f = some i → j ≤ b.length →
      Step p fs (.append d f b) (writeRet b j)
        (fs.setFile i { fs.files i with
          cache := (FOp.write (fs.files i).cache.length (b.take j)).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.write (fs.files i).cache.length (b.take j)] })
  | trunc {fs d f x i n} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Step p fs (.trunc d f n) .ok
        (fs.setFile i { fs.files i with
          cache := (FOp.trunc n).apply (fs.files i).cache,
          pend := (fs.files i).pend ++ [.trunc n] })
  | fsync {fs d f x i} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Step p fs (.fsync d f) .ok
        (fs.setFile i { fs.files i with dur := applyOps (fs.files i).pend (fs.files i).dur, pend := [] })
  | fsyncFail {fs d f x i b} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Persist (fs.files i).dur (fs.files i).pend b →
      Step p fs (.fsync d f) .err (fs.setFile i { fs.files i with dur := b, pend := [] })
  | fsyncdir {fs d x} : fs.pcache d = some x →
      Step p fs (.fsyncdir d) .ok
        (fs.setDir x { fs.dirs x with dur := applyDOps (fs.dirs x).pend (fs.dirs x).dur, pend := [] })
  | fsyncdirFail {fs d x k} : fs.pcache d = some x → k ≤ (fs.dirs x).pend.length →
      Step p fs (.fsyncdir d) .err
        (fs.setDir x { fs.dirs x with dur := applyDOps ((fs.dirs x).pend.take k) (fs.dirs x).dur, pend := [] })
  | unlink {fs d f x i} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Step p fs (.unlink d f) .ok (fs.dop x (.unlink f))
  /-- A missing file or store directory. -/
  | enoent {fs c d f} : c.file? = some (d, f) → fs.ents d f = none → Step p fs c .enoent fs
  | enoentDir {fs d} : fs.pcache d = none → Step p fs (.fsyncdir d) .enoent fs
  | list {fs l} : (∀ n, n ∈ l ↔ (fs.pcache n).isSome) → Step p fs .list (.names l) fs
  | mkdir {fs d} : fs.pcache d = none →
      Step p fs (.mkdir d) .ok
        { (fs.pop (.mk d fs.dnext)) with
          dirs := fun y => if y = fs.dnext then SDir.empty else fs.dirs y, dnext := fs.dnext + 1 }
  | mkdirExists {fs d x} : fs.pcache d = some x → Step p fs (.mkdir d) .eexist fs
  | renamedir {fs a b x} : fs.pcache a = some x → fs.pcache b = none →
      Step p fs (.renamedir a b) .ok (fs.pop (.mv a b))
  | renamedirExists {fs a b y} : fs.pcache b = some y → Step p fs (.renamedir a b) .eexist fs
  | renamedirMissing {fs a b} : fs.pcache a = none → Step p fs (.renamedir a b) .enoent fs
  | rmdir {fs d x} : fs.pcache d = some x → (∀ f, (fs.dirs x).cache f = none) →
      Step p fs (.rmdir d) .ok (fs.pop (.rm d))
  | rmdirFull {fs d x f i} : fs.pcache d = some x → (fs.dirs x).cache f = some i →
      Step p fs (.rmdir d) .enotempty fs
  | rmdirMissing {fs d} : fs.pcache d = none → Step p fs (.rmdir d) .enoent fs
  | fsyncparent {fs} :
      Step p fs .fsyncparent .ok { fs with pdur := applyPOps fs.ppend fs.pdur, ppend := [] }
  /-- A failed `fsyncparent` persists a prefix; ext4 keeps the rest pending, macOS keeps it or
  drops it, chosen at each failure. -/
  | fsyncparentFail {fs k Q} : k ≤ fs.ppend.length → (Q = fs.ppend.drop k ∨ (p = .macos ∧ Q = [])) →
      Step p fs .fsyncparent .err
        { fs with pdur := applyPOps (fs.ppend.take k) fs.pdur, ppend := Q }
  /-- Any call but the syncs may fail with no effect. -/
  | fail {fs c} : c.mayFail = true → Step p fs c .err fs

/-! ## Crashes -/

def PowerLoss (fs fs' : FS) : Prop :=
  (∃ k, k ≤ fs.ppend.length ∧ fs'.pdur = applyPOps (fs.ppend.take k) fs.pdur) ∧
  fs'.pcache = fs'.pdur ∧ fs'.ppend = [] ∧ fs'.next = fs.next ∧ fs'.dnext = fs.dnext ∧
  (∀ x, (∃ k, k ≤ (fs.dirs x).pend.length ∧
          (fs'.dirs x).dur = applyDOps ((fs.dirs x).pend.take k) (fs.dirs x).dur) ∧
        (fs'.dirs x).cache = (fs'.dirs x).dur ∧ (fs'.dirs x).pend = []) ∧
  ∀ i, Persist (fs.files i).dur (fs.files i).pend (fs'.files i).dur ∧
    (fs'.files i).cache = (fs'.files i).dur ∧ (fs'.files i).pend = []

/-- A crash: the process is killed (the page cache survives), or the power is lost. -/
def Crash (fs fs' : FS) : Prop := fs' = fs ∨ PowerLoss fs fs'

end Mochi.Swap
