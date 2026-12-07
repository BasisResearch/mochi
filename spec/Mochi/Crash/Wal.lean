import Mochi.Crash.Node
import Mochi.Impl.Log

/-!
# Mochi's store on disk, and its crash theorem (T10)

The store is two append-only files of frames (`Impl/Log.lean`): `objects`
(object bytes) and `log` (records). A request is a `Batch`: the objects and
the records one `mochi` command appends (`doSnapshot` appends one object and
its records; `merge` appends one record).

**Boot program** (`wal`): boot, then serve. Every `mochi` process runs it
(`Cli.lean`).

* *Boot.* Read both files and the marker `dirty`. If the marker is absent and
  both files exist with no torn tail, the store is clean: report it (the fast
  path; no system call writes). Otherwise create the store directory if it is
  missing, create the marker, `fsync` the parent directory, and recover; then
  remove the marker and report. The marker is present whenever the store may
  be unclean (the cache ahead of the disk, a pending rename), so a process
  that finds no marker can trust what it reads; creating it needs no `fsync`,
  as only a kill (which keeps the cache) leaves an unclean store behind.
* *Recover.* Read both files, creating a missing one. For each file, copy its
  valid frames (`readFrames`) to `f.tmp`, `fsync` it, and `rename` it over `f`;
  then `fsync` the directory, and report the recovered objects and records.
  Copying every time is what makes recovery correct after a failed `fsync`.
  The cache may hold bytes the disk does not, and a name we read may not be
  durable. A fresh write and a fresh rename, both synced, persist exactly what
  recovery read.
* *Serve.* For each batch, create the marker, append its objects and `fsync`,
  then append its records and `fsync`, then acknowledge, and remove the marker.
  If an append or `fsync` fails, truncate that file back to its last durable
  length and `fsync` it (repair), then remove the marker; if repair fails, stop
  (the marker stays, so the next process recovers). A stopped node is
  restarted by a crash (`Node.lean`).

**T10** (`t10`, `Main.lean`): in every execution with crashes from an empty directory, each
time recovery finishes, what it recovered is `Allowed` by the batches issued
before it. Over the issued batches in order, the objects are `take q_i` of each
batch's objects and the records `take p_i` of each batch's records. An
acknowledged batch is whole. A batch with any record recovered has all its
objects, so no record refers to a missing object.

`recover_live` and `serve_live` rule out the vacuous protocol: without faults,
recovery finishes from any state, and a batch is acknowledged.

Checked by brute force in `tools/crash_check.py` (recovery and serving; its
variants `shell`, `truncate-recover`, `fsync-order`, `no-repair`, `inplace`,
`no-rewrite`, `no-dirsync` all violate T10) and `tools/crash_cli_check.py`
(the boot, the marker and the store directory, one batch per process; its
variants `no-marker`, `late-marker`, `no-parent-sync`, `drop-parent` all
violate T10 or stability).
-/

namespace Mochi.Crash

open Mochi.Impl (frames readFrames)

def objF : Name := "objects"
def logF : Name := "log"
def tmp (f : Name) : Name := f ++ ".tmp"
/-- Present while the store may be unclean: created before any change, removed
after the change is done. The next process recovers if it finds it. -/
def dirtyF : Name := "dirty"

structure Batch where
  objs : List Bytes
  recs : List Bytes

inductive Obs where
  /-- The node starts on a batch. -/
  | begin (b : Batch)
  /-- The node tells the client the batch it began last is durable. -/
  | ack
  /-- Recovery finished with these objects and records. -/
  | recovered (objs recs : List Bytes)

/-- The valid frames of `c`, re-encoded: the bytes recovery keeps. -/
def valid (c : Bytes) : Bytes := frames (readFrames c).1

inductive Ctl where
  -- boot: read both files and the marker (nothing is created)
  | bootO
  | bootL (co : Option Bytes)
  | bootD (co cl : Option Bytes)
  /-- The fast path: the store is clean; report it. -/
  | fastRec (co cl : Bytes)
  -- the slow path: make the store directory durable, mark the store, recover
  | mkdirS
  | markS
  | syncP
  -- recovery: read both files, creating a missing one
  | readO
  | createO
  | readL (co : Bytes)
  | createL (co : Bytes)
  -- copy file `f`'s valid frames to `f.tmp`, sync it, rename it over `f`
  | mkTmp (f : Name) (co cl : Bytes)
  | clearTmp (f : Name) (co cl : Bytes)
  | writeTmp (f : Name) (co cl : Bytes)
  | syncTmp (f : Name) (co cl : Bytes)
  | renameTmp (f : Name) (co cl : Bytes)
  | syncDir (co cl : Bytes)
  | unmark (co cl : Bytes)
  | recovered (co cl : Bytes)
  -- serving; `lo`, `ll` are the durable lengths of the two files
  | serve (lo ll : Nat)
  | begin (lo ll : Nat) (b : Batch)
  | markB (lo ll : Nat) (b : Batch)
  | appendO (lo ll : Nat) (b : Batch)
  | syncO (lo ll : Nat) (b : Batch)
  | appendL (lo ll : Nat) (b : Batch)
  | syncL (lo ll : Nat) (b : Batch)
  | ack (lo ll : Nat) (b : Batch)
  -- repair `f` after a failed append or fsync: truncate to `n`, sync
  | repairTrunc (f : Name) (n lo ll : Nat)
  | repairSync (f : Name) (lo ll : Nat)
  -- the change is done (acknowledged or repaired): remove the marker
  | unmarkB (lo ll : Nat)
  | stop

/-- The fast path's test: no marker, both files present with no torn tail. -/
def fastOK : Option Bytes → Option Bytes → Ret → Option (Bytes × Bytes)
  | some co, some cl, .enoent => if valid co = co ∧ valid cl = cl then some (co, cl) else none
  | _, _, _ => none

def walNext : Ctl → Act Batch Obs Ctl
  | .bootO => .call (.read objF) fun
      | .data b => .bootL (some b)
      | _ => .bootL none
  | .bootL co => .call (.read logF) fun
      | .data b => .bootD co (some b)
      | _ => .bootD co none
  | .bootD co cl => .call (.read dirtyF) fun r =>
      match fastOK co cl r with
      | some (co, cl) => .fastRec co cl
      | none => .mkdirS
  | .fastRec co cl =>
      .emit (.recovered (readFrames co).1 (readFrames cl).1) (.serve co.length cl.length)
  | .mkdirS => .call .mkdir fun
      | .ok | .eexist => .markS
      | _ => .stop
  | .markS => .call (.create dirtyF) fun
      | .ok | .eexist => .syncP
      | _ => .stop
  | .syncP => .call .fsyncparent fun
      | .ok => .readO
      | _ => .stop
  | .readO => .call (.read objF) fun
      | .data b => .readL b
      | .enoent => .createO
      | _ => .stop
  | .createO => .call (.create objF) fun
      | .ok => .readL []
      | _ => .stop
  | .readL co => .call (.read logF) fun
      | .data b => .mkTmp objF co b
      | .enoent => .createL co
      | _ => .stop
  | .createL co => .call (.create logF) fun
      | .ok => .mkTmp objF co []
      | _ => .stop
  | .mkTmp f co cl => .call (.create (tmp f)) fun
      | .ok => .writeTmp f co cl
      | .eexist => .clearTmp f co cl
      | _ => .stop
  | .clearTmp f co cl => .call (.trunc (tmp f) 0) fun
      | .ok => .writeTmp f co cl
      | _ => .stop
  | .writeTmp f co cl => .call (.write (tmp f) 0 (valid (if f = objF then co else cl))) fun
      | .wrote _ => .syncTmp f co cl
      | _ => .stop
  | .syncTmp f co cl => .call (.fsync (tmp f)) fun
      | .ok => .renameTmp f co cl
      | _ => .stop
  | .renameTmp f co cl => .call (.rename (tmp f) f) fun
      | .ok => if f = objF then .mkTmp logF co cl else .syncDir co cl
      | _ => .stop
  | .syncDir co cl => .call .fsyncdir fun
      | .ok => .unmark co cl
      | _ => .stop
  | .unmark co cl => .call (.unlink dirtyF) fun _ => .recovered co cl
  | .recovered co cl =>
      .emit (.recovered (readFrames co).1 (readFrames cl).1) (.serve (valid co).length (valid cl).length)
  | .serve lo ll => .recv fun b => .begin lo ll b
  | .begin lo ll b => .emit (.begin b) (.markB lo ll b)
  | .markB lo ll b => .call (.create dirtyF) fun
      | .ok | .eexist => .appendO lo ll b
      | _ => .stop
  | .appendO lo ll b => .call (.append objF (frames b.objs)) fun
      | .wrote _ => .syncO lo ll b
      | _ => .repairTrunc objF lo lo ll
  | .syncO lo ll b => .call (.fsync objF) fun
      | .ok => .appendL (lo + (frames b.objs).length) ll b
      | _ => .repairTrunc objF lo lo ll
  | .appendL lo ll b => .call (.append logF (frames b.recs)) fun
      | .wrote _ => .syncL lo ll b
      | _ => .repairTrunc logF ll lo ll
  | .syncL lo ll b => .call (.fsync logF) fun
      | .ok => .ack lo ll b
      | _ => .repairTrunc logF ll lo ll
  | .ack lo ll b => .emit .ack (.unmarkB lo (ll + (frames b.recs).length))
  | .repairTrunc f n lo ll => .call (.trunc f n) fun
      | .ok => .repairSync f lo ll
      | _ => .stop
  | .repairSync f lo ll => .call (.fsync f) fun
      | .ok => .unmarkB lo ll
      | _ => .stop
  | .unmarkB lo ll => .call (.unlink dirtyF) fun _ => .serve lo ll
  | .stop => .stop

/-- Mochi's store as a node: boot = recover, then serve. -/
def wal : Prog Batch Obs := ⟨Ctl, .bootO, walNext⟩

/-! ## The specification -/

/-- Mark the last issued batch acknowledged. -/
def markLast : List (Batch × Bool) → List (Batch × Bool)
  | [] => []
  | [(b, _)] => [(b, true)]
  | x :: l => x :: markLast l

/-- The batches issued in `h`, in order, with whether each was acknowledged. -/
def issued (h : List Obs) : List (Batch × Bool) :=
  h.foldl (fun l o => match o with
    | .begin b => l ++ [(b, false)]
    | .ack => markLast l
    | .recovered .. => l) []

/-- What recovery may return after the issued batches `iss`. -/
inductive Allowed : List (Batch × Bool) → List Bytes → List Bytes → Prop
  | nil : Allowed [] [] []
  | snoc {iss os rs} {b : Batch} {a : Bool} {q p : Nat} :
      Allowed iss os rs →
      q ≤ b.objs.length → p ≤ b.recs.length →
      (a = true → q = b.objs.length ∧ p = b.recs.length) →
      (0 < p → q = b.objs.length) →
      Allowed (iss ++ [(b, a)]) (os ++ b.objs.take q) (rs ++ b.recs.take p)

-- The theorems (`t10`, `recover_live`, `serve_live`) are stated and proved in
-- `Crash/Main.lean`.

end Mochi.Crash
