import Mochi.Swap.Node
import Mochi.Crash.Wal

/-!
# Mochi's store with recovery by directory swap, for ext4 and macOS

The store is `.mochi` with the two append-only files `objects` and `log` and the
marker `dirty`, as in `Mochi.Crash.Wal`; serving is the same. Recovery no longer
rewrites files inside `.mochi`. It builds a fresh store directory and renames it
into place, so it needs nothing from a failed `fsyncparent`: on macOS a failed
`fsyncparent` may drop the parent's pending operations (`FS.lean`).

**Boot program** (`wal`).

* *Boot.* Read `.mochi`'s two files and its marker. If the marker is absent and
  both files exist with no torn tail, the store is clean: report it (the fast
  path). Otherwise the slow path.
* *Source.* List the parent. The source is `.mochi` if it exists (and its
  generation is the index recorded in its `complete`, 0 if none); else the
  highest `.mochi-s<k>` holding `complete` (a failed read stops); else the
  highest `.mochi-o<k>`; else nothing (empty files). `.mochi` is missing only
  after a crash between the swap's two renames, and then the staging directory
  holds `complete`. The `o<k>` case is not needed for safety (the checker's
  variant `refuse-old` stops there and passes); it makes recovery finish from
  any state (`recover_live`).
* *Stage.* With `n` one more than every index in the listing and than the
  generation, `mkdir s<n>`; create `dirty`, `objects`, `log` in it; write the
  source's valid frames to both files and `fsync` them; create `complete` and
  write `n` into it; `fsync` `s<n>`.
* *Swap.* If `.mochi` exists, rename it to `o<n>`; rename `s<n>` to `.mochi`;
  `fsync` the parent. Each rename refuses an existing target.
* *Finish.* Remove `dirty` from `.mochi` (it keeps `complete`, so the next
  recovery knows its generation), then every other `s<k>`/`o<k>`: `complete`
  first, then its other files, then `rmdir` (results ignored; nothing is synced,
  a leftover is removed by a later recovery), and report.

**Why the generation.** On macOS a failed `fsyncparent` can leave a name durable
that the cache no longer has (a staging directory whose rename into place was
dropped). Indices taken from the listing alone can then restart below it, and a
later swap cut between its renames leaves that stale directory as the highest
complete one: an acknowledged batch is lost (`tools/crash_swap_replay.py`,
variant `cache-index`; 4 crashes, 1 fault, 2 batches). The generation only grows
along the cache's history, and after a power loss the cache is the disk, so
every durable staging index is below the next one.
* *Serve.* As `Mochi.Crash.Wal`, inside `.mochi`.

Every step that fails stops the process; the next process recovers.

**T10** (`t10`, `t10_stable`, `Main.lean`) is stated as in `Mochi.Crash.Main`,
for both platforms.

Checked by brute force in `tools/crash_swap_check.py`: exhaustively, variants
`fixed-names` and `early-cleanup` violate T10 or liveness; by random walks,
also `no-complete` and `lowest-staging`. The directed replay
`tools/crash_swap_replay.py` shows variant `cache-index` violating T10 on macOS.
-/

namespace Mochi.Swap

open Mochi.Crash (Bytes Name Batch Obs Allowed issued valid objF logF dirtyF)
open Mochi.Impl (frames readFrames Codec)

def doneF : Name := "complete"

/-- The files recovery removes from a leftover store directory, in order. -/
def leftFiles : List Name := [doneF, dirtyF, objF, logF]

def stgIdx (l : List DName) : List Nat := l.filterMap fun | .stg k => some k | _ => none
def oldIdx (l : List DName) : List Nat := l.filterMap fun | .old k => some k | _ => none

/-- The largest element, if any. -/
def top? (ks : List Nat) : Option Nat := ks.foldr (fun a m => some (max a (m.getD a))) none

/-- The new staging index: one more than every index in the listing and than
the store's generation `g` (the index recorded in `.mochi`'s `complete`). -/
def fresh (l : List DName) (g : Nat) : Nat := 1 + (stgIdx l ++ oldIdx l).foldr max g

/-- The generation recorded in a `complete` file (0 if unreadable). -/
def genOf (b : Bytes) : Nat :=
  match Codec.decNat b with
  | some (n, _) => n
  | none => 0

/-- What recovery removes after the swap: every staging and retired directory
of the listing, and the store it retired. -/
def leftovers (l : List DName) (g : Nat) : List DName :=
  l.filter (· ≠ .store) ++ (if DName.store ∈ l then [.old (fresh l g)] else [])

inductive Ctl where
  -- boot: read `.mochi`'s files and marker
  | bootO
  | bootL (co : Option Bytes)
  | bootD (co cl : Option Bytes)
  | fastRec (co cl : Bytes)
  -- the slow path: list, find the source, read it
  | list
  | findS (k : Nat) (l : List DName)
  | readGen (l : List DName)
  | readSO (src : DName) (l : List DName) (g : Nat)
  | readSL (src : DName) (l : List DName) (g : Nat) (co : Bytes)
  -- stage `s<fresh l>`
  | mkS (l : List DName) (g : Nat) (co cl : Bytes)
  | crD (l : List DName) (g : Nat) (co cl : Bytes)
  | crO (l : List DName) (g : Nat) (co cl : Bytes)
  | crL (l : List DName) (g : Nat) (co cl : Bytes)
  | wrO (l : List DName) (g : Nat) (co cl : Bytes)
  | syO (l : List DName) (g : Nat) (co cl : Bytes)
  | wrL (l : List DName) (g : Nat) (co cl : Bytes)
  | syL (l : List DName) (g : Nat) (co cl : Bytes)
  | crC (l : List DName) (g : Nat) (co cl : Bytes)
  | wrC (l : List DName) (g : Nat) (co cl : Bytes)
  | syS (l : List DName) (g : Nat) (co cl : Bytes)
  -- swap
  | mvM (l : List DName) (g : Nat) (co cl : Bytes)
  | mvS (l : List DName) (g : Nat) (co cl : Bytes)
  | syP (l : List DName) (g : Nat) (co cl : Bytes)
  -- finish
  | unD (l : List DName) (g : Nat) (co cl : Bytes)
  | clean (todo : List DName) (fs : List Name) (co cl : Bytes)
  | recovered (co cl : Bytes)
  -- serving, as `Mochi.Crash.Ctl`
  | serve (lo ll : Nat)
  | begin (lo ll : Nat) (b : Batch)
  | markB (lo ll : Nat) (b : Batch)
  | appendO (lo ll : Nat) (b : Batch)
  | syncO (lo ll : Nat) (b : Batch)
  | appendL (lo ll : Nat) (b : Batch)
  | syncL (lo ll : Nat) (b : Batch)
  | ack (lo ll : Nat) (b : Batch)
  | repairTrunc (f : Name) (n lo ll : Nat)
  | repairSync (f : Name) (lo ll : Nat)
  | unmarkB (lo ll : Nat)
  | stop

/-- The fast path's test: no marker, both files present with no torn tail. -/
def fastOK : Option Bytes → Option Bytes → Ret → Option (Bytes × Bytes)
  | some co, some cl, .enoent => if valid co = co ∧ valid cl = cl then some (co, cl) else none
  | _, _, _ => none

/-- Look for the source below staging index `k`: the highest complete `s<j>`,
`j < k`, else the highest `o<j>`, else nothing. -/
def findFrom (l : List DName) (k : Nat) : Ctl :=
  match top? ((stgIdx l).filter (· < k)) with
  | some j => .findS j l
  | none => match top? (oldIdx l) with
    | some j => .readSO (.old j) l 0
    | none => .mkS l 0 [] []

/-- Remove the next leftover file, or the next leftover directory, or report. -/
def cleanNext (todo : List DName) (fs : List Name) (co cl : Bytes) : Ctl :=
  match todo with
  | [] => .recovered co cl
  | _ => .clean todo fs co cl

def walNext : Ctl → Act Batch Obs Ctl
  | .bootO => .call (.read .store objF) fun
      | .data b => .bootL (some b)
      | _ => .bootL none
  | .bootL co => .call (.read .store logF) fun
      | .data b => .bootD co (some b)
      | _ => .bootD co none
  | .bootD co cl => .call (.read .store dirtyF) fun r =>
      match fastOK co cl r with
      | some (co, cl) => .fastRec co cl
      | none => .list
  | .fastRec co cl =>
      .emit (.recovered (readFrames co).1 (readFrames cl).1) (.serve co.length cl.length)
  | .list => .call .list fun
      | .names l => if DName.store ∈ l then .readGen l else findFrom l (fresh l 0)
      | _ => .stop
  | .readGen l => .call (.read .store doneF) fun
      | .data b => .readSO .store l (genOf b)
      | .enoent => .readSO .store l 0
      | _ => .stop
  | .findS k l => .call (.read (.stg k) doneF) fun
      | .data _ => .readSO (.stg k) l 0
      | .enoent => findFrom l k
      | _ => .stop
  | .readSO src l g => .call (.read src objF) fun
      | .data b => .readSL src l g b
      | .enoent => .readSL src l g []
      | _ => .stop
  | .readSL src l g co => .call (.read src logF) fun
      | .data b => .mkS l g co b
      | .enoent => .mkS l g co []
      | _ => .stop
  | .mkS l g co cl => .call (.mkdir (.stg (fresh l g))) fun
      | .ok => .crD l g co cl
      | _ => .stop
  | .crD l g co cl => .call (.create (.stg (fresh l g)) dirtyF) fun
      | .ok => .crO l g co cl
      | _ => .stop
  | .crO l g co cl => .call (.create (.stg (fresh l g)) objF) fun
      | .ok => .crL l g co cl
      | _ => .stop
  | .crL l g co cl => .call (.create (.stg (fresh l g)) logF) fun
      | .ok => .wrO l g co cl
      | _ => .stop
  | .wrO l g co cl => .call (.write (.stg (fresh l g)) objF 0 (valid co)) fun
      | .wrote _ => .syO l g co cl
      | _ => .stop
  | .syO l g co cl => .call (.fsync (.stg (fresh l g)) objF) fun
      | .ok => .wrL l g co cl
      | _ => .stop
  | .wrL l g co cl => .call (.write (.stg (fresh l g)) logF 0 (valid cl)) fun
      | .wrote _ => .syL l g co cl
      | _ => .stop
  | .syL l g co cl => .call (.fsync (.stg (fresh l g)) logF) fun
      | .ok => .crC l g co cl
      | _ => .stop
  | .crC l g co cl => .call (.create (.stg (fresh l g)) doneF) fun
      | .ok => .wrC l g co cl
      | _ => .stop
  | .wrC l g co cl => .call (.write (.stg (fresh l g)) doneF 0 (Codec.encNat (fresh l g))) fun
      | .wrote _ => .syS l g co cl
      | _ => .stop
  | .syS l g co cl => .call (.fsyncdir (.stg (fresh l g))) fun
      | .ok => if DName.store ∈ l then .mvM l g co cl else .mvS l g co cl
      | _ => .stop
  | .mvM l g co cl => .call (.renamedir .store (.old (fresh l g))) fun
      | .ok => .mvS l g co cl
      | _ => .stop
  | .mvS l g co cl => .call (.renamedir (.stg (fresh l g)) .store) fun
      | .ok => .syP l g co cl
      | _ => .stop
  | .syP l g co cl => .call .fsyncparent fun
      | .ok => .unD l g co cl
      | _ => .stop
  | .unD l g co cl => .call (.unlink .store dirtyF) fun _ => cleanNext (leftovers l g) leftFiles co cl
  | .clean (d :: todo) (f :: fs) co cl => .call (.unlink d f) fun _ => cleanNext (d :: todo) fs co cl
  | .clean (d :: todo) [] co cl => .call (.rmdir d) fun _ => cleanNext todo leftFiles co cl
  | .clean [] _ _ _ => .stop
  | .recovered co cl =>
      .emit (.recovered (readFrames co).1 (readFrames cl).1) (.serve (valid co).length (valid cl).length)
  | .serve lo ll => .recv fun b => .begin lo ll b
  | .begin lo ll b => .emit (.begin b) (.markB lo ll b)
  | .markB lo ll b => .call (.create .store dirtyF) fun
      | .ok | .eexist => .appendO lo ll b
      | _ => .stop
  | .appendO lo ll b => .call (.append .store objF (frames b.objs)) fun
      | .wrote _ => .syncO lo ll b
      | _ => .repairTrunc objF lo lo ll
  | .syncO lo ll b => .call (.fsync .store objF) fun
      | .ok => .appendL (lo + (frames b.objs).length) ll b
      | _ => .repairTrunc objF lo lo ll
  | .appendL lo ll b => .call (.append .store logF (frames b.recs)) fun
      | .wrote _ => .syncL lo ll b
      | _ => .repairTrunc logF ll lo ll
  | .syncL lo ll b => .call (.fsync .store logF) fun
      | .ok => .ack lo ll b
      | _ => .repairTrunc logF ll lo ll
  | .ack lo ll b => .emit .ack (.unmarkB lo (ll + (frames b.recs).length))
  | .repairTrunc f n lo ll => .call (.trunc .store f n) fun
      | .ok => .repairSync f lo ll
      | _ => .stop
  | .repairSync f lo ll => .call (.fsync .store f) fun
      | .ok => .unmarkB lo ll
      | _ => .stop
  | .unmarkB lo ll => .call (.unlink .store dirtyF) fun _ => .serve lo ll
  | .stop => .stop

/-- Mochi's store as a node: boot = recover, then serve. -/
def wal : Prog Batch Obs := ⟨Ctl, .bootO, walNext⟩

end Mochi.Swap
