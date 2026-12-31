import Mochi.Disk.TabCrash
import Mochi.Disk.DepsTab
import Mochi.Shell.Store

/-!
# C27 S1 M7: the per-landing table writer and its recovery (shell)

The I/O that keeps the per-change tables (index, spans, dependencies) next to
the store, following `TabCrash`'s protocol, through the shell's existing calls
(`writePath`, `fsyncPath`, `truncatePath`, `c/mochi_fs.c`; no new C):

* `appendCells`: per landing, append the new cells at the end (`O_APPEND`),
  `fsync`, then write the header (magic and new count) at offset 0, `fsync`.
  These are `AllowedP`'s calls (an append of the right bytes, a header write
  keeping the magic) on a coherent file, so `pinv_step` / `pinv_crash` keep the
  file a prefix of the right cells whatever each call returns and whenever a
  crash comes. On any failure it returns `false` and the caller stops writing
  that file and rebuilds it (`replaceTable`: new file, `fsync`, rename, `fsync`
  of the directory), as the invariant requires after a failed `fsync`.
* `recoverTable`: under the store lock before any mapping, keep the whole rows
  present, truncate, write the header, `fsync`: by `recover_good` the table of
  the first rows. `recoverAll` then makes the three tables agree (the rows
  whose dependencies are all present) and the caller appends the rest from the
  log (`ixWith_extend`: the extension equals the rebuild).

Unverified shell, like `Mochi/Shell/Store.lean` (`docs/TCB.md`); the protocol it
follows is the one proved in `TabCrash.lean`, and `mmapcheck writer` drives it
on the stores with crashes injected (truncation at random bytes, a scrambled
count) and compares the files with the tables rebuilt from scratch.
-/

namespace Mochi.Disk

open Mochi.Impl

/-- A table header. -/
def hdrB (mg n : Nat) : ByteArray := (u64s mg ++ u64s n).toByteArray

/-- Cells as bytes. -/
def cellsB (cs : List Nat) : ByteArray := (bodyT cs).toByteArray

/-- **Per landing**: the file holds exactly the header and `old` cells; append
`cs`, `fsync`, write the header with the new count, `fsync`. `false` on any
failure: the caller must not write this file again, and rebuilds it. -/
def appendCells (path : String) (mg old : Nat) (cs : List Nat) : IO Bool := do
  if cs.isEmpty then return true
  if (← writePath path (cellsB cs) 1) != 0 then return false
  if !(← fsyncPath path) then return false
  if (← writePath path (hdrB mg (old + cs.length)) 0) != 0 then return false
  fsyncPath path

/-- A whole table written to a new file and renamed over `path`. -/
def replaceTable (path : String) (b : ByteArray) : IO Bool := do
  let tmp := path ++ ".tmp"
  if (← writePath tmp b 2) != 0 then return false
  if !(← fsyncPath tmp) then return false
  try Mochi.Shell.Fs.rename tmp path catch _ => return false
  fsyncPath ((System.FilePath.mk path).parent.getD ".").toString

/-- **Recovery** of one table with rows of `w` cells: its magic and the cells
kept (whole rows present), the file cut to them with its header rewritten; `none`
if it has no header (rebuild). -/
def recoverTable (path : String) (w : Nat) (keep : Nat → Nat := id) : IO (Option (Nat × Nat)) := do
  let b ← readArr path
  if b.size < 16 then return none
  let mg := rdU64 b 0
  if mg != tabMagic && mg != tabMagicS then return none
  let n := keep ((b.size - 16) / 8 / w * w)
  if !(← truncatePath path (16 + 8 * n).toUInt64) then return none
  if (← writePath path (hdrB mg n) 0) != 0 then return none
  if !(← fsyncPath path) then return none
  return some (mg, n)

/-- The three per-change tables of a store, in `dir`. -/
structure IxTabs where
  dir : String
  /-- rows in each, the cells of the dependency table, the last id, ids increasing -/
  rows : Nat
  depCells : Nat
  lastId : Nat
  sorted : Bool

def IxTabs.ix (t : IxTabs) : String := t.dir ++ "/changes"
def IxTabs.span (t : IxTabs) : String := t.dir ++ "/spans"
def IxTabs.deps (t : IxTabs) : String := t.dir ++ "/deps"

/-- Build the tables from scratch (each by `replaceTable`). -/
def buildTabs (dir : String) (ix : List (ChangeId × Nat × Nat)) (L : List (ChangeId × List ChangeId)) :
    IO (Option IxTabs) := do
  Mochi.Shell.Fs.createDirAll dir
  let t : IxTabs := ⟨dir, ix.length, (flatDeps L).length, (ix.getLast?.map (·.1)).getD 0, strictIdsB ix⟩
  if !(← replaceTable t.deps (encTM tabMagic (flatDeps L))) then return none
  if !(← replaceTable t.span (encIx (spanRows 0 L))) then return none
  if !(← replaceTable t.ix (encIx ix)) then return none
  return some t

/-- **Per landing**: the new changes' index entries and dependency lists, in store
order. Dependencies first, then spans, then the index, so a row of the index has
its span and the span its dependencies. `none` if a write failed or the ids stop
increasing under the sorted magic (the caller rebuilds). -/
def extendTabs (t : IxTabs) (ix : List (ChangeId × Nat × Nat)) (L : List (ChangeId × List ChangeId)) :
    IO (Option IxTabs) := do
  let ids := ix.map (·.1)
  let stillSorted := t.sorted && strictIdsB ix && (t.rows == 0 || ids.head?.all (· > t.lastId))
  if t.sorted && !stillSorted then return none
  let mg := if t.sorted then tabMagicS else tabMagic
  let dcs := flatDeps L
  if !(← appendCells t.deps tabMagic t.depCells dcs) then return none
  if !(← appendCells t.span mg (3 * t.rows) (ixCells (spanRows t.depCells L))) then return none
  if !(← appendCells t.ix mg (3 * t.rows) (ixCells ix)) then return none
  return some { t with rows := t.rows + ix.length, depCells := t.depCells + dcs.length,
                       lastId := (ids.getLast?).getD t.lastId }

/-- **Recovery of the three tables**: each cut to its whole rows, then all to the
rows present in all three whose dependencies are present. `none`: rebuild. -/
def recoverTabs (dir : String) : IO (Option IxTabs) := do
  let t0 : IxTabs := ⟨dir, 0, 0, 0, true⟩
  let some (mi, ci) ← recoverTable t0.ix 3 | return none
  let some (ms, cs) ← recoverTable t0.span 3 | return none
  let some (_, cd) ← recoverTable t0.deps 1 | return none
  if mi != ms then return none
  let sp ← readArr t0.span
  -- rows whose dependencies end within the dependency cells present
  let mut r := min (ci / 3) (cs / 3)
  while r > 0 && rdU64 sp (16 + 8 * (3 * (r - 1) + 1)) + rdU64 sp (16 + 8 * (3 * (r - 1) + 2)) > cd do
    r := r - 1
  let need := if r == 0 then 0 else rdU64 sp (16 + 8 * (3 * (r - 1) + 1)) + rdU64 sp (16 + 8 * (3 * (r - 1) + 2))
  let some _ ← recoverTable t0.ix 3 (fun _ => 3 * r) | return none
  let some _ ← recoverTable t0.span 3 (fun _ => 3 * r) | return none
  let some _ ← recoverTable t0.deps 1 (fun _ => need) | return none
  let ixb ← readArr t0.ix
  let last := if r == 0 then 0 else rdU64 ixb (16 + 8 * (3 * (r - 1)))
  return some ⟨dir, r, need, last, mi == tabMagicS⟩

end Mochi.Disk
