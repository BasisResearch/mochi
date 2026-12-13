import Mochi.Hot.ItemsC
import Mochi.Hot.RefreshH
import Mochi.Hot.Flags
import Mochi.Forge.LogF
import Mochi.Impl.Fast.LoadB

/-! `itemsprof STORE`: the terms of `itemsC` timed on the loaded state.

C27-R-itemscost. P4 measured `itemsC rows st` at 26,487 ms on a production copy
at head -- the largest single term of a refresh's post-landing report, whose
other terms total about 6 s -- and that only ~1.6 s of it depends on `rows`
(`notes-planner.md`). This times the row-independent work term by term, so the
dominant one is known rather than guessed.

Every term is forced before the clock is read. P4's warning applies: do not use
`landprof refresh` for this, because it reaches the post-landing state through a
`walk` of the workspace that the daemon never does (22 minutes and 35 GB on
1,254 files). This driver only loads the store and times pure terms on it.

Usage: `itemsprof STORE` (a directory with `.mochi/objects` and `.mochi/log`).
-/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Thin Mochi.Forge.Repo

namespace ItemsProf

def rssKB : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith "VmRSS:" then
      return ((line.drop 6).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

/-- Time `f`. The value goes through an `IO.Ref`, because a pure `let` is
floated to its use site by the compiler and then every term reads 0 ms. -/
def timed (label : String) (f : Unit → Nat) : IO Nat := do
  let r ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  r.set (f ())
  let t1 ← IO.monoMsNow
  let n ← r.get
  IO.println s!"{label.pushn ' ' (36 - min 36 label.length)} {t1 - t0} ms   (n={n}, rss={← rssKB} kB)"
  (← IO.getStdout).flush
  return t1 - t0

def run (dir : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let t0 ← IO.monoMsNow
  let .ok st := FState.loadB ob lb | throw (IO.userError "store load failed")
  IO.println s!"loaded {st.storeOrder.size} changes, main {st.main.size}, in {(← IO.monoMsNow) - t0} ms ({← rssKB} kB)"
  (← IO.getStdout).flush
  -- the thin store and the source every slow term is built on
  let S := storeOfT st
  let _ ← timed "storeOfT st (spine)" fun _ => S.length
  let _ ← timed "storeOfT st (writes+reads forced)" fun _ =>
    S.foldl (fun a c => a + c.writes.length + c.reads.length) 0
  let src := srcWith st S
  let _ ← timed "srcWith st S" fun _ => src.store.length + src.main.length
  let _ ← timed "Repo.files src" fun _ => ((Repo.files src).map (·.length)).getD 0
  let _ ← timed "conflictFilesOn src" fun _ => (conflictFilesOn src).length
  let _ ← timed "conflictFilesLenientOn src" fun _ => (conflictFilesLenientOn src).length
  let _ ← timed "treeConflicts src.tree" fun _ => (treeConflicts src.tree).eraseDups.length
  let _ ← timed "droppedH src" fun _ => (droppedH src).length
  -- the hot forms of the same questions, for comparison
  let h := LogF.srcH st
  let _ ← timed "LogF.srcH st" fun _ => h.main.length
  let _ ← timed "Repo.files (srcH st)" fun _ => ((Repo.files h).map (·.length)).getD 0
  let _ ← timed "conflictFilesH st" fun _ => (conflictFilesH st).length
  let _ ← timed "conflictFilesLenientH st" fun _ => (conflictFilesLenientH st).length
  let _ ← timed "treeConflicts (srcH st).tree" fun _ => (treeConflicts h.tree).eraseDups.length
  let _ ← timed "droppedH (srcH st)" fun _ => (droppedH h).length
  -- the rows the daemon keeps, then the whole thing
  -- the daemon keeps the flags table, so `flagTab` is not part of a request;
  -- rows here are every change on main flagged both ways, an upper bound on
  -- the per-row work, so `itemsC` is timed on more rows than production has.
  let rows : List (ChangeId × List Flag) := (mainOf st).map fun i => (i, [.stale, .conflicted])
  let _ ← timed "Repo.conflicts src (the shared pass)" fun _ => (Repo.conflicts src).length
  let _ ← timed "itemsC rows st" fun _ =>
    match itemsC rows st with
    | .ok is => is.foldl (fun a it => a + it.text.length + it.id.length) 0
    | .error _ => 0
  IO.println s!"rows {rows.length}; peak {← rssKB} kB"
  return 0

end ItemsProf

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => ItemsProf.run dir
  | _ => IO.eprintln "usage: itemsprof STORE"; return 1
