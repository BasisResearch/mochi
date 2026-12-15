import Mochi.Remote.PullClientB
import Mochi.Disk.Mmap
import Mochi.Shell.Store

/-!
# C27-R-pull-race: what a `mochi` process left behind

Every write command validates its batch before the append -- `pullApply` loads
the whole appended store, `landChecked` extends the state with its own actions
-- but nothing checked afterwards that the bytes in the files are the bytes that
were validated. Two `mochi pull`s whose lock file had been removed appended the
same records to one clone and left it unloadable ("duplicate change 1175"), and
nothing noticed until the next boot.

These are the shell's checks after an append, in the order a command should run
them:

* `storeSizes`: the two files' lengths before the append.
* `appendedIs`: the tail of each file, from those lengths, is exactly the
  batch's frames (`Impl.Log.frames`, which is what the WAL appends). Bounded:
  it maps the files and compares only the tail, so the cost is the batch's size
  and not the store's.
* `loadsOrRollback`: the expensive one, for when `appendedIs` says the files
  hold something else. The store is loaded (`bootScan`, through
  `PullClientB.checkLoad`); if it loads, the command keeps what it wrote and
  says what it saw; if it does not, both files are truncated back to the
  lengths they had before the append -- the state that did load, since the
  command booted from it -- and the command refuses with a message naming the
  cause. A `mochi` process never leaves a store that does not load.

The remaining obligation, which no theorem here can discharge, is in
`docs/TCB.md`: that the bytes appended are the batch the planner validated, and
that the append happens under the store lock.
-/

namespace Mochi.Shell

open Mochi Mochi.Impl Mochi.Impl.Cli

/-- The lengths of `.mochi/objects` and `.mochi/log`, 0 for a file that is not
there (a store being created). -/
def storeSizes : IO (Nat × Nat) := do
  let size (p : String) : IO Nat := do
    try return (← (p : System.FilePath).metadata).byteSize.toNat catch _ => return 0
  return (← size objFile, ← size logFile)

/-- Is the tail of `p` from `start` exactly `want`, and nothing after it? -/
def tailIs (p : String) (start : Nat) (want : Bytes) : IO Bool := do
  try
    let m ← Mochi.Disk.Mmap.open p
    if m.size != start + want.length then return false
    return (m.slice start want.length).toList == want
  catch _ => return false

/-- **The files hold exactly the batch that was appended to them.** -/
def appendedIs (objSize logSize : Nat) (b : Mochi.Crash.Batch) : IO Bool := do
  let o ← tailIs objFile objSize (frames b.objs)
  if !o then return false
  tailIs logFile logSize (frames b.recs)

/-- The store as the next boot will read it. -/
def storeLoads : IO (Except String Unit) := do
  try
    let ob ← retryIntr (IO.FS.readBinFile objFile)
    let lb ← retryIntr (IO.FS.readBinFile logFile)
    return Mochi.Remote.PullClientB.checkLoad ob lb
  catch e => return .error s!"the store could not be read: {e}"

/-- Truncate both files back to the lengths the store had before this command's
append -- the state that did load, since the command booted from it -- and say
so. Always `false`: the command refuses. -/
def rollbackTo (objSize logSize : Nat) (why what : String) : IO Bool := do
  let t1 ← truncatePath objFile objSize.toUInt64
  let t2 ← truncatePath logFile logSize.toUInt64
  let s1 ← fsyncPath objFile
  let s2 ← fsyncPath logFile
  if t1 && t2 && s1 && s2 then
    (← IO.getStderr).putStr
      (s!"error: this store would not load after {what} ({why}), so it was rolled back to the " ++
       s!"{objSize} and {logSize} bytes it held before; nothing was changed. Another mochi process " ++
       "was probably writing to it at the same time: never delete .mochi/lock while a mochi command " ++
       "is running, and run this command again once the other one has finished.\n")
  else
    (← IO.getStderr).putStr
      (s!"error: this store does not load after {what} ({why}) and could not be rolled back to " ++
       s!"{objSize} and {logSize} bytes. Run `mochi recover`, or clone again.\n")
  return false

/-- **Never leave a store that does not load**, for a command that appended
without the shell holding its batch (the recovery path). -/
def appendedLoads (objSize logSize : Nat) (what : String) : IO Bool := do
  match ← storeLoads with
  | .ok _ => return true
  | .error e => rollbackTo objSize logSize e what

/-- **Never leave a store that does not load**, for a command whose batch the
shell holds and whose files hold something else: if the store loads, keep what
was written and say what was seen; if it does not, roll back and refuse. -/
def loadsOrRollback (objSize logSize : Nat) (what : String) : IO Bool := do
  match ← storeLoads with
  | .ok _ =>
    (← IO.getStderr).putStr
      (s!"warning: the store's files hold something other than {what}, so another process wrote to " ++
       "this store at the same time; the store still loads, so nothing was rolled back\n")
    return true
  | .error e => rollbackTo objSize logSize e what

end Mochi.Shell
