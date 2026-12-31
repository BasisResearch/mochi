import Mochi.Shell.Retry
import Mochi.Impl.ReadCapture

/-!
# The read-set capture hook (trusted shell; docs/TCB.md, docs/linux.md)

With `MOCHI_READS_LOG` set to the log of a running `tools/linux/mochi-reads ROOT`:

* `registerPid` (first thing in every `mochi` process) appends the process's pid to
  `$MOCHI_READS_LOG.mochi-pids`, so `mochi`'s own reads (a snapshot opens every
  file) are not counted as the agent's.
* `capturedReads root` creates a barrier file `root/.mochi-barrier-<pid>-<ns>`,
  waits until the capture has logged its open (fanotify delivers events in
  order, so every earlier open is logged by then), reads the workspace's start
  mark `root/.mochi/start`, and returns `ReadCapture.sliceReadSet` of the log and
  the barrier's name. `mochi land` calls it with the workspace root, and records
  the barrier as the next start mark if it lands (`Agent.landWith`).

Unset `MOCHI_READS_LOG`: `capturedReads` returns `none` (no capture).
The only logic here is the wait; which lines count (after the start mark,
before the barrier, not by `mochi`) is the proved `ReadCapture.sliceReadSet`
(`mem_sliceReadSet`).
-/

namespace ReadHook

def logPath : IO (Option String) := IO.getEnv "MOCHI_READS_LOG"

def pidsPath (log : String) : String := log ++ ".mochi-pids"

def registerPid : IO Unit := do
  if let some log ← logPath then
    let h ← IO.FS.Handle.mk (pidsPath log) .append
    h.putStrLn (toString (← IO.Process.getPID))
    h.flush

/-- The read set of the workspace at `root` since its start mark, and the
barrier's workspace-relative name. -/
def capturedReads (root : String) : IO (Option (List Mochi.Path × String)) := do
  let some log ← logPath | return none
  let root := (← IO.FS.realPath root).toString
  let name := s!".mochi-barrier-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  let barrier := s!"{root}/{name}"
  Mochi.Shell.Fs.writeFile barrier ""
  let mut text := ""
  let mut seen := false
  for _ in [0:1000] do
    text ← Mochi.Shell.Fs.readFile log
    if (text.splitOn barrier).length > 1 then
      seen := true
      break
    IO.sleep 10
  Mochi.Shell.Fs.removeFile barrier
  unless seen do
    throw <| IO.userError s!"read capture: {log} never logged the barrier (is mochi-reads running on a root containing {root}?)"
  -- read after the barrier is logged, so this open is after it
  let start := ((← (do Mochi.Shell.Fs.readFile s!"{root}/.mochi/start") <|> pure "").trimAscii).toString
  let pids := ((← (do Mochi.Shell.Fs.readFile (pidsPath log)) <|> pure "").splitOn "\n").filterMap String.toNat?
  return some (Mochi.Impl.ReadCapture.sliceReadSet root pids (if start.isEmpty then none else some start) name text,
    name)

end ReadHook
