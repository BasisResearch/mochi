import Mochi.Impl.ReadCapture

/-!
# The read-set capture hook (trusted shell; docs/TCB.md, docs/linux.md)

With `MOCHI_READS_LOG` set to the log of a running `tools/linux/mochi-reads ROOT`:

* `registerPid` (first thing in every `mochi` process) appends the process's pid to
  `$MOCHI_READS_LOG.mochi-pids`, so `mochi`'s own reads (a snapshot opens every
  file) are not counted as the agent's.
* `capturedReads root` creates a barrier file `root/.mochi-barrier-<pid>-<ns>`,
  waits until the capture has logged its open (fanotify delivers events in
  order, so every earlier open is logged by then), and returns
  `ReadCapture.readSet` of the log up to it: the files under `root` opened by
  any non-`mochi` process. `mochi land` calls it with the workspace root.

Unset `MOCHI_READS_LOG`: `capturedReads` returns `none` (no capture).
The only logic here is the wait; the read set is computed by the proved
`ReadCapture.readSet`.
-/

namespace ReadHook

def logPath : IO (Option String) := IO.getEnv "MOCHI_READS_LOG"

def pidsPath (log : String) : String := log ++ ".mochi-pids"

def registerPid : IO Unit := do
  if let some log ← logPath then
    let h ← IO.FS.Handle.mk (pidsPath log) .append
    h.putStrLn (toString (← IO.Process.getPID))
    h.flush

def capturedReads (root : String) : IO (Option (List Mochi.Path)) := do
  let some log ← logPath | return none
  let root := (← IO.FS.realPath root).toString
  let barrier := s!"{root}/.mochi-barrier-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.writeFile barrier ""
  let mut text := ""
  let mut seen := false
  for _ in [0:1000] do
    text ← IO.FS.readFile log
    if (text.splitOn barrier).length > 1 then
      seen := true
      break
    IO.sleep 10
  IO.FS.removeFile barrier
  unless seen do
    throw <| IO.userError s!"read capture: {log} never logged the barrier (is mochi-reads running on a root containing {root}?)"
  let before := (text.splitOn barrier).headD ""
  let pids := ((← (do IO.FS.readFile (pidsPath log)) <|> pure "").splitOn "\n").filterMap String.toNat?
  return some (Mochi.Impl.ReadCapture.readSet root pids before)

end ReadHook
