import Mochi.Git.Export

/-!
# Profiling `mogi export` (development only, not shipped)

`exportprof` (run in a Mochi store): times each phase of `mogi export`'s pure
work -- reading the bytes, `FState.load`, the head's checkout (`exportFiles`),
the mode table (`modeTable`, which loads the store a SECOND time), asking
that function for every exported path, and building the `git fast-import`
stream. Nothing is written and no git is run, so it is safe on a copy of a
live store. Reads only (TCB.md, test drivers).
-/

open Mochi.Git Mochi.Impl Mochi.Impl.Cli

/-- Read a file's bytes; an absent file reads as empty. -/
def readStoreBytes (p : System.FilePath) : IO (List UInt8) := do
  if ← p.pathExists then return (← IO.FS.readBinFile p).toList else return []

@[noinline] def timed {α : Type} (x : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let t ← IO.monoNanosNow
  let r := x ()
  let n := force r
  if n == 123456789 then IO.print ""
  pure (r, (← IO.monoNanosNow) - t)

def ms (n : Nat) : String := s!"{n / 1000000} ms"

/-- Print and flush: a phase line must appear while the next phase is still running. -/
def say (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush

def main (_args : List String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let objs ← readStoreBytes objFile
  let log ← readStoreBytes logFile
  say s!"read       {ms ((← IO.monoNanosNow) - t0)}  (objects {objs.length} B, log {log.length} B)"
  let (stE, tload) ← timed (fun _ => Mochi.Impl.Fast.FState.load objs log) fun r =>
    match r with | .ok st => st.nextChange | .error _ => 0
  say s!"load       {ms tload}"
  let .ok st := stE | do say "load failed"; return 1
  let (WE, tfiles) ← timed (fun _ => Export.exportFiles objs log) fun r =>
    match r with | .ok W => W.length | .error _ => 0
  say s!"exportFiles {ms tfiles}   (load + headView.checkout)"
  let .ok W := WE | do say "exportFiles failed"; return 1
  say s!"  files {W.length}, bytes {W.foldl (fun n x => n + x.2.length) 0}"
  let (tbl, ttbl) ← timed (fun _ => Export.modeTable objs log) (·.length)
  say s!"modeTable  {ms ttbl}   (load again + liveFiles + modeOf per file, {tbl.length} paths)"
  let (mode, tmode) ← timed (fun _ => Export.exportModes tbl) fun f => (f ["x"]).length
  say s!"exportModes {ms tmode}   (the closure over that table)"
  let (_, t5) ← timed (fun _ => (W.take 5).map fun (p, _) => mode p) fun l =>
    l.foldl (fun n b => n + b.length) 0
  say s!"  asking it for the FIRST 5 paths: {ms t5}"
  let (_, task) ← timed (fun _ => W.map fun (p, _) => mode p) fun l =>
    l.foldl (fun n b => n + b.length) 0
  say s!"  asking it for all {W.length} paths: {ms task}"
  let (stream, tstream) ← timed (fun _ => Export.fastImport W mode "mochi-export" 0 "m") (·.length)
  say s!"fastImport {ms tstream}   (stream {stream.length} B as a byte list)"
  let (ba, tba) ← timed (fun _ => stream.toByteArray) (·.size)
  say s!"toByteArray {ms tba}  ({ba.size} B)"
  say s!"total pure {ms ((← IO.monoNanosNow) - t0)}  (head change {st.nextChange - 1})"
  pure 0
