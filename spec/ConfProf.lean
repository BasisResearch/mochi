import Mochi.Impl.Agent.Cli

/-! Development profiler for `mochi conflicts` (not shipped; TCB.md, test drivers):
the parts of `Agent.items`, timed one by one on a store.
Usage: `confprof STORE-DIR [STOP]`: stops after phase STOP (peak memory of a prefix). -/

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def time {α} (n : String) (x : Unit → IO α) : IO α := do
  let t ← IO.monoMsNow
  let r ← x ()
  IO.println s!"{n}: {(← IO.monoMsNow) - t} ms"
  (← IO.getStdout).flush
  return r

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let stop := (args.getD 1 "99").toNat!
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← time "1 load" fun _ => do
    match FState.load o l with
    | .ok st => IO.println st.main.size; return st
    | .error e => throw (IO.userError e)
  if stop ≤ 1 then return
  let S ← time "2 storeOf" fun _ => do let S := storeOf st; IO.println S.length; return S
  if stop ≤ 2 then return
  let M := mainOf st
  let is ← time "3 replay" fun _ => do
    match replay S M with
    | .ok is => IO.println is.version; return is
    | .error _ => throw (IO.userError "replay refused")
  if stop ≤ 3 then return
  let fl ← time "4 flagged" fun _ => do let f := flagged is; IO.println f.length; return f
  if stop ≤ 4 then return
  let _ ← time "5 conflictFiles" fun _ => do let f := conflictFiles st; IO.println f.length; return f
  if stop ≤ 5 then return
  let _ ← time "6 conflictFilesLenient" fun _ => do let f := conflictFilesLenient st; IO.println f.length; return f
  if stop ≤ 6 then return
  let src := srcWith st S
  let _ ← time "7 treeConflicts" fun _ => do let f := (treeConflicts src.tree).eraseDups; IO.println f.length; return f
  if stop ≤ 7 then return
  let _ ← time "8 dropped" fun _ => do let f := dropped src; IO.println f.length; return f
  if stop ≤ 8 then return
  for (i, fs) in fl do
    let _ ← time s!"9 landingItem {i}" fun _ => do
      let r := landingItem st S M i fs; IO.println (r.map (·.isOpen)); return r
  if stop ≤ 9 then return
  let _ ← time "10 items" fun _ => do
    match items st with
    | .ok its => IO.println its.length
    | .error e => IO.println e
