import Mochi.Impl.Fast.LoadB

open Mochi Mochi.Impl Mochi.Impl.Fast

def timedKeys {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let r ← IO.mkRef (f ())
  return (← r.get, (← IO.monoMsNow) - t)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: snapshot_keys_profile STORE")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let .ok st := FState.loadB ob lb | throw (IO.userError "load")
  let mut oldMs := 0
  let mut newMs := 0
  let mut cases := 0
  let mut mismatches := 0
  for i in st.main do
    let some c := st.changes[i]? | throw (IO.userError "missing change")
    if c.deps.length != 1 then
      let keys := c.deps.flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++ st.writesOf i
      let (old, a) ← timedKeys fun _ => keys.eraseDups
      let (new, b) ← timedKeys fun _ => FState.dedupT keys ∅
      if old != new then mismatches := mismatches + 1
      oldMs := oldMs + a
      newMs := newMs + b
      cases := cases + 1
      if a > 100 then
        IO.println s!"change={i} deps={c.deps.length} keys={keys.length} distinct={old.length} old_ms={a} new_ms={b}"
        (← IO.getStdout).flush
  IO.println s!"cases={cases} old_ms={oldMs} new_ms={newMs} mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "snapshot keys differ")
