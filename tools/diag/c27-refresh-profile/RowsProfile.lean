import Mochi.Hot.BootRowsB

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent

def profileTime {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let hold ← IO.mkRef (f ())
  let dt := (← IO.monoMsNow) - t
  return (← hold.get, dt)

def emit (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- Diagnostic decomposition of the actual cold flags loader. No workspace walk,
    synthetic flags, or change to the store. Each pure result crosses an IO ref. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: refresh_rows_profile STORE")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let ((frames, ending), frameMs) ← profileTime fun _ => readFramesB ob 0
  unless ending == ob.size do throw (IO.userError "object tail")
  let (os, objectsMs) ← profileTime fun _ => frames.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {}
  let some os := os | throw (IO.userError "collision")
  let ((rs, ok), recordsMs) ← profileTime fun _ => readRecords Codec.bytes lb.toList
  unless ok do throw (IO.userError "log tail")
  let some rs := rs | throw (IO.userError "records")
  emit s!"frames_ms={frameMs} objects_ms={objectsMs} records_ms={recordsMs}"
  let mut st : FState := { (default : FState) with objs := os }
  let mut a : HAcc := {}
  let mut rows : Array (ChangeId × List Flag) := #[]
  let mut replayMs := 0
  let mut decodeMs := 0
  let mut submitMs := 0
  let mut landMs := 0
  let mut indexMs := 0
  let mut staleMs := 0
  let mut cleanMs := 0
  let mut n := 0
  for r in rs do
    match r with
    | .submit h =>
      let (o, dt) ← profileTime fun _ => st.objs.getObj cobjC h
      decodeMs := decodeMs + dt
      let some o := o | throw (IO.userError "object")
      let (next, dt) ← profileTime fun _ => st.submit o
      submitMs := submitMs + dt
      let some next := next | throw (IO.userError "submit")
      st := {next with log := st.log ++ [r]}
    | .land i =>
      let (next, dt) ← profileTime fun _ => st.land i
      landMs := landMs + dt
      let some next := next | throw (IO.userError "land")
      st := {next with log := st.log ++ [r]}
    replayMs := decodeMs + submitMs + landMs
    if let .land i := r then
      let (index, dt) ← profileTime fun _ => a.catchUp st
      a := index
      indexMs := indexMs + dt
      let some cid := st.main[st.main.size - 1]? | throw (IO.userError "main")
      let some o := st.changes[cid]? | throw (IO.userError "change")
      let t := Mochi.Forge.Thin.expandT o
      let (stale, dt) ← profileTime fun _ => !(staleHT st a.L t).isEmpty
      staleMs := staleMs + dt
      let (conflicted, dt) ← profileTime fun _ => !((keys t).filter fun p => !headClean st p).isEmpty
      cleanMs := cleanMs + dt
      rows := rows ++ (rowOf i (flagList stale conflicted)).toArray
      n := n + 1
      if n % 100 == 0 then
        emit s!"n={n} replay_ms={replayMs} decode_ms={decodeMs} submit_ms={submitMs} land_ms={landMs} index_ms={indexMs} stale_ms={staleMs} clean_ms={cleanMs}"
  emit s!"landings={n} rows={rows.size} replay_ms={replayMs} decode_ms={decodeMs} submit_ms={submitMs} land_ms={landMs} index_ms={indexMs} stale_ms={staleMs} clean_ms={cleanMs}"
