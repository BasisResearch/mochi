import Mochi.Hot.BootTreeCache

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent

def profileTime {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let hold ← IO.mkRef (f ())
  let dt := (← IO.monoMsNow) - t
  return (← hold.get, dt)

def emit (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

/-- Diagnostic decomposition of the certified cold flags loader (SnapsHave threaded). No workspace walk,
    synthetic flags, or change to the store. Each pure result crosses an IO ref. -/
def rss : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  return String.intercalate " " ((s.splitOn "\n").filter fun x => x.startsWith "VmRSS:" || x.startsWith "VmHWM:")

def submitCertified (st : {s : FState // s.SnapsHave}) (o : CObj) :
    Option {s : FState // s.SnapsHave} :=
  match h : st.val.submit o with
  | none => none
  | some next => some ⟨next, FState.snapsHave_submit st.property h⟩

def landCertified (st : {s : FState // s.SnapsHave}) (i : ChangeId) :
    Option {s : FState // s.SnapsHave} :=
  match h : st.val.landShared i st.property with
  | none => none
  | some next => some ⟨next, FState.snapsHave_land st.property ((FState.landShared_eq ..) ▸ h)⟩

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: refresh_rows_profile STORE")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let ((frames, ending), frameMs) ← profileTime fun _ => readFramesB ob 0
  unless ending == ob.size do throw (IO.userError "object tail")
  let (os, objectsMs) ← profileTime fun _ => buildObjectsHash frames
  let some os := os | throw (IO.userError "collision")
  let ((rs, ok), recordsMs) ← profileTime fun _ => readRecords Codec.bytes lb.toList
  unless ok do throw (IO.userError "log tail")
  let some rs := rs | throw (IO.userError "records")
  emit s!"frames_ms={frameMs} objects_ms={objectsMs} records_ms={recordsMs}"
  let (cache, cacheMs) ← profileTime fun _ => objectHashCache os.objs
  emit s!"cache_ms={cacheMs}"
  let mut certified : {s : FState // s.SnapsHave} := ⟨{ (default : FState) with objs := os }, FState.snapsHave_default os⟩
  let mut a : HAcc := {}
  let mut rows : Array (ChangeId × List Flag) := #[]
  let mut replayMs := 0
  let mut decodeMs := 0
  let mut submitMs := 0
  let mut landMs := 0
  let mut indexMs := 0
  let mut staleMs := 0
  let mut cleanMs := 0
  let mut places : Mochi.Impl.TreeK.PlaceCache := {}
  let mut treeMs := 0
  let mut lineMs := 0
  let mut treeN := 0
  let mut lineN := 0
  let mut slow : List (Nat × Nat × Nat × Nat × Nat) := []
  let mut n := 0
  for r in rs do
    match r with
    | .submit h =>
      let (o, dt) ← profileTime fun _ => cache[h]?.bind cobjB.decode
      decodeMs := decodeMs + dt
      let some o := o | throw (IO.userError "object")
      let (next, dt) ← profileTime fun _ => submitCertified certified o
      submitMs := submitMs + dt
      let some next := next | throw (IO.userError "submit")
      certified := ⟨{next.val with log := certified.val.log ++ [r]}, next.property⟩
    | .land i =>
      let (next, dt) ← profileTime fun _ => landCertified certified i
      landMs := landMs + dt
      let some next := next | throw (IO.userError "land")
      certified := ⟨{next.val with log := certified.val.log ++ [r]}, next.property⟩
    let st := certified.val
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
      let mut bad := false
      let mut cleanDt := 0
      for p in keys t do
        let (clean, dt) ← if p.isEmpty then do
          let ((tree, next), dt) ← profileTime fun _ =>
            Mochi.Impl.TreeK.flattenCached ⟨(st.head.get []).treeOps.toList⟩ places
          places := next
          pure (tree.isSome, dt)
        else profileTime fun _ => headClean st p
        if p.isEmpty then
          treeMs := treeMs + dt
          treeN := treeN + 1
        else
          lineMs := lineMs + dt
          lineN := lineN + 1
        cleanDt := cleanDt + dt
        bad := bad || !clean
      let conflicted := bad
      cleanMs := cleanMs + cleanDt
      slow := (cleanDt + dt, i, dt, cleanDt, (keys t).length) :: slow
      rows := rows ++ (rowOf i (flagList stale conflicted)).toArray
      n := n + 1
      if n % 100 == 0 then
        emit s!"n={n} replay_ms={replayMs} decode_ms={decodeMs} submit_ms={submitMs} land_ms={landMs} index_ms={indexMs} stale_ms={staleMs} clean_ms={cleanMs} {← rss}"
  emit s!"landings={n} rows={rows.size} replay_ms={replayMs} decode_ms={decodeMs} submit_ms={submitMs} land_ms={landMs} index_ms={indexMs} stale_ms={staleMs} clean_ms={cleanMs} {← rss}"

  emit s!"tree_ms={treeMs} tree_checks={treeN} line_ms={lineMs} line_checks={lineN}"
  for x in (slow.mergeSort (fun a b => a.1 > b.1)).take 20 do emit s!"slow={x}"
