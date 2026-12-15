import Mochi.Hot.BootFlatLinks

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-! Diagnose the exact submit guard without reconstructing any line graph.
Only changes.contains and nextId are read by docSubmitOK. Mirror those two
submit projections, retaining dummy values instead of decoded changes. -/
def main (args : List String) : IO UInt32 := do
  let [store] := args | throw (IO.userError "usage: health STORE")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let (frames,endPos) := readFramesB ob 0
  unless endPos == ob.size do throw (IO.userError "torn object tail")
  let some os := buildObjectsHash frames | throw (IO.userError "object hash collision")
  let (some rs,true) := readRecords Codec.bytes lb.toList | throw (IO.userError "invalid log")
  let cache := objectHashCache os.objs
  let mut st : FState := {}
  let mut tested := 0
  let mut failed := 0
  let mut edits := 0
  for r in rs do
    match r with
    | .land _ => pure ()
    | .submit h =>
      let some o := cache[h]?.bind cobjB.decode | throw (IO.userError "missing object")
      let pass := docSubmitOK st o
      tested := tested+1
      edits := edits+o.edits.length
      unless pass do
        failed := failed+1
        if failed ≤ 8 then
          let old := (o.edits.filter fun e => e.id < st.nextId).map CEdit.id
          let deps := o.deps.filter fun d => !st.changes.contains d
          IO.println s!"refused change={o.id} bound={st.nextId} edits={o.edits.length} old_ids={old.take 8} missing_deps={deps.take 8}"
      st := {st with
        changes := st.changes.insert o.id default
        nextId := ((FState.idsOf o).foldl max (st.nextId-1))+1}
  IO.println s!"submits={tested} edits={edits} refused={failed} healthy={failed == 0}"
  return 0
