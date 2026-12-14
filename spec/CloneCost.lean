import Mochi.Remote.PullHash

/-! Diagnostic only: force every phase through observed lengths, ids and errors.
No lazy result is timed before it is consumed. Not part of either executable. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot

def phase {α : Type} (name : String) (f : Unit → IO α) : IO α := do
  IO.println s!"START {name}"; (← IO.getStdout).flush
  let t ← IO.monoMsNow
  let x ← f ()
  IO.println s!"PHASE {name} {(← IO.monoMsNow)-t} ms"; (← IO.getStdout).flush
  return x

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let frames ← phase "object frames/checksums" fun _ => do
    let (fs, e) := readFramesB ob 0
    unless e == ob.size do throw (IO.userError "torn objects")
    IO.println s!"frames={fs.length} bytes={fs.foldl (fun n b => n+b.size) 0}"
    return fs
  let os ← phase "object hashes/association index" fun _ => do
    let some os := frames.foldlM (fun s b => (FObjs.putB b s).map (·.2)) ({} : FObjs)
      | throw (IO.userError "hash collision")
    IO.println s!"indexed={os.objs.length}"
    return os
  let rs ← phase "log frames/decode" fun _ => do
    let (some rs, true) := readRecords Codec.bytes lb.toList
      | throw (IO.userError "invalid log")
    IO.println s!"records={rs.length}"
    return rs
  let _ ← phase "decode submitted objects only" fun _ => do
    let mut count := 0
    let mut edits := 0
    let mut texts := 0
    for r in rs do
      if let .submit h := r then
        let some o := getObjB os h | throw (IO.userError "missing object")
        count := count + 1
        edits := edits + o.edits.length
        texts := texts + o.texts.length
    IO.println s!"changes={count} edits={edits} texts={texts}"
  let _ ← phase "small replay (including decode)" fun _ => do
    let small ← IO.ofExcept (rs.foldlM (sstep os) ({} : Small))
    IO.println s!"main={small.main.size} stored={small.storeOrder.size} nextId={small.nextId} nextChange={small.nextChange}"
  let hash ← phase "shared hash builder" fun _ => do
    let some hash := buildObjectsHash frames | throw (IO.userError "hash collision")
    IO.println s!"indexed={hash.objs.length}"
    return hash
  let _ ← phase "hash-indexed small replay" fun _ => do
    let small ← IO.ofExcept (rs.foldlM (hashStep (objectHashCache hash.objs)) ({} : Small))
    IO.println s!"main={small.main.size} stored={small.storeOrder.size} nextId={small.nextId} nextChange={small.nextChange}"
  let fast ← phase "scalar SHA/shared hash builder" fun _ => do
    let some hash := Sha256R.build frames | throw (IO.userError "hash collision")
    IO.println s!"indexed={hash.objs.length}"
    return hash
  unless fast.objs.length == os.objs.length do throw (IO.userError "object count mismatch")
  for (key, bytes) in fast.objs do
    unless os.get key == some bytes do throw (IO.userError "object hash mismatch")
  IO.println "object hashes: mismatches 0"
