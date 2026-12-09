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

/-- What a loaded state holds, counted (`confprof STORE stats`). -/
def stats (st : FState) : IO Unit := do
  let n := st.changes.size
  IO.println s!"changes {n}, main {st.main.size}, storeOrder {st.storeOrder.size}"
  IO.println s!"objs {st.objs.objs.length}, object bytes {st.objs.objs.foldl (fun a p => a + p.2.size) 0}, hash bytes {st.objs.objs.foldl (fun a p => a + p.1.length) 0}"
  IO.println s!"compact edits {st.changes.fold (fun a _ o => a + o.edits.length) 0}, change texts {st.changes.fold (fun a _ o => a + o.texts.length) 0}"
  IO.println s!"env ops {st.env.ops.size}, anc sets {st.env.anc.size}, anc elements {st.env.anc.fold (fun a _ s => a + s.size) 0}"
  IO.println s!"treeOps arrays {st.treeOps.size}, elements {st.treeOps.fold (fun a _ v => a + v.size) 0}"
  IO.println s!"treeIds lists {st.treeIds.size}, elements {st.treeIds.fold (fun a _ v => a + v.length) 0}"
  IO.println s!"lineOps {st.lineOps.size}, keys {st.lineOps.fold (fun a _ v => a + v.length) 0}, ids {st.lineOps.fold (fun a _ v => a + v.foldl (fun b p => b + p.2.length) 0) 0}"
  IO.println s!"snaps {st.snaps.size}, entries {st.snaps.fold (fun a _ m => a + m.size) 0}"
  let treeEls := st.snaps.fold (fun a _ m => a + m.fold (fun b _ r => match r with
    | .tree ops has => b + ops.size + has.size | .lines _ => b) 0) 0
  IO.println s!"snaps: tree ops + has elements (if unshared) {treeEls}"
  IO.println s!"head entries {st.head.size}, texts {st.texts.size}, text bytes {st.texts.fold (fun a _ b => a + b.size) 0}"
  -- C27: the hot state's size: main's graggle per file (ops incl. deleted lines)
  let sizes := st.head.fold (fun acc p r => match r with
    | .lines s => (s.opsRev.length, s.verts.size, s.dead.size, p) :: acc
    | .tree .. => acc) []
  let tot := sizes.foldl (fun a x => a + x.1) 0
  let verts := sizes.foldl (fun a x => a + x.2.1) 0
  let top := (sizes.toArray.qsort (fun a b => a.1 > b.1)).toList.take 5
  IO.println s!"head files {sizes.length}, graggle ops {tot}, lines incl. deleted {verts}"
  for (n, v, d, p) in top do
    IO.println s!"  largest: {"/".intercalate p} ops {n} lines {v} dead edges {d}"
  let liveTexts := st.head.fold (fun a _ r => match r with | .lines s => a + s.verts.size | _ => a) 0
  IO.println s!"(lines incl. deleted, all files) {liveTexts}"
  let (live, bad, liveBytes) := st.head.fold (fun (a, b, c) _ r => match r with
    | .lines s => match FL.flatten st.env s with
      | some ls => (a + ls.length, b, c + ls.foldl (fun x i => x + ((st.texts.get? i).map (·.size)).getD 0) 0)
      | none => (a, b + 1, c)
    | _ => (a, b, c)) (0, 0, 0)
  IO.println s!"live lines {live} ({liveBytes} bytes), files not clean {bad}"

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  if args.getD 1 "" == "stats" then
    let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
    let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
    match FState.load o l with
    | .ok st => stats st
    | .error e => IO.println e
    return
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
