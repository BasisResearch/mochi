import Mochi.Impl.Agent.Cli
import Mochi.Shell.Store
import Mochi.Forge.Thin

/-! Development profiler for `mochi land` (not shipped; TCB.md, test drivers):
the phases of `Agent.landWith`, timed one by one on a store and a workspace.
Usage: `landprof STORE-DIR WS-DIR` (the workspace is landed on the head). -/

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Resident and peak resident memory in MB (Linux `/proc`; empty elsewhere). -/
def memMB : IO String := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    let get (k : String) : String := ((s.splitOn "\n").find? (·.startsWith k)).map
      (fun l => s!"{((l.drop k.length).trim.takeWhile Char.isDigit).toNat! / 1024}") |>.getD "?"
    return s!" (rss {get "VmRSS:"} MB, peak {get "VmHWM:"} MB)"
  catch _ => return ""

def time {α} (n : String) (x : Unit → IO α) : IO α := do
  let t ← IO.monoMsNow
  let r ← x ()
  IO.println s!"{n}: {(← IO.monoMsNow) - t} ms{← memMB}"
  (← IO.getStdout).flush
  return r

/-- `landprof STORE WS on`: the phases of `landCheckedOn` (C27), memory after each;
`fast`: the same up to the landing, then the report from the loaded state (`reportDataOnF`). -/
def mainOn (dir ws : String) (fast : Bool := false) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let files ← time "walk" fun _ => walk ws []
  let st ← time "load" fun _ => do
    match FState.load o l with
    | .ok st => IO.println st.main.size; return st
    | .error e => throw (IO.userError e)
  let cid := st.nextChange
  let on := st.main.toList.getLast?
  let pr ← time "p4FilesOn" fun _ => do let r := p4FilesOn st files on; IO.println r.2.length; return r
  let a1 ← time "snapOn" fun _ => do let a := snapOn st pr.1 on "prof" "prof" []; IO.println (snapAppends a); return a
  let st1 ← time "afterOn a1" fun _ => do
    match afterOn st a1 with
    | some (.ok s) => IO.println s.storeOrder.size; return s
    | _ => throw (IO.userError "afterOn a1")
  let a2 ← time "mergeOn" fun _ => do let a := mergeOn st1 cid; IO.println a.length; return a
  let st2 ← time "afterOn sa" fun _ => do
    match afterOn st (a1 ++ a2) with
    | some (.ok s) => IO.println s.main.size; return s
    | _ => throw (IO.userError "afterOn sa")
  let c ← time "expand c" fun _ => do
    match st2.changes[cid]? with
    | some o => let c := expandF st2 o; IO.println c.edits.length; return c
    | none => throw (IO.userError "no change")
  if fast then
    let _ ← time "reportDataOnF" fun _ => do
      match reportDataOnF st2 cid with
      | .ok (_, _, r) => IO.println s!"flags {r.flags.length} stale {r.staleBy.length} conflicts {r.conflicts.length}"
      | .error e => IO.println e
    return
  let _ ← time "storeOfT" fun _ => do let S := Mochi.Forge.Thin.storeOfT st2; IO.println S.length; return ()
  let S ← time "storeOf" fun _ => do let S := storeOf st2; IO.println S.length; return S
  let _ ← time "landReport" fun _ => do
    match landReport S (mainOf st2).dropLast c with
    | .ok (_, r) => IO.println r.flags.length
    | .error _ => IO.println "refused"
  let _ ← time "landReplyOf" fun _ => do
    let acts := landReplyOf {} false "p" ws cid (fun _ _ _ _ => ([], [], exitOk)) [] false (reportDataOn st2 cid)
    IO.println acts.length

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let ws := args.getD 1 "ws"
  if args.getD 2 "" == "on" then mainOn dir ws; return
  if args.getD 2 "" == "fast" then mainOn dir ws true; return
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let files ← time "walk" fun _ => walk ws []
  let st0 ← time "load" fun _ => do
    match FState.load o l with
    | .ok st => IO.println st.main.size; return st
    | .error e => throw (IO.userError e)
  let cid := st0.nextChange
  let base := (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList
  let inp : Input := { files, base }
  let on := st0.main.toList.getLast?
  let acts ← time "landWith (whole)" fun _ => do
    let acts := landWith inp false "sync" o l ws "git-sync" "prof" [] on cid fun _ _ _ _ => ([], [], exitOk)
    IO.println acts.length; return acts
  let x ← time "  appendedTo objects" fun _ => do let x := appendedTo objFile acts; IO.println x.length; return x
  let y ← time "  appendedTo log" fun _ => do let y := appendedTo logFile acts; IO.println y.length; return y
  let _ ← time "  p4Files" fun _ => do IO.println (p4Files o l inp.files on).2.isEmpty; return ()
  let xs ← time "  readLog x" fun _ => do let r := readLog x; IO.println r.length; return r
  let ys ← time "  readLog y" fun _ => do let r := readLog y; IO.println r.length; return r
  let st2 ← time "  extend" fun _ => do
    match st0.extend xs ys with
    | .ok s => IO.println s.main.size; return s
    | .error e => throw (IO.userError e)
  let _ ← time "  priorLanding" fun _ => do
    IO.println (priorLanding st2 "git-sync" "prof" (.change 6) inp.files); return ()
  let _ ← time "landChecked (whole)" fun _ => do
    let acts := landChecked inp false "sync" o l st0 ws "git-sync" "prof" [] (.change 6) on cid fun _ _ _ _ => ([], [], exitOk)
    IO.println acts.length; return ()
  let _ ← time "runA land (whole)" fun _ => do
    match parseA ["land", "--agent", "git-sync", "--intent", "prof", "sync"] with
    | some cmd => IO.println (runA cmd inp o l).length
    | none => IO.println "parse failed"
    return ()
  let _ ← time "p4Files (base = last main change)" fun _ => do
    let r := p4Files o l files st0.main.toList.getLast?
    IO.println s!"{r.1.length} files, {r.2.length} dropped"; return ()
  let sa ← time "landStore" fun _ => do
    let sa := landStore o l files ws "git-sync" "prof" [] none cid
    IO.println (snapAppends (sa.take 3)); return sa
  let d2 := (⟨o, l⟩ : Disk).performAll sa
  -- C18 `landChecked`: the store after the landing by `load_append`, and the retry key
  let x ← time "appendedTo objects" fun _ => do let x := appendedTo objFile sa; IO.println x.length; return x
  let y ← time "appendedTo log" fun _ => do let y := appendedTo logFile sa; IO.println y.length; return y
  let (xs, ys) ← time "readLog x, y" fun _ => do
    let xs := readLog x; let ys := readLog y; IO.println s!"{xs.length} {ys.length}"; return (xs, ys)
  let st2 ← time "extend" fun _ => do
    match st0.extend xs ys with
    | .ok s => IO.println s.main.size; return s
    | .error e => throw (IO.userError e)
  let _ ← time "viewFiles" fun _ => do
    IO.println ((viewFiles (st2.changeView cid)).map (·.length)); return ()
  let _ ← time "mkWorkspace files" fun _ => do IO.println (mkWorkspace files).length; return ()
  let _ ← time "priorLanding" fun _ => do
    IO.println (priorLanding st2 "git-sync" "prof" (.head st0.frontier) files); return ()
  let stA ← match FState.load d2.objs d2.log with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let SA ← time "storeOf" fun _ => do
    let S := storeOf stA
    IO.println s!"past total {(S.flatMap (·.edits)).foldl (fun n e => n + (match e with | ⟨_ :: _, o⟩ => (o : Mochi.Lines.Op).past.length | _ => 0)) 0}"
    return S
  let MA := mainOf stA
  let mut m : RMap := ∅
  for c in SA do
    let ks ← time s!"  keys {c.id}" fun _ => do let k := keys c; IO.println s!"{k.length} keys, {c.edits.length} edits"; return k
    let _ ← time s!"  opsAt {c.id}" fun _ => do
      let n := ks.foldl (fun n p => n + (c.opsAt p).length) 0; IO.println n; return n
    m ← time s!"  addC {c.id}" fun _ => do
      let m' := addC m c; IO.println m'.size; return m'
    let _ ← time s!"  rankedRun {c.id}" fun _ => do
      let n := ks.foldl (fun n p => match p with | [] => n | _ => if rankedRun (get m p).asLines then n + 1 else n) 0
      IO.println n; return n
    let _ ← time s!"  cleanAt {c.id}" fun _ => do
      let n := ks.foldl (fun n p => if cleanAt m p then n + 1 else n) 0
      IO.println n; return n
    (← IO.getStdout).flush
  let _ ← time "replay" fun _ => do
    match replay SA MA.dropLast with
    | .ok s => IO.println s.version
    | .error _ => IO.println "err"
  let (st, c, r) ← time "reportData" fun _ => do
    match reportData d2.objs d2.log cid with
    | .ok x => IO.println x.2.2.flags.length; return x
    | .error e => throw (IO.userError e)
  let S := storeOf st
  IO.println s!"edits {c.edits.length}, touched {(touched c).length}, store {S.length}"
  let src ← time "fastSource" fun _ => do
    let s := Mochi.Search.fastSource st (st.changeView c.id)
    IO.println s.decls.length; return s
  let t ← time "touched" fun _ => do let t := touched c; IO.println t.length; return t
  let ix ← time "Index.build" fun _ => do
    let ix := Mochi.Search.Index.build src; IO.println ix.fwd.size; return ix
  let ds := src.decls
  let written ← time "written" fun _ => do
    let w := (List.range ds.length).filter fun i => ((ds[i]?).map fun d => d.ids.any (· ∈ t)).getD false
    IO.println w.length; return w
  let used ← time "used" fun _ => do
    let u := (written.flatMap ix.uses).eraseDups.filter (· ∉ written)
    IO.println u.length; return u
  let _ ← time "spans(written, first 20)" fun _ => do
    let r := let sp := spanWith (spanTab st S c); (written.take 20).filterMap fun i => ds[i]?.map fun d => (sp d.path d.ids).length
    IO.println r; return r
  let sp := spanWith (spanTab st S c)
  let rs ← time "declReads" fun _ => do
    let rs := declReads src c sp
    IO.println rs.length; return rs
  let M' := (mainOf st).dropLast
  let _ ← time "declFlags" fun _ => do
    let f := (declFlags S M' c (rs.map (·.1))).toOption.getD []
    IO.println f.length; return f
  let _ ← time "declWitnesses" fun _ => do
    let w := declWitnesses S M' c rs
    IO.println w.length; return w
  let _ ← time "landEvents" fun _ => do
    let e := landEvents 0 "ws" (srcOfF st) S c r
    IO.println e.length; return e
