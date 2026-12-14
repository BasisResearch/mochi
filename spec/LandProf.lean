import Mochi.Impl.Agent.Cli
import Mochi.Shell.Store
import Mochi.Forge.Thin
import Mochi.Hot.Report
import Mochi.Hot.ReplyHot
import Mochi.Hot.ReplyOwn
import Mochi.Hot.ThunkedK
import Mochi.Hot.ThunkedI
import Mochi.Hot.Gate
import Mochi.Hot.BootRows
import Mochi.Hot.RefreshR

/-! Development profiler for `mochi land` (not shipped; TCB.md, test drivers):
the phases of `Agent.landWith`, timed one by one on a store and a workspace.
Usage: `landprof STORE-DIR WS-DIR` (the workspace is landed on the head). -/

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Resident and peak resident memory in MB (Linux `/proc`; empty elsewhere). -/
def memMB : IO String := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    let get (k : String) : String := ((s.splitOn "\n").find? (·.startsWith k)).map
      (fun l => s!"{((l.drop k.length).trimAscii.toString.takeWhile Char.isDigit).toNat! / 1024}") |>.getD "?"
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
    let T ← time "fast: storeOfT" fun _ => do let T := Mochi.Forge.Thin.storeOfT st2; IO.println T.length; return T
    let _ ← time "fast: staleByF" fun _ => do
      IO.println (staleByF T (mainOf st2).dropLast (Mochi.Forge.Thin.thin c)).length
    let (ix, mpos, spos) ← time "E1: build writers/positions index (load time)" fun _ => do
      let ix : Std.HashMap Mochi.Path (List Mochi.ChangeId) := st2.storeOrder.foldr (fun i m =>
        match st2.changes[i]? with
        | some o => ((Mochi.Forge.Thin.expandT o).writes.eraseDups).foldl (fun m p => m.insert p (i :: m.getD p [])) m
        | none => m) {}
      let mpos : Std.HashMap Mochi.ChangeId Nat := (st2.main.toList.zipIdx).foldl (fun m (x, i) => m.insert x i) {}
      let spos : Std.HashMap Mochi.ChangeId Nat := (st2.storeOrder.toList.zipIdx).foldl (fun m (x, i) => m.insert x i) {}
      IO.println s!"index keys {ix.size}, pairs {ix.fold (fun a _ l => a + l.length) 0}"
      return (ix, mpos, spos)
    let n := st2.main.size - 1
    let _ ← time "E1: staleByH (per landing)" fun _ => do
      let r := staleByH (fun i => st2.changes[i]?.map Mochi.Forge.Thin.expandT) (fun p => ix.getD p [])
        (fun i => mpos.get? i) (fun i => spos.getD i 0) (n - 0) (Mochi.Forge.Thin.thin c)
      IO.println s!"witnesses {r.length}"
    let _ ← time "fast: keys + headClean" fun _ => do
      let ks := keys c
      IO.println s!"{ks.length} keys {(ks.filter fun p => !headClean st2 p).length} unclean; {ks.map fun p => (st2.head.get p).asLines.opsRev.length}"
    let X ← time "E1: HotIx.build (load time)" fun _ => do
      let X := HotIx.build st2
      IO.println s!"linear positions {(X.lin.toList.filter id).length} of {X.lin.size}; base deps {c.deps}"
      return X
    let _ ← time "E1: reportDataOnH (per landing)" fun _ => do
      match reportDataOnH st2 X cid with
      | .ok (_, _, r) => IO.println s!"flags {r.flags.length} stale {r.staleBy.length} conflicts {r.conflicts.length}"
      | .error e => IO.println e
    let _ ← time "reportDataOnF" fun _ => do
      match reportDataOnF st2 cid with
      | .ok (_, _, r) => IO.println s!"flags {r.flags.length} stale {r.staleBy.length} conflicts {r.conflicts.length}"
      | .error e => IO.println e
    -- E4: the reply's pieces, with the report from reportDataOnH
    let (c, r) ← match reportDataOnH st2 X cid with
      | .ok (_, c, r) => pure (c, r)
      | .error e => throw (IO.userError e)
    let S ← time "E4: storeOfT (thin store)" fun _ => do let S := Mochi.Forge.Thin.storeOfT st2; IO.println S.length; return S
    let src ← time "E4: srcWith" fun _ => do let s := srcWith st2 S; IO.println s.store.length; return s
    let rs : List (Nat × String) := []
    let M' := (mainOf st2).filter (· != c.id)
    let ok ← time "E4: ordOK (load time)" fun _ => do let b := ordOK st2; IO.println b; return b
    let P ← time "E4: pastQ (one pass)" fun _ => do
      let q := pastQ st2 ok c.id; let P := inPastQ st2 c.id q; IO.println ((S.filter fun d => P d.id).length); return P
    let _ ← time "E4: declWitnessesH" fun _ => do IO.println (declWitnessesH S (inMainBut st2 c.id) c P rs).length
    let _ ← time "E4: treeConflicts" fun _ => do IO.println (treeConflicts src.tree).length
    let _ ← time "E4: reportHunks" fun _ => do let (a, b) := reportHunks st2 src c r; IO.println (a.length, b.length)
    let _ ← time "E4: reportLines + landEvents" fun _ => do
      IO.println ((reportLines src S r).length + (landEvents 0 "p" src S c r).length)
    let sp ← time "E4: spanTabH" fun _ => do let t := spanTabH st2 S c P; IO.println t.length; return t
    let _ ← time "E4: declReads" fun _ => do
      let rs := declReads (Mochi.Search.fastSource st2 (st2.changeView c.id)) c (spanWith sp); IO.println rs.length; return rs
    let _ ← time "E4: writtenInodesH" fun _ => do IO.println (writtenInodesH src).length
    let _ ← time "E4: droppedOn (own inodes)" fun _ => do IO.println (droppedOn src (ownInode c)).length
    let _ ← time "E4: landReplyOfO (whole reply, own-file check)" fun _ => do
      let acts := landReplyOfO {} false "p" ws cid (fun _ _ _ _ => ([], [], exitOk)) [] false (reportDataOnH st2 X cid)
      IO.println acts.length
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

/-- `landprof STORE WS refresh`: the terms of a hot single-head `refresh`
(`Hot.refreshOnFIK`), timed one by one, to find which of them costs the 766-902 s
production sees. Every term here is read off that function in order. -/
def mainRefresh (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let files ← time "walk (the workspace's files)" fun _ => do
    let f ← walk ws []; IO.println s!"{f.length} files"; return f
  let st ← time "load (the daemon pays this once at boot, not per request)" fun _ => do
    match FState.load o l with
    | .ok st => IO.println s!"main {st.main.size}"; return st
    | .error e => throw (IO.userError e)
  let base := (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  IO.println s!"base change {n}, head {h}, frontier {st.frontier.length}"
  -- the two `undecided` calls at the top of refreshOnFIK, before any branch
  let vn ← time "st.changeView n" fun _ => do let v := st.changeView n; IO.println (v.get treePath).treeOps.size; return v
  let vh ← time "st.changeView h" fun _ => do let v := st.changeView h; IO.println (v.get treePath).treeOps.size; return v
  let us ← time "undecided st (some n)" fun _ => do let u := undecided st (some n) []; IO.println u.length; return u
  let uh ← time "undecided st (some h)" fun _ => do let u := undecided st (some h) []; IO.println u.length; return u
  IO.println s!"us {us.length} uh {uh.length} -> {if us.isEmpty && uh.isEmpty then "the landStore branch" else "the sync/refuse branch"}"
  -- the view materialisations
  let _ ← time "viewFilesAny st (changeView n)" fun _ => do
    let w := viewFilesAny st vn; IO.println s!"{w.length} files, {w.foldl (fun a (_, b) => a + b.length) 0} bytes"
  let W ← time "viewFilesAny st (changeView h)" fun _ => do
    let w := viewFilesAny st vh; IO.println s!"{w.length} files"; return w
  let _ ← time "mkWorkspace (the workspace's own files)" fun _ => do
    IO.println (mkWorkspace (files.filter fun (p, _) => !p.contains ".mochi")).length
  let _ ← time "changedPaths (base view -> head view)" fun _ => do
    IO.println (changedPaths vn vh).length
  let _ ← time "syncActs (workspace vs head view)" fun _ => do
    IO.println (syncActs (wsDir ws) files W).length
  -- the landStore branch, taken when nothing is undecided: this is what the slow
  -- refreshes run, and `undecided`/`viewFilesAny` above are not in it
  let cid := st.nextChange
  let sa ← time "landStoreOnK (the synthetic refresh landing)" fun _ => do
    let a := landStoreOnK (Thunk.pure o) (Thunk.pure l) st files (wsDir ws) (wsId ws) "refresh" [] (some n) cid
    IO.println s!"{a.length} actions, appends {snapAppends (a.take 3)}"; return a
  let _ ← time "reportAfterK hotRep (the report on it)" fun _ => do
    match reportAfterK hotRep (Thunk.pure o) (Thunk.pure l) st sa cid with
    | .ok (_, _, r) => IO.println s!"flags {r.flags.length} stale {r.staleBy.length} conflicts {r.conflicts.length}"
    | .error e => IO.println s!"error {e}"
  return


/-- `landprof STORE WS refreshopen`: the terms of `Agent.refreshOnFIKRows`, the
single-head refresh the daemon actually plans (`runAOnGRR` -> `refreshActsOnRK`,
csimp'd to `refreshActsOnRKOpen`), timed one by one in the order the function
binds them, with the real flags table from `loadRows`. The load and the table are
the daemon's boot cost, not the request's, and are printed apart. -/
def mainRefreshOpen (dir ws : String) : IO Unit := do
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let o := ob.toList
  let l := lb.toList
  let files ← time "walk (the workspace's files) [not the request]" fun _ => do
    let f ← walk ws []; IO.println s!"{f.length} files"; return f
  let (st, rows) ← time "loadRows (the daemon's boot, NOT the request)" fun _ => do
    match loadRows o l with
    | .ok (st, rows) => IO.println s!"main {st.main.size}, rows {rows.length}"; return (st, rows)
    | .error e => throw (IO.userError e)
  let readOpt : String → IO Bytes := fun p => do
    try return (← IO.FS.readBinFile p).toList catch _ => return []
  let base ← readOpt (ws ++ "/.mochi/base")
  let reads ← readOpt (ws ++ "/.mochi/reads")
  let inp : Input :=
    { files := files.filter (fun (p, _) => !p.contains ".mochi"), base := base, reads := reads,
      imports := (← readOpt (ws ++ "/.mochi/imports")), wsFacts := (← readOpt (ws ++ "/.mochi/facts")),
      pinned := (← readOpt (dir ++ "/.mochi/pinned")), facts := (← readOpt (dir ++ "/.mochi/facts")),
      now := 1765000000 }
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  IO.println s!"base change {n}, head {h}, frontier {st.frontier.length}, reads {(parseReads reads).length}"
  if st.frontier.length != 1 then
    IO.println "NOTE: several heads, so the daemon would take refreshMergeOnRK, not this branch"
  let dirw := wsDir ws
  let cid := st.nextChange
  -- the terms, in the order refreshOnFIKRows binds them
  let nc ← time "nc := fileCache (st.changeView n)" fun _ => do
    let c := fileCache (st.changeView n); IO.println s!"{c.paths.get.length} paths"; return c
  let hc ← time "hc := fileCache (st.changeView h)" fun _ => do
    let c := fileCache (st.changeView h); IO.println s!"{c.paths.get.length} paths"; return c
  let us ← time "us := undecided st (some n)" fun _ => do
    let u := undecided st (some n) []; IO.println s!"{u.length}"; return u
  let uh ← time "uh := undecided st (some h)" fun _ => do
    let u := undecided st (some h) []; IO.println s!"{u.length}"; return u
  if !us.isEmpty || !uh.isEmpty then
    IO.println "NOTE: something is undecided, so the daemon takes the sync/refuse branch"
  let sa ← time "sa := landStoreOnK (the synthetic refresh landing)" fun _ => do
    let a := landStoreOnK (Thunk.pure o) (Thunk.pure l) st inp.files dirw (wsId ws) "refresh" [] (some n) cid
    IO.println s!"{a.length} actions, appends {snapAppends (a.take 3)}"; return a
  let st2 ← time "reportAfterK hotRep (the report)" fun _ => do
    match reportAfterK hotRep (Thunk.pure o) (Thunk.pure l) st sa cid with
    | .ok (st2, c, r) =>
      IO.println s!"flags {r.flags.length} stale {r.staleBy.length} conflicts {r.conflicts.length}"
      return some (st2, c, r)
    | .error e => IO.println s!"error {e}"; return none
  match st2 with
  | none => IO.println "the report failed; the remaining terms are not reached"
  | some (st2, _c, r) =>
    if !r.conflicts.isEmpty then
      IO.println "NOTE: the refresh conflicts, so the remaining terms are the conflict reply's"
    let W ← time "W := viewFilesAny st2 st2.headView" fun _ => do
      let w := viewFilesAny st2 st2.headView
      IO.println s!"{w.length} files, {w.foldl (fun a (_, b) => a + b.length) 0} bytes"; return w
    let _ ← time "hconf := headConflictPaths st2" fun _ => do
      IO.println s!"{(headConflictPaths st2).length}"
    let _ ← time "moved := reads whose cache entry changed" fun _ => do
      IO.println s!"{((parseReads reads).filter fun p => nc.lookup p != hc.lookup p).length}"
    let src ← time "src := LogF.srcH st" fun _ => do
      let s := Mochi.Forge.LogF.srcH st; IO.println s!"{s.tree.length} tree ops"; return s
    let fo ← time "fo := Repo.files src" fun _ => do
      let f := Mochi.Forge.Repo.files src; IO.println s!"{(f.map (·.length)).getD 0} files"; return f
    let based ← time "based := the base change's reads mapped to paths (keyPathV)" fun _ => do
      let b := ((changeOf st n).map fun c0 =>
        if c0.info.agent == wsId ws then c0.reads.filterMap fun k => keyPathV src fo k else []).getD []
      IO.println s!"{b.length} paths"; return b
    let ch ← time "ch := changedCaches nc hc" fun _ => do
      let c := changedCaches nc hc; IO.println s!"{c.length} changed"; return c
    let shown ← time "shown := ch.filter (. in based)" fun _ => do
      let s := ch.filter (· ∈ based); IO.println s!"{s.length}"; return s
    let _ ← time "others := ch.filter (. not in based)" fun _ => do
      IO.println s!"{(ch.filter (· ∉ based)).length}"
    let _ ← time "hs := Report.hunks over the shown paths" fun _ => do
      IO.println s!"{(shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))).length}"
    let _ ← time "opn := openOfRows rows st" fun _ => do
      IO.println s!"{(openOfRows rows st (wsId ws)).length}"
    let _ ← time "syncActs dir inp.files W (reusing the W above, as the function does)" fun _ => do
      IO.println s!"{(syncActs dirw inp.files W).length} actions"
  return

/-- `landprof STORE WS openrows`: the setup terms of `Agent.openRowsWithY` (what
`openOfRows` runs after `openRowsWith_eq_Y`), timed one by one in binding order,
then the per-row `openLandingOnY` fold. This splits the single largest term of
`refreshOnFIKRows` found by `refreshopen`. -/
def mainOpenRows (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let (st, rows) ← time "loadRows (boot, NOT the request)" fun _ => do
    match loadRows o l with
    | .ok (st, rows) => IO.println s!"main {st.main.size}, rows {rows.length}"; return (st, rows)
    | .error e => throw (IO.userError e)
  let w := wsId ws
  IO.println s!"workspace id {w}"
  let S ← time "S := Thin.storeOfT st" fun _ => do
    let s := Mochi.Forge.Thin.storeOfT st; IO.println s!"{s.length} changes"; return s
  let M ← time "M := mainOf st" fun _ => do
    let m := mainOf st; IO.println s!"{m.length}"; return m
  let src ← time "src := srcWith st S" fun _ => do
    let s := srcWith st S; IO.println s!"{s.tree.length} tree ops"; return s
  let fo ← time "fo := Repo.files src" fun _ => do
    let f := Mochi.Forge.Repo.files src; IO.println s!"{(f.map (·.length)).getD 0} files"; return f
  let cs ← time "cs := Repo.conflicts src" fun _ => do
    let c := Mochi.Forge.Repo.conflicts src; IO.println s!"{c.length}"; return c
  let es ← time "es := depPairs S" fun _ => do
    let e := depPairs S; IO.println s!"{e.length} edges"; return e
  let descending ← time "descending := descendingEdges es" fun _ => do
    let d := descendingEdges es; IO.println s!"{d}"; return d
  let adj ← time "adj := adjOf es" fun _ => do
    let a := adjOf es; IO.println s!"{a.size} nodes"; return a
  let reach := checkedReach es adj (S.length + 1) descending
  let anc := ancOf adj (S.length + 1)
  let cf ← time "cf := conflictFilesV ++ conflictFilesLenientV" fun _ => do
    let c := conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs
    IO.println s!"{c.length}"; return c
  let dr ← time "dr := droppedHW src" fun _ => do
    let d := droppedHW src; IO.println s!"{d.length}"; return d
  let SW ← time "SW := S.map (fun c => (c, wsOf c))" fun _ => do
    let s := S.map fun c' => (c', wsOf c'); IO.println s!"{s.length}"; return s
  let tc ← time "tc := treeConflicts src.tree" fun _ => do
    let t := treeConflicts src.tree; IO.println s!"{t.length}"; return t
  let mine ← time "rows whose change is this workspace's (the cheap test)" fun _ => do
    let m := rows.filter fun (i, _) => (S.find? (·.id == i)).any (·.info.agent == w)
    IO.println s!"{m.length} of {rows.length} rows"; return m
  let _ ← time "the per-row openLandingOnY fold over ALL rows" fun _ => do
    IO.println s!"{(rows.filterMap fun (i, fs) => openLandingOnY src fo cf dr S SW M es descending anc reach tc w i fs).length} open"
  let _ ← time "the same fold over only this workspace's rows" fun _ => do
    IO.println s!"{(mine.filterMap fun (i, fs) => openLandingOnY src fo cf dr S SW M es descending anc reach tc w i fs).length} open"
  return

/-- `landprof STORE WS rowflags`: which flags the table's rows carry, and which of
them belong to one workspace. `openLandingOnY` reads `cf`/`dr`/`tc` only on a row
with `Flag.conflicted`, and only after the row's change matched the workspace. -/
def mainRowFlags (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let (st, rows) ← time "loadRows (boot)" fun _ => do
    match loadRows o l with
    | .ok (st, rows) => return (st, rows)
    | .error e => throw (IO.userError e)
  let w := wsId ws
  let S := Mochi.Forge.Thin.storeOfT st
  let conflicted := rows.filter fun (_, fs) => Mochi.Flag.conflicted ∈ fs
  let stale := rows.filter fun (_, fs) => Mochi.Flag.stale ∈ fs
  let mine := rows.filter fun (i, _) => (S.find? (·.id == i)).any (·.info.agent == w)
  let mineConf := mine.filter fun (_, fs) => Mochi.Flag.conflicted ∈ fs
  IO.println s!"rows {rows.length}: stale {stale.length}, conflicted {conflicted.length}"
  IO.println s!"workspace {w}: rows {mine.length}, of them conflicted {mineConf.length}"
  IO.println s!"so a lazy cf/dr/tc is forced for this workspace: {!mineConf.isEmpty}"
  -- how many agents on this store would force it, over every workspace in the table
  let agents := ((rows.filterMap fun (i, _) => (S.find? (·.id == i)).map (·.info.agent)).eraseDups)
  let forcing := agents.filter fun a =>
    !((rows.filter fun (i, fs) => (S.find? (·.id == i)).any (·.info.agent == a) && Mochi.Flag.conflicted ∈ fs).isEmpty)
  IO.println s!"agents with rows: {agents.length}; agents whose refresh would force it: {forcing.length}"
  let clean := agents.filter fun a =>
    ((rows.filter fun (i, fs) => (S.find? (·.id == i)).any (·.info.agent == a) && Mochi.Flag.conflicted ∈ fs).isEmpty)
  IO.println s!"agents whose refresh would NOT force it: {clean.length}"
  IO.println s!"  e.g. {String.intercalate ", " (clean.take 8)}"
  return

/-- `landprof STORE WS changed`: inside `changedCaches nc hc` -- the two path
projections, the dedup, and the content filter that follows it -- to say which of
them the term's time is actually in. -/
def mainChanged (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← time "load (boot, NOT the request)" fun _ => do
    match FState.load o l with
    | .ok st => return st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  IO.println s!"base {n}, head {h}"
  let nc ← time "nc := fileCache (changeView n), paths forced" fun _ => do
    let c := fileCache (st.changeView n); IO.println s!"{c.paths.get.length} paths"; return c
  let hc ← time "hc := fileCache (changeView h), paths forced" fun _ => do
    let c := fileCache (st.changeView h); IO.println s!"{c.paths.get.length} paths"; return c
  let ps := fun (c : FileCache) => (c.paths.get.filter fun (_, p) => !p.contains ".mochi").map (·.2)
  let pu ← time "ps nc (filter + map)" fun _ => do let x := ps nc; IO.println s!"{x.length}"; return x
  let pv ← time "ps hc (filter + map)" fun _ => do let x := ps hc; IO.println s!"{x.length}"; return x
  let both := pu ++ pv
  IO.println s!"both {both.length} paths"
  let d1 ← time "eraseDups (the quadratic one)" fun _ => do
    let x := both.eraseDups; IO.println s!"{x.length} distinct"; return x
  let d2 ← time "eraseDupsH (the hash one)" fun _ => do
    let x := eraseDupsH both; IO.println s!"{x.length} distinct"; return x
  IO.println s!"same list: {d1 == d2}"
  let _ ← time "the content filter over the deduped paths" fun _ => do
    IO.println s!"{(d1.filter fun p => nc.lookup p != hc.lookup p).length} changed"
  let _ ← time "the content filter again (values now forced)" fun _ => do
    IO.println s!"{(d1.filter fun p => nc.lookup p != hc.lookup p).length} changed"
  return

/-- `landprof STORE WS ids`: inside `changedCaches`'s content filter -- whether the
cost is flattening each file's line ids, or mapping those ids through `texts` and
comparing the bytes. Both views come from one `FState`, so they share `env` and
`texts`; equal flattened ids therefore give equal bytes, which is what makes
"same ids" a sound pre-filter (it is only unsound as a *substitution*, since two
distinct ids can hold the same text). This says what such a pre-filter would buy. -/
def mainIds (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← time "load (boot, NOT the request)" fun _ => do
    match FState.load o l with
    | .ok st => return st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  let vn := st.changeView n
  let vh := st.changeView h
  let nc := fileCache vn
  let hc := fileCache vh
  let ps := fun (c : FileCache) => (c.paths.get.filter fun (_, p) => !p.contains ".mochi").map (·.2)
  let paths := eraseDupsH (ps nc ++ ps hc)
  IO.println s!"base {n}, head {h}, {paths.length} distinct live paths"
  -- the inode each path has in each view, so ids can be asked for per path
  let inoOf := fun (c : FileCache) (p : List String) =>
    (c.paths.get.find? (fun (_, q) => q == p)).map (·.1)
  let idsOf := fun (v : FView) (c : FileCache) (p : List String) =>
    (inoOf c p).bind fun f => (v.fileLines f).map (fun ls => ls.map (·.1))
  let _ ← time "the ids both sides, and compare (the candidate pre-filter)" fun _ => do
    IO.println s!"{(paths.filter fun p => idsOf vn nc p != idsOf vh hc p).length} differ by ids"
  let _ ← time "the bytes both sides, and compare (what runs today)" fun _ => do
    IO.println s!"{(paths.filter fun p => nc.lookup p != hc.lookup p).length} differ by bytes"
  -- what the pre-filter would leave to the byte comparison
  let rest ← time "ids pass, then bytes only on what it did not settle" fun _ => do
    let rest := paths.filter fun p => idsOf vn nc p != idsOf vh hc p
    IO.println s!"{(rest.filter fun p => nc.lookup p != hc.lookup p).length} changed, after {rest.length} byte comparisons"
    return rest
  IO.println s!"so the pre-filter would byte-compare {rest.length} of {paths.length} paths"
  return

/-- `landprof STORE WS ids2`: the ids route against the bytes route, with the inode
taken from the cache's own (inode, path) list rather than looked up per path -- the
first attempt at this made the harness quadratic and buried the signal. -/
def mainIds2 (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← time "load (boot, NOT the request)" fun _ => do
    match FState.load o l with
    | .ok st => return st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  let vn := st.changeView n
  let vh := st.changeView h
  let nc := fileCache vn
  let hc := fileCache vh
  let keep := fun (ps : List (Mochi.Tree.Inode × List String)) =>
    ps.filter fun (_, p) => !p.contains ".mochi"
  let pn := keep nc.paths.get
  let ph := keep hc.paths.get
  IO.println s!"base {n}, head {h}; {pn.length} and {ph.length} live paths"
  -- path -> inode in each view, built once
  let mn := Std.HashMap.ofList (pn.map fun (f, p) => (p, f))
  let mh := Std.HashMap.ofList (ph.map fun (f, p) => (p, f))
  let paths := eraseDupsH ((pn.map (·.2)) ++ (ph.map (·.2)))
  IO.println s!"{paths.length} distinct"
  let idsN := fun p => (mn[p]?).bind fun f => (vn.fileLines f).map (fun ls => ls.map (·.1))
  let idsH := fun p => (mh[p]?).bind fun f => (vh.fileLines f).map (fun ls => ls.map (·.1))
  let diff ← time "A: ids both sides and compare (the pre-filter)" fun _ => do
    let d := paths.filter fun p => idsN p != idsH p
    IO.println s!"{d.length} differ by ids"; return d
  let _ ← time "B: bytes both sides and compare (what runs today)" fun _ => do
    IO.println s!"{(paths.filter fun p => nc.lookup p != hc.lookup p).length} differ by bytes"
  let _ ← time "C: bytes on only the paths A did not settle" fun _ => do
    IO.println s!"{(diff.filter fun p => nc.lookup p != hc.lookup p).length} changed of {diff.length}"
  let same := paths.filter fun p => !(diff.contains p)
  let _ ← time "D: bytes on only the paths A DID settle (the unchanged ones)" fun _ => do
    IO.println s!"{(same.filter fun p => nc.lookup p != hc.lookup p).length} changed of {same.length} (must be 0)"
  return

/-- `landprof STORE WS split WHICH`: exactly ONE of the content-filter splits per
process, so arms can be compared. Running them in sequence in one process does not
work: the cache's `values` is cold for whichever runs first, and a major GC lands
on whichever runs late -- in one run that made the subset D slower than the
superset B.
  A  the ids both sides, over every path (the candidate pre-filter)
  B  the bytes both sides, over every path (what runs today)
  C  the bytes over only the paths whose ids differ
  D  the bytes over only the paths whose ids agree (must find nothing) -/
def mainSplit (dir ws which : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← match FState.load o l with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  let vn := st.changeView n
  let vh := st.changeView h
  let nc := fileCache vn
  let hc := fileCache vh
  let keep := fun (ps : List (Mochi.Tree.Inode × List String)) =>
    ps.filter fun (_, p) => !p.contains ".mochi"
  let pn := keep nc.paths.get
  let ph := keep hc.paths.get
  let mn := Std.HashMap.ofList (pn.map fun (f, p) => (p, f))
  let mh := Std.HashMap.ofList (ph.map fun (f, p) => (p, f))
  let paths := eraseDupsH ((pn.map (·.2)) ++ (ph.map (·.2)))
  let idsN := fun p => (mn[p]?).bind fun f => (vn.fileLines f).map (fun ls => ls.map (·.1))
  let idsH := fun p => (mh[p]?).bind fun f => (vh.fileLines f).map (fun ls => ls.map (·.1))
  IO.println s!"base {n} head {h}; {paths.length} distinct paths; split {which}"
  match which with
  | "A" => let _ ← time "A ids over every path" fun _ => do
             IO.println s!"{(paths.filter fun p => idsN p != idsH p).length} differ"
           pure ()
  | "B" => let _ ← time "B bytes over every path" fun _ => do
             IO.println s!"{(paths.filter fun p => nc.lookup p != hc.lookup p).length} differ"
           pure ()
  | "C" => let d := paths.filter fun p => idsN p != idsH p
           let _ ← time "C bytes over the ids-differ paths" fun _ => do
             IO.println s!"{(d.filter fun p => nc.lookup p != hc.lookup p).length} of {d.length}"
           pure ()
  | _   => let d := paths.filter fun p => idsN p != idsH p
           let same := paths.filter fun p => !(d.contains p)
           let _ ← time "D bytes over the ids-agree paths" fun _ => do
             IO.println s!"{(same.filter fun p => nc.lookup p != hc.lookup p).length} of {same.length}"
           pure ()
  return

/-- `landprof STORE WS term WHICH`: the WHOLE `changedCaches` term under one of two
implementations, one per process, so an interleaved A/B compares like with like.
The per-split diagnostic could not answer this: in one process the arms are cold/warm
asymmetric and GC-skewed, and one process per split makes each pay the view setup
once, so the splits do not sum.
  old  changedCaches nc hc, as it runs today
  new  the same with the ids pre-filter: settle a path by comparing the two views'
       flattened line ids, and compare bytes only where they differ. Sound because
       both views come from one FState and so share `env` and `texts`, and
       `fileLines` maps each id x to (x, texts[x]) -- equal ids give equal bytes.
       (Unsound as a SUBSTITUTION, since distinct ids can hold identical text; this
       is a pre-filter, which needs only the one direction.) -/
def mainTerm (dir ws which : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← match FState.load o l with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let h := (st.frontier.head?).getD n
  let vn := st.changeView n
  let vh := st.changeView h
  let nc := fileCache vn
  let hc := fileCache vh
  IO.println s!"base {n} head {h}; term {which}"
  if which == "old" then
    let _ ← time "old: changedCaches nc hc" fun _ => do
      IO.println s!"{(changedCaches nc hc).length} changed"
    pure ()
  else
    let _ ← time "new: changedCaches with the ids pre-filter" fun _ => do
      let keep := fun (ps : List (Mochi.Tree.Inode × List String)) =>
        ps.filter fun (_, p) => !p.contains ".mochi"
      let pn := keep nc.paths.get
      let ph := keep hc.paths.get
      let mn := Std.HashMap.ofList (pn.map fun (f, p) => (p, f))
      let mh := Std.HashMap.ofList (ph.map fun (f, p) => (p, f))
      let idsN := fun p => (mn[p]?).bind fun f => (vn.fileLines f).map (fun ls => ls.map (·.1))
      let idsH := fun p => (mh[p]?).bind fun f => (vh.fileLines f).map (fun ls => ls.map (·.1))
      let r := (eraseDupsH ((pn.map (·.2)) ++ (ph.map (·.2)))).filter fun p =>
        idsN p != idsH p && nc.lookup p != hc.lookup p
      IO.println s!"{r.length} changed"
    pure ()
  return

/-- `landprof STORE WS landstore WHICH`: one part of `landStoreOnK` per process.
For a refresh `on` is `some n`, so the term is `snapOn` then `afterOn` then
`mergeOn`. One per process on purpose: timing parts in sequence in one process
gave three different answers on `changedCaches`, because the first part pays
cold costs and a GC lands on a later one.
  whole    landStoreOnK itself, as refresh calls it
  snapOn   just the snapshot
  after    snapOn, then afterOn timed alone
  merge    snapOn and afterOn, then mergeOn timed alone -/
def mainLandStore (dir ws which : String) : IO Unit := do
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let o := ob.toList
  let l := lb.toList
  let files ← walk ws []
  let st ← match FState.load o l with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let fs := files.filter (fun (p, _) => !p.contains ".mochi")
  let dirw := wsDir ws
  let cid := st.nextChange
  IO.println s!"base {n}, {fs.length} files, part {which}"
  match which with
  | "whole" =>
    let _ ← time "whole: landStoreOnK" fun _ => do
      let a := landStoreOnK (Thunk.pure o) (Thunk.pure l) st fs dirw (wsId ws) "refresh" [] (some n) cid
      IO.println s!"{a.length} actions"
    pure ()
  | "snapOn" =>
    let _ ← time "snapOn (the snapshot)" fun _ => do
      let a := snapOn st fs (some n) (wsId ws) "refresh" []
      IO.println s!"{a.length} actions, appends {snapAppends a}"
    pure ()
  | "after" =>
    let a1 := snapOn st fs (some n) (wsId ws) "refresh" []
    let _ ← time "afterOn (the state after the snapshot)" fun _ => do
      match afterOn st a1 with
      | some (.ok st1) => IO.println s!"ok, main {st1.main.size}"
      | some (.error e) => IO.println s!"error {e}"
      | none => IO.println "none (falls back to a reload)"
    pure ()
  | _ =>
    let a1 := snapOn st fs (some n) (wsId ws) "refresh" []
    match afterOn st a1 with
    | some (.ok st1) =>
      let _ ← time "mergeOn (the merge the refresh lands on)" fun _ => do
        IO.println s!"{(mergeOn st1 cid).length} actions"
      pure ()
    | _ => IO.println "afterOn did not give a state; mergeOn not reached"
  return

/-- `landprof STORE WS flatten`: one `TreeK.flattenF` of the refresh's base tree,
timed alone, with the ops count. claude-s4p8 measured a land doing SEVENTEEN of
these at about 275 ms each (C27-R-small-flatten); this says whether refresh's
`landStoreOnK` is the same cost, by giving the price of one on this fixture. -/
def mainFlatten (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← match FState.load o l with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let v := st.changeView n
  let tops := (v.get treePath).treeOps
  IO.println s!"base {n}, {tops.size} tree ops"
  let _ ← time "one TreeK.flattenF of the base tree" fun _ => do
    match Mochi.Impl.TreeK.flattenF ⟨tops.toList⟩ with
    | some ps => IO.println s!"{ps.length} placements"
    | none => IO.println "none"
  let _ ← time "one placesOfF of the same ops" fun _ => do
    match Mochi.Impl.TreeK.placesOfF tops.toList with
    | some ps => IO.println s!"{ps.length} placements"
    | none => IO.println "none"
  return

/-- `landprof STORE WS groups`: the two numbers claude-s4p8 said they would want
before retrying placesOfF (C27-R-small-flatten) -- the total past size and the
group-size distribution on this tree. `aliveTargetsF` runs `gr.any (hb o ·)` per
op of a group, and `hb a b = b.past.contains a.id`, so the work is
(group size k) passes over that group's pasts; k is exactly what decides whether
one pass over the pasts per group is worth anything. -/
def mainGroups (dir ws : String) : IO Unit := do
  let o := (← IO.FS.readBinFile (dir ++ "/.mochi/objects")).toList
  let l := (← IO.FS.readBinFile (dir ++ "/.mochi/log")).toList
  let st ← match FState.load o l with
    | .ok st => pure st
    | .error e => throw (IO.userError e)
  let base ← (do try return (← IO.FS.readBinFile (ws ++ "/.mochi/base")).toList catch _ => return [])
  let n := match Base.parse base with
    | some (.change i) => i
    | _ => (st.main.toList.getLast?).getD 0
  let ops := (st.changeView n |>.get treePath).treeOps.toList
  IO.println s!"base {n}, {ops.length} tree ops"
  let G := Mochi.Impl.TreeK.groups ops
  let sizes := G.toList.map fun (_, gr) => gr.length
  let pasts := ops.map fun op => op.past.length
  let total := pasts.foldl (· + ·) 0
  let gtot := sizes.foldl (· + ·) 0
  let mx := sizes.foldl Nat.max 0
  IO.println s!"groups {sizes.length}, ops in groups {gtot}, largest group {mx}"
  IO.println s!"total past size over all ops: {total}"
  IO.println s!"mean group size: {gtot * 100 / (max sizes.length 1)} / 100"
  -- the distribution, which is the number that decides it
  let bucket := fun (lo hi : Nat) => (sizes.filter fun k => lo <= k && k <= hi).length
  IO.println s!"group sizes 1: {bucket 1 1}, 2: {bucket 2 2}, 3-4: {bucket 3 4}, 5-8: {bucket 5 8}, 9-16: {bucket 9 16}, 17+: {(sizes.filter (· >= 17)).length}"
  -- the work each shape costs: k passes over the group's own pasts
  let perGroup := G.toList.map fun (_, gr) =>
    gr.length * (gr.map (fun op => op.past.length)).foldl (· + ·) 0
  IO.println s!"sum over groups of k * (that group's past size): {perGroup.foldl (· + ·) 0}"
  IO.println s!"the same with k replaced by 1 (one pass per group): {(G.toList.map fun (_, gr) => (gr.map (fun op => op.past.length)).foldl (· + ·) 0).foldl (· + ·) 0}"
  return
def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "."
  let ws := args.getD 1 "ws"
  if args.getD 2 "" == "on" then mainOn dir ws; return
  if args.getD 2 "" == "fast" then mainOn dir ws true; return
  if args.getD 2 "" == "refresh" then mainRefresh dir ws; return
  if args.getD 2 "" == "refreshopen" then mainRefreshOpen dir ws; return
  if args.getD 2 "" == "openrows" then mainOpenRows dir ws; return
  if args.getD 2 "" == "rowflags" then mainRowFlags dir ws; return
  if args.getD 2 "" == "changed" then mainChanged dir ws; return
  if args.getD 2 "" == "ids" then mainIds dir ws; return
  if args.getD 2 "" == "ids2" then mainIds2 dir ws; return
  if args.getD 2 "" == "split" then mainSplit dir ws (args.getD 3 "A"); return
  if args.getD 2 "" == "term" then mainTerm dir ws (args.getD 3 "old"); return
  if args.getD 2 "" == "landstore" then mainLandStore dir ws (args.getD 3 "whole"); return
  if args.getD 2 "" == "flatten" then mainFlatten dir ws; return
  if args.getD 2 "" == "groups" then mainGroups dir ws; return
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
