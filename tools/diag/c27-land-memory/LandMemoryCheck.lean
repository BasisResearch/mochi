import Mochi.Disk.BootLocated
import Mochi.Foot.ReaderIxFuse
import Mochi.Disk.BootVerifyText
import Mochi.Disk.BootTexts
import Mochi.Remote.ReplanViews
import Mochi.Remote.LandCheckedShared
import Mochi.Remote.ReplanViewsLoaded
import Mochi.Remote.ReplanViewsU
import Mochi.Remote.LoadedStatus
import Mochi.Remote.CliRead
import Mochi.Remote.StatusBasis
import Mochi.Foot.StatusBasisRd
import Mochi.Foot.BasisSharing
import Mochi.Remote.ReplanReuse
import Mochi.Foot.Guarded
import Mochi.Remote.RdStart
import Mochi.Disk.IndexB
import Mochi.Disk.FootStamp
import Mochi.Impl.Fast.FrameCheck
import Mochi.Foot.TipRead
import Mochi.Foot.KeyRead
import Mochi.Foot.WsReadB
import Mochi.Foot.Mapped
import Mochi.Disk.TextMap
import Mochi.Disk.CellsA
import Mochi.Disk.StoreRd
import Mochi.Disk.KeyWrite
import Mochi.Foot.Daemon
import Mochi.Remote.PullB
import Mochi.Remote.Http
import Mochi.Remote.TextGate
import Mochi.Remote.TreeGate
import Mochi.Remote.RepairGate
import Mochi.Remote.RepairParallel
import Mochi.Foot.RepairGuarded
import Mochi.Foot.CachedRepair
import Mochi.Foot.RequestHeads
import Mochi.Foot.RefreshFramed
import Mochi.Foot.PackedColumns
import Mochi.Foot.RunColumns
import Mochi.Foot.FlatBootKeys
import Mochi.Foot.LandTable
import Mochi.Foot.UntouchedPlan
import Mochi.Foot.CheckoutPrefix
import Mochi.Foot.NoTreeReply
import Mochi.Remote.Proc
import Mochi.Remote.Daemon
import Mochi.Remote.BootT
import Mochi.Remote.BootArrays
import Mochi.Remote.HotPlan
import Mochi.Hot.BootAnc
import Mochi.Hot.Gate
import Mochi.Hot.RefreshH
import Mochi.Hot.PlanT
import Mochi.Hot.PlanI
import Mochi.Remote.PlanB
import Mochi.Remote.PlanBR
import Mochi.Hot.RefreshR
import Mochi.Hot.BootRows
import Mochi.Hot.BootRowsFast
import Mochi.Hot.BootShared
import Mochi.Hot.BootTreeCache
import Mochi.Remote.BootRowsOnce
import Mochi.Remote.PlanX
import Mochi.Remote.PlanXH
import Mochi.Remote.PlanXK
import Mochi.Remote.PlanXKB
import Mochi.Remote.Limits
import Mochi.Remote.Projects
import Mochi.Shell.Store
import Std.Time
import Std.Async.TCP
import Std.Async.Timer
import Std.Async.Select
import Std.Sync.Mutex
import Std.Sync.Channel
import Mochi.Remote.WireB
import Mochi.Remote.Rix
import Mochi.Remote.Flat
import Mochi.Remote.FlatReads
import Mochi.Remote.Bix
import Mochi.Remote.PlanChild
import Mochi.Remote.SearchFl
import Mochi.Remote.SearchOwn
import Mochi.Remote.SearchG
import Mochi.Remote.FileAtR
import Mochi.Remote.HistoriesP
import Mochi.Impl.Agent.ResolveReads
import Mochi.Remote.Histories
import Mochi.Remote.Bundle
import Mochi.Remote.Raws
import Mochi.Remote.HeadCkW
import Mochi.Remote.HeadCkS
import Mochi.Remote.CkptServe
import Mochi.Remote.CkptStream
import Mochi.Remote.PlanTab
import Mochi.Remote.PlanTabI
import Mochi.Remote.ResolveC
import Mochi.Remote.ReadLane
import Mochi.Remote.ReadAfterLand
import Mochi.Remote.PlanT
import Mochi.Disk.Mmap

/-!
# The `mochid` executable: the I/O shell (C18)

`mochid` (no arguments) serves one request on standard input and output, one
process per connection. `mochid serve` is the long-running daemon (below).

One HTTP request per process, on standard input and output (systemd socket
activation with `Accept=yes`; Caddy terminates TLS and forwards `/api/*`).
The working directory holds the canonical store `.mochi`.

The shell reads the request bytes (`Http.headEnd`, `Http.parseHead` decide
where the head ends and how long the body is), asks the core what to run
(`Http.route`), and then interprets the proved process machine
`Remote.pNext` (`Remote/Proc.lean`): it performs each system call with `sys`,
and when the machine delivers a plan, performs the plan's server messages and
writes the response (`Http.render`). The machine delivers a plan with a batch
only right after that batch is acknowledged (`deliver_acked`), so a response
to a landing means the landing is durable (`reply_survives`). Each function
is listed in `docs/TCB.md`.
-/

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
namespace Reference
open ReplanAlign ResolveOwn Mochi.Forge Mochi.Forge.Json
abbrev Result (α : Type) := α × Memo
@[nospecialize] def replyWith (hh : ReplanReplyFast.HunkPair) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let S := Forge.Thin.storeOfT st
    let q := pastQ st (ordOK st) c.id
    let P := inPastQ st c.id q
    let src := srcWith st S
    let (xev, xj, xcode) := extra st S c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := DeclSkip.reads (st.changeView c.id) c (spanWith (groupedSpans st S c P))
    let M' := (mainOf st).filter (· != c.id)
    let dwit := declWitnessesH S (inMainBut st c.id) c P rs
    let dstale := !dwit.isEmpty
    -- C17: the elaborated-facts gate (P1-P3), from the facts `leanfacts` wrote.
    -- The workspace's base is `WS/.mochi/base`, which is what `leanfacts write WS`
    -- labels its facts with; a workspace on the head is labelled with `main`'s tip.
    let wsBase : Option ChangeId := match Base.parse inp.base with
      | some (.change n) => some n
      | _ => M'.getLast?
    -- and the statement fingerprints' flags added to P1 (`withFp`, never weaker)
    -- (`leanfacts statements` writes them after the workspace's facts: `parseWsFacts`)
    let (wsf, fpf) := Facts.parseWsFacts inp.wsFacts
    let gv0 := Facts.gateVerdict (Facts.parsePolicy inp.pinned) (Facts.parseFactsFile inp.facts)
      wsf (M'.getLast?) wsBase r.flags
    let gv := Facts.withFp gv0 fpf wsBase
    let gvF := gv.fields ++ [("fingerprint", .bool (Facts.fpApplies gv0 fpf wsBase).isSome)]
    let lost := (ownCheap src c).filter fun (f, cs) => removesB c f || cs.contains c.id
    let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
    let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
    let lostText : List String := lost.map fun (f, cs) =>
      if cs.contains c.id then
        s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
      else
        s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
          ", ".intercalate (cs.map (changeLabel S)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
    let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
      ("changes", .arr (cs.map .num))])
    let treeText : List String := if treeBad then
      [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
        " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (agentOf S j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
      ("dropped", p4J)]]) ++
    let (chg, sds) := hh
    let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
    let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
      ("workspace", .str (agentOf S i)), ("diff", .str d)])
    (if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ reportJ src S c r ++
      [("changed", chgJ), ("sides", sdsJ)] ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
        ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
      [("exit", .num code)]))]
     else reportLines src S r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
      chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
      sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabel S i}'s side\n{d}\n") ++
      gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {changeLabel S j} changed {", ".intercalate ds}, which this change uses\n") ++
      dropped.map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !retry then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event inp.now "gate" ([("workspace", .str ws),
      ("change", .num c.id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id),
      ("flag", .str "gate"), ("gate", .obj gvF)]] else []) ++
    [safeWrite (baseFile dir) (Base.change cid).render.toUTF8.toList, safeWrite (readsFile dir) []] ++
    -- the next landing's captured reads start at this one's barrier
    (if inp.mark.isEmpty then [] else [safeWrite (startFile dir) (inp.mark ++ "\n").toUTF8.toList]) ++
    (if retry then [event inp.now "land_retry" [("workspace", .str ws), ("change", .num c.id)]]
     else landEvents inp.now ws src S c r ++ xev ++
       (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
         ("dropped", lostJ)]])) ++ [.exit code]

theorem replyWith_eq : @replyWith = @ReplanReplyFast.replyWith := rfl

-- A distinct compiler name keeps the pre-shortcut hunk preparation in the
-- oracle even though ReplanReplyFast.reply has a proved compiler replacement.
@[noinline] def reply (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action × Memo :=
  match rep with
  | .error e => (failA json e, m)
  | .ok (st, c, r) =>
    if c.edits.isEmpty then
      (ResolveOwnS.reply inp json ws dir cid extra dropped retry rep, m)
    else
      let res := ReplanAlign.report m st (srcWith st (Forge.Thin.storeOfT st)) c r
      (replyWith res.1 inp json ws dir cid extra dropped retry rep, bound (res.2 ++ m))

theorem reply_eq : @reply = @ReplanReplyFast.reply := rfl

@[noinline] def report (st : FState) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  let M := mainOf st
  if M.getLast? ≠ some cid then .error s!"change {cid} is not the last landing" else
  match Agent.ResolveThin.change st cid with
  | none => .error s!"change {cid} is missing"
  | some c =>
    let sb := Agent.ResolveThin.stale st c
    let cf := (keys c).filter fun p => !headClean st p
    .ok (st, c, ⟨flagList (!sb.isEmpty) (!cf.isEmpty), sb, cf⟩)

theorem report_eq : @report = @Agent.ResolveThin.report := rfl

@[noinline] def original (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) (pr : WorkspaceB × List (List String × String)) : Result (List Action) :=
  let stored := SnapshotMemo.landStoreG m tab o l st pr.1 dir ag it rd on cid
  let sa := stored.1
  if !snapAppends (sa.take 3) then (noOut json sa ++ failA json (errText sa), stored.2) else
  match afterOn st sa with
  | some (.ok st2) =>
    let res := reply stored.2 inp json ws dir cid (fun st _ c r => extra st c r) pr.2 false
      (report st2 cid)
    (noOut json sa ++ res.1, res.2)
  | some (.error e) => (noOut json sa ++ landReplyOf inp json ws dir cid (fun st _ c r => extra st c r) pr.2 false (.error e), stored.2)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    (noOut json sa ++ landReply inp json ws dir cid (fun st _ c r => extra st c r) pr.2 false d2.objs d2.log, stored.2)

theorem original_eq : @original = @ReplanDelta.landWith := rfl
@[noinline] def checked (prep : ReplanPrepared.Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) : Result (List Action) :=
  let pr := p4OnB st files on
  let res := original m tab inp json ws o l st dir ag it rd on cid extra pr
  let acts := res.1
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then res else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then res
    else (failA json "internal error: a retry would not recognise this landing; nothing was changed", res.2)
  | .error e => (failA json s!"internal error: the landing does not load ({e}); nothing was changed", res.2)

theorem checked_eq : @checked = @ReplanPrepared.landChecked := rfl
end Reference

def main : IO UInt32 := do
  let seed : WorkspaceB := [(["a.txt"],"a\nb\n".toUTF8),(["X.lean"],"def x := 1\n".toUTF8),
    (["data.json"],"{\"x\":1}\n".toUTF8)]
  let .ok (st,acts) := (default : FState).doSnapshotBA (mkWorkspaceB seed) none "setup" "seed" []
    | throw (IO.userError "seed snapshot")
  let objects := (appendedTo objFile acts).toByteArray
  let log := (appendedTo logFile acts).toByteArray
  let states := [st, (default : FState), {st with texts := {}}, {st with objs := {}}, {st with mainSet := {}}]
  let works := [seed, seed.map (fun (p,b) => (p,b ++ "changed\n".toUTF8)),
    seed ++ [(["new.txt"],"new\n".toUTF8)], [], [(["bad"],"f".toUTF8),(["bad","child"],"g".toUTF8)]]
  let memos : List ReplanAlign.Memo := [[],[⟨ByteArray.empty,[(99,42)]⟩]]
  let enc := Codec.prod (Codec.list C.action) ReplanAlign.memoCodec
  let mut cases := 0
  let mut reused := 0
  let mut fallback := 0
  for s in states do
    for tab in [none,some (TabI.build s 1)] do
      for on in [none,some 1,some 999] do
        for files in works do
          for rd in ([[],[["a.txt"]],[["X.lean"]]] : List (List (List String))) do
            for json in [false,true] do
              for cid in [s.nextChange,0] do
                for memo in memos do
                  let inp : Input := {base := (Base.change 1).render.toUTF8.toList, now := 1729}
                  let o := Thunk.pure objects.toList
                  let l := Thunk.pure log.toList
                  let extra : Mochi.Foot.ResolveReply.Extra0 := fun _ _ _ => ([],[],exitOk)
                  let prep := TreeScene.readers []
                  let extras : List Mochi.Foot.ResolveReply.Extra0 := [extra,
                    fun _ _ _ => ([.append objFile [0,1,2]],[],exitOk),
                    fun _ _ _ => ([.append logFile [0,1,2]],[],exitOk)]
                  for ex in extras do
                    let original := Reference.checked prep memo tab inp files json "probe" o l s "ws/probe" "probe" "intent" rd (.change 1) on cid ex
                    let candidate := LandCheckedShared.checked prep memo tab inp files json "probe" o l s "ws/probe" "probe" "intent" rd (.change 1) on cid ex
                    let oldBytes := (enc.enc original).toByteArray
                    let newBytes := (enc.enc candidate).toByteArray
                    unless eqB oldBytes newBytes do throw (IO.userError s!"land retry-state mismatch {cases}")
                    cases := cases + 1
                  if (SnapshotPostShared.landResult memo tab s files "probe" "intent" rd on cid).1.2.isSome then
                    reused := reused + 1
                  else fallback := fallback + 1
  unless reused > 0 && fallback > 0 do throw (IO.userError "missing native branch coverage")
  IO.println s!"comparisons {cases}; reused {reused}; fallback {fallback}; mismatches 0"
  return 0
