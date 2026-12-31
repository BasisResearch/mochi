import Mochi.Foot.LandRead
import Mochi.Foot.LandAfter
import Mochi.Foot.RefreshRead
import Mochi.Foot.Refresh
import Mochi.Foot.ReportRead
import Mochi.Foot.PreviewRead
import Mochi.Foot.SnapshotPlan
import Mochi.Foot.RefreshBytes
import Mochi.Foot.Reply
import Mochi.Foot.RetryRead
import Mochi.Impl.Fast.Proof.CliIOF
import Mochi.Disk.RdDisk
import Mochi.Foot.CachedText

/-! P6's differential checks: complete streamed refresh and stale-resolve
plans, together with snapshot, P4, read-overlay and reply component checks.
The planner retains explicit compatibility paths for deferred cases. -/
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

namespace LandReadCheck

def memoryKB (field : String) : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith field then
      return ((line.drop field.length).trimAscii.toString.takeWhile Char.isDigit).toNat!
  return 0

/-- Read-only byte-array workspace scan; no fixture files are changed. -/
partial def walkB (root : System.FilePath) (rel : List String) : IO WorkspaceB := do
  let mut out := []
  for e in ← (rel.foldl (· / ·) root).readDir do
    match (← e.path.metadata).type with
    | .dir => if !skipDir e.fileName then out := out ++ (← walkB root (rel ++ [e.fileName]))
    | .file => out := out ++ [(rel ++ [e.fileName], ← IO.FS.readBinFile e.path)]
    | _ => pure ()
  return out

/-- Include transient allocation while forcing the complete snapshot object. -/
def measureSnapshot (f : Unit → CObj) : IO (CObj × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      peak.set (max (← peak.get) (← memoryKB "VmRSS:"))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let ref ← IO.mkRef (f ())
  let o ← ref.get
  let after ← memoryKB "VmRSS:"
  let ms := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "memory sampler failed")
  return (o, max after (← peak.get) - before, ms)

/-- Include construction of the virtual report, footprint and reply. -/
def measureActions (f : Unit → List Action) : IO (List Action × Nat × Nat) := do
  let before ← memoryKB "VmRSS:"
  let peak ← IO.mkRef before
  let active ← IO.mkRef true
  let sampler ← IO.asTask (do
    while ← active.get do
      peak.set (max (← peak.get) (← memoryKB "VmRSS:"))
      IO.sleep 1) .dedicated
  let start ← IO.monoMsNow
  let ref ← IO.mkRef (f ())
  let acts ← ref.get
  let after ← memoryKB "VmRSS:"
  let ms := (← IO.monoMsNow) - start
  active.set false
  let .ok () ← IO.wait sampler | throw (IO.userError "reply memory sampler failed")
  return (acts, max after (← peak.get) - before, ms)

def sameObj (a b : CObj) : Bool := eqB (cobjB.enc a ByteArray.empty) (cobjB.enc b ByteArray.empty)

def note (label : String) (ok : Bool) : IO Nat := do
  if !ok then IO.println s!"MISMATCH {label}"
  return if ok then 0 else 1

def treeData (ops : Array Tree.Op) :=
  ops.toList.map fun o => (o.id, trawC.enc o.raw, o.past)

def anchorData : Lines.Anchor → Nat × Nat
  | .start => (0, 0)
  | .stop => (1, 0)
  | .atom i => (2, i)

def edgeData (e : FEdge) := (anchorData e.1, anchorData e.2.1, e.2.2.1, e.2.2.2)

def sameFL (a b : FL) : Bool :=
  a.opsRev == b.opsRev && a.has.toList == b.has.toList && a.verts.toList == b.verts.toList &&
  a.edgesRev.map edgeData == b.edgesRev.map edgeData &&
  (a.inc.toList.map fun (i, es) => (i, es.map edgeData)) ==
    (b.inc.toList.map fun (i, es) => (i, es.map edgeData)) &&
  a.dead.toList == b.dead.toList && a.dels.toList == b.dels.toList

def sameRCData : FRC → FRC → Bool
  | .tree a ah, .tree b bh => treeData a == treeData b &&
      ah.toList.mergeSort (· ≤ ·) == bh.toList.mergeSort (· ≤ ·)
  | .lines a, .lines b => sameFL a b
  | _, _ => false

def sameRC (a b : FRC) : Bool := withPtrEq a b (fun _ => sameRCData a b)
  (by rintro rfl; cases a <;> simp [sameRCData, sameFL])


def actionData : Action → Nat × String × Bytes × Nat
  | .out b => (0, "", b, 0)
  | .err m => (1, m, [], 0)
  | .mkdir d => (2, d, [], 0)
  | .append p b => (3, p, b, 0)
  | .write p b => (4, p, b, 0)
  | .appendAfter p b => (5, p, b, 0)
  | .rmtree p => (6, p, [], 0)
  | .exit n => (7, "", [], n)

def planData (p : Mochi.Remote.Plan) :=
  (p.batch.map fun b => (b.objs, b.recs), p.server.map actionData, Mochi.Remote.encodeResp p.reply)

def resultData : Except String (List Action) → Option String × List (Nat × String × Bytes × Nat)
  | .error e => (some e, [])
  | .ok acts => (none, acts.map actionData)

def editData : Edit Mochi.Impl.R → Path × Nat × Bytes × List Nat
  | ⟨[], o⟩ => ([], o.id, trawC.enc o.raw, o.past)
  | ⟨k :: ks, o⟩ => (k :: ks, o.id, lrawC.enc o.raw, o.past)

def reportData (x : Except String (Change Mochi.Impl.R × Report)) :=
  match x with
  | .error e => (some e, none)
  | .ok (c, r) => (none, some (c.id, c.deps, c.reads, c.info.agent, c.info.intent,
      c.edits.map editData, r.flags.map flagName, r.staleBy, r.conflicts))

def noExtra (_ : FState) (_ : List (Change Mochi.Impl.R)) (_ : Change Mochi.Impl.R) (_ : Report) :
    List Action × List (String × Mochi.Forge.Json.J) × Nat := ([], [], 0)

def checkAfter (st : FState) (o : CObj) : IO Nat := do
  let some next := st.submit o | throw (IO.userError "unit submit failed")
  let R := Rd.ofState st
  let ops := LandState.opsAfter R.op o
  let anc := LandState.ancAfter R.anc o.id o.deps
  let text := LandState.textAfter R.text o
  let obj := LandState.objAfter R.obj o
  let points := (next.env.ops.toList.map (·.1)) ++ o.edits.map (·.id) ++ [0, 999999]
  let normOp := fun r : Option COp => r.map fun co => (co.id, lrawC.enc co.raw, co.chg, co.pos)
  let mut bad := 0
  for x in points do
    bad := bad + (← note "unit updated op" (normOp (ops x) == normOp next.env.ops[x]?))
    bad := bad + (← note "unit updated text" ((text x).map ByteArray.toList == next.texts[x]?.map ByteArray.toList))
  for x in [0, 1, 2, o.id, o.id + 1] do
    bad := bad + (← note "unit updated ancestors" ((anc x).map (·.toList) == next.env.anc[x]?.map (·.toList)))
    let normObj := fun r : Option CObj => r.map fun co => (cobjB.enc co ByteArray.empty).toList
    bad := bad + (← note "unit updated object" (normObj (obj x) == normObj next.changes[x]?))
  let some landed := next.land o.id | throw (IO.userError "unit land failed")
  let A := LandState.afterLand R o R.hasObj R.log
  bad := bad + (← note "unit updated metadata" (A.main == landed.main && A.storeOrder == landed.storeOrder &&
    A.nextId == landed.nextId && A.nextChange == landed.nextChange && A.headIs == landed.headIs))
  for p in treePath :: o.edits.map (·.key) ++ [["missing"]] do
    bad := bad + (← note "unit updated snapshot" (sameRC (LandState.snapshot R o p) (landed.snapAt o.id p)))
    bad := bad + (← note "unit updated head" (sameRC (A.head p) (landed.head.get p)))
    bad := bad + (← note "unit updated writers" (A.writers p == (writersIx landed).getD p []))
    for i in landed.main.toList do
      bad := bad + (← note "unit preserved snapshot" (sameRC (A.snap i p) (landed.snapAt i p)))
  return bad

private def refusedRefresh (p : Mochi.Remote.Plan) (json : Bool) : Bool :=
  p.batch.isNone && planData p == planData (actionsPlan (failA json "expected one checked root"))

/-- Exercise all read refresh routes on a small state, including unchanged and edited bases. -/
def refreshRouteChecks (st : FState) : IO Nat := do
  let R := Rd.ofState st
  let mut bad := 0
  for n in st.main.toList do
    let W := RefreshRd.viewFilesAnyB R (some n)
    let changed := W ++ [(["new-route-check.txt"], "new file\n".toUTF8)]
    for files in [W, changed] do
      for json in [false, true] do
        let inp : Mochi.Remote.InputB := { files, base := (Base.change n).render.toUTF8 }
        let got := RefreshRd.tryPlan R [] 99 "unit-routes" json inp
        let req := Mochi.Remote.ReqB.agent (.refresh "unit-routes" json) inp
        let want := daemonPlan true (some []) 99 req ⟨ByteArray.empty,ByteArray.empty,.ok st⟩
        if st.frontier.length != 1 then
          bad := bad + (← note "fork cannot refresh" (got.isNone && refusedRefresh want json))
        else
          let some plan := got | throw (IO.userError s!"refresh unexpectedly deferred at base {n}")
          bad := bad + (← note "complete refresh route plan" (planData plan == planData want))
  return bad

/-- Two landings on one base read each other's distinct file. The second
landing is stale, and the resolve reads both files on the merged head. -/
def staleResolveChecks : IO Nat := do
  let base : WorkspaceB := [(["a.txt"], "a0\n".toUTF8), (["b.txt"], "b0\n".toUTF8)]
  let .ok (s0, _) := (default : FState).doSnapshotB base none "base" "base" []
    | throw (IO.userError "stale fixture base failed")
  let n := s0.main.back!
  let wa := base.map fun (p,b) => (p, if p == ["a.txt"] then "a1\n".toUTF8 else b)
  let ca := s0.nextChange
  let .ok (sa0, _) := s0.doSnapshotB wa (some n) "writer-a" "edit a" [["b.txt"]]
    | throw (IO.userError "stale fixture first submit failed")
  let .ok sa := sa0.extend [] [(Record.codec Codec.bytes).enc (.land ca)]
    | throw (IO.userError "stale fixture first land failed")
  let wb := base.map fun (p,b) => (p, if p == ["b.txt"] then "b1\n".toUTF8 else b)
  let cb := sa.nextChange
  let .ok (sb0, _) := sa.doSnapshotB wb (some n) "writer-b" "edit b" [["a.txt"]]
    | throw (IO.userError "stale fixture second submit failed")
  let .ok sb := sb0.extend [] [(Record.codec Codec.bytes).enc (.land cb)]
    | throw (IO.userError "stale fixture second land failed")
  let .ok (_,_,r) := hotRep sb cb | throw (IO.userError "stale fixture report failed")
  let mut bad ← note "two-base landings are stale" (r.flags.contains .stale)
  let R := Rd.ofState sb
  let rows := rowOf cb r.flags
  bad := bad + (← refreshRouteChecks sb)
  let files := RefreshRd.viewFilesAnyB R none
  for json in [false,true] do
    let inp : Mochi.Remote.InputB := { files, base := (Base.head sb.frontier).render.toUTF8 }
    let req := Mochi.Remote.ReqB.agent (.resolve [s!"L{cb}"] "resolve-reads" "" [["a.txt"],["b.txt"]] json) inp
    let some got := rrActions true (some rows) 99 R req
      | throw (IO.userError "stale resolve unexpectedly deferred")
    let want := daemonPlan true (some rows) 99 req ⟨ByteArray.empty,ByteArray.empty,.ok sb⟩
    let plan := actionsPlan got
    bad := bad + (← note "complete streamed stale resolve plan" (planData plan == planData want))
    bad := bad + (← note "streamed resolve lands a batch" plan.batch.isSome)
  return bad

def unitChecks : IO Nat := do
  let base : WorkspaceB :=
    [(["demo.lean"], "theorem demo : True := by trivial\n".toUTF8),
     (["lean-toolchain"], "leanprover/lean4:v4.34.1\n".toUTF8)]
  let .ok (s1, _) := (default : FState).doSnapshotB base none "unit" "base" []
    | throw (IO.userError "unit base snapshot failed")
  let main := base.map fun (p, b) =>
    (p, if p == ["demo.lean"] then "theorem demo : True := by constructor\n".toUTF8 else b)
  let .ok (s2, _) := s1.doSnapshotB main none "unit" "main" []
    | throw (IO.userError "unit main snapshot failed")
  let mine := base.map fun (p, b) =>
    (p, if p == ["demo.lean"] then "theorem demo : True := by exact True.intro\n".toUTF8
      else if p == ["lean-toolchain"] then "leanprover/lean4:v4.35.0\n".toUTF8 else b)
  let R := Rd.ofState s2
  let mut reportBad := 0
  for cid in [0, 1, 2, 999] do
    reportBad := reportBad + (← note "unit hot report" (reportData (ReportRd.report R cid) ==
      reportData ((hotRep s2 cid).map fun (_, c, r) => (c, r))))
  let a := p4OnRd R mine (some 1)
  let b := p4OnB s2 mine (some 1)
  let mut bad ← note "unit contested P4" (eqWB a.1 b.1 && a.2 == b.2 && !a.2.isEmpty)
  bad := bad + reportBad
  bad := bad + (← note "unit refresh changed paths" (RefreshRd.changed R 1 2 ==
    changedPaths (s2.changeView 1) (s2.changeView 2)))
  for (have_, want) in [(base, mine), (mine, base), (base, base),
      ([(["duplicate"], "first".toUTF8), (["duplicate"], "second".toUTF8)],
       [(["duplicate"], "second".toUTF8), (["binary"], ⟨#[0,255,13,10]⟩)])] do
    bad := bad + (← note "unit byte-array sync actions" ((RefreshRd.syncActsB "unit" have_ want).map actionData ==
      (syncActs "unit" (WorkspaceB.toW have_) (WorkspaceB.toW want)).map actionData))
  for on in [none, some 1, some 2, some 999] do
    bad := bad + (← note "unit byte-array checkout" ((RefreshRd.viewFilesAnyB R on).toW ==
      viewFilesAny s2 (match on with | none => s2.headView | some i => s2.changeView i)))
    bad := bad + (← note "unit lenient checkout" (RefreshRd.viewFilesAny R on ==
      viewFilesAny s2 (match on with | none => s2.headView | some i => s2.changeView i)))
  bad := bad + (← note "unit typed fields" (fieldStatusRd R (some 1) mine == fieldStatusB s2 (some 1) mine))
  bad := bad + (← note "unit missing-base fields" (fieldStatusRd R (some 999) mine == fieldStatusB s2 (some 999) mine))
  bad := bad + (← note "unit undecided" (undecidedRd R (some 1) [] == undecided s2 (some 1) []))
  for on in [none, some 1, some 999] do
    let some got := trySnapshotActionsRd R mine on "unit" "snapshot" []
      | throw (IO.userError "unit unexpected existing snapshot hash")
    bad := bad + (← note "unit snapshot actions" (resultData got ==
      resultData ((s2.doSnapshotB mine on "unit" "snapshot" []).map (·.2))))
  let .ok (fork, _) := s2.doSnapshotB mine (some 1) "unit" "fork" []
    | throw (IO.userError "unit fork snapshot failed")
  let some conflicted := fork.land s2.nextChange | throw (IO.userError "unit fork landing failed")
  bad := bad + (← note "unit conflicted byte-array checkout" ((RefreshRd.viewFilesAnyB (Rd.ofState conflicted) none).toW ==
    viewFilesAny conflicted conflicted.headView))
  bad := bad + (← refreshRouteChecks s2)
  bad := bad + (← refreshRouteChecks conflicted)
  -- Replay an archived conflicted revision. No publication command creates it.
  let obj : CObj := ⟨conflicted.nextChange, conflicted.frontier, [], ⟨"unit", "archived conflict"⟩, [], []⟩
  let some (hash, objects) := conflicted.objs.putObj cobjC obj | throw (IO.userError "archive object failed")
  let some submitted := ({conflicted with objs := objects} : FState).submit obj
    | throw (IO.userError "archive submit failed")
  let some landed := submitted.land obj.id | throw (IO.userError "archive land failed")
  let mergedConflict := {landed with log := conflicted.log ++ [.submit hash, .land obj.id]}
  bad := bad + (← refreshRouteChecks mergedConflict)
  for ag in ["unit", "missing"] do
    for it in ["base", "main", "missing"] do
      let got := RetryRd.find R ag it (.head []) base
      if let some ans := got then
        bad := bad + (← note "unit decided retry" (ans == priorLandingWB s2 (fun _ => none) ag it (.head []) base))
  for on in [none, some 1, some 2] do
    let obj := snapshotObjRd R (mkWorkspaceB mine) on "unit" "snapshot-plan" []
    let got := PreviewRd.landActions obj on
    let want := landStoreOnKB (Thunk.pure []) (Thunk.pure []) s2 mine "unit" "unit" "snapshot-plan" [] on s2.nextChange
    bad := bad + (← note "unit complete snapshot/land actions" (got.map actionData == want.map actionData))
  for cmd in [ACmd.refresh "demo" false, .refresh ".mochi/no" true,
      .resolve ["L2"] "demo" "intent" [] false, .resolve [] ".mochi/no" "" [] true] do
    for base in [ByteArray.empty, (Base.head []).render.toUTF8, (Base.change 999).render.toUTF8] do
      let inp : Mochi.Remote.InputB := { files := mine, base := base }
      for rows in [none, some []] do
        for prov in [false, true] do
          let some acts := RefreshRd.early R cmd base.toList | continue
          let want := daemonPlan prov rows 99 (.agent cmd inp) ⟨ByteArray.empty,ByteArray.empty,.ok s2⟩
          bad := bad + (← note "unit early planner actions" (planData (actionsPlan acts) == planData want))
  for json in [false, true] do
    let inp : Mochi.Remote.InputB := { files := base, base := (Base.change 1).render.toUTF8 }
    let req := Mochi.Remote.ReqB.agent (.refresh "unit-refresh" json) inp
    let some acts := rrActions true (some []) 99 R req
      | throw (IO.userError "unit clean refresh unexpectedly deferred")
    let want := daemonPlan true (some []) 99 req ⟨ByteArray.empty, ByteArray.empty, .ok s2⟩
    bad := bad + (← note "unit complete streamed refresh plan" (planData (actionsPlan acts) == planData want))
  let uv := ReplyRd.view R (some 1)
  let vv := ReplyRd.view R (some 2)
  bad := bad + (← note "unit cached path comparison" (RefreshRd.changedIndexed uv vv == RefreshRd.changedPaths uv vv))
  bad := bad + (← staleResolveChecks)
  let overrides : CObj := ⟨99, [1], [], ⟨"unit", "overrides"⟩,
    [.tree 100 (.rm 1), .line "f" ["1"] 2 (.ins .start .stop), .line "f" ["1"] 2 (.del 2),
     .line "f" ["2"] 2 (.ins .start .stop)],
    [(2, "first".toUTF8), (2, "second".toUTF8)]⟩
  bad := bad + (← checkAfter s2 overrides)
  return bad

/- Diagnostic timing for the complete refresh continuation; no fixture writes. -/
def timed {α : Type} (label : String) (f : Unit → α) : IO α := do
  IO.println s!"begin {label}"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let ref ← IO.mkRef (f ())
  let a ← ref.get
  IO.println s!"{label}: {(← IO.monoMsNow) - start} ms"
  (← IO.getStdout).flush
  return a

/-- Cove's real files and history, with two virtual landings on its old tip.
No object, log or workspace file on disk is changed. -/
def coveResolveChecks (st : FState) (R : Rd) (ob lb : ByteArray) (W : WorkspaceB)
    (pa pb : List String) : IO Nat := do
  IO.println "building Cove stale-resolve fixture"
  (← IO.getStdout).flush
  let n := R.main.back!
  let wa := W.map fun (p,b) => (p, if p == pa then b ++ "footcheck_p6 stale a\n".toUTF8 else b)
  let ca := st.nextChange
  let oa := snapshotObjRd R (mkWorkspaceB wa) (some n) "footcheck_p6_a" "stale a" [pb]
  let .ok (sa0, _) := st.doSnapshotB wa (some n) "footcheck_p6_a" "stale a" [pb]
    | throw (IO.userError "Cove first stale submit failed")
  let .ok sa := sa0.extend [] [(Record.codec Codec.bytes).enc (.land ca)]
    | throw (IO.userError "Cove first stale land failed")
  let A := PreviewRd.result R oa
  let wb := W.map fun (p,b) => (p, if p == pb then b ++ "footcheck_p6 stale b\n".toUTF8 else b)
  let cb := sa.nextChange
  let ob_ := snapshotObjRd A (mkWorkspaceB wb) (some n) "footcheck_p6_b" "stale b" [pa]
  let .ok (sb0, _) := sa.doSnapshotB wb (some n) "footcheck_p6_b" "stale b" [pa]
    | throw (IO.userError "Cove second stale submit failed")
  let .ok sb := sb0.extend [] [(Record.codec Codec.bytes).enc (.land cb)]
    | throw (IO.userError "Cove second stale land failed")
  let B := PreviewRd.result A ob_
  let .ok (_,r) := ReportRd.report B cb | throw (IO.userError "Cove stale report failed")
  let mut bad ← note "Cove two-base landings are stale" (r.flags.contains .stale)
  let rows := rowOf cb r.flags
  IO.println s!"Cove dependency IDs descending {descendingEdges (ReplyRd.edges B)}"
  let files := RefreshRd.viewFilesAnyB B none
  let ob2 := ob ++ (frames [cobjC.enc oa,cobjC.enc ob_]).toByteArray
  let lb2 := lb ++ (writeRecords Codec.bytes
    [.submit (objHash (cobjC.enc oa)), .land ca, .submit (objHash (cobjC.enc ob_)), .land cb]).toByteArray
  for json in [false,true] do
    let inp : Mochi.Remote.InputB := { files, base := (Base.head (frontierRd B)).render.toUTF8 }
    let req := Mochi.Remote.ReqB.agent (.resolve [s!"L{cb}"] "footcheck_p6_resolve" "" [pa,pb] json) inp
    IO.println s!"checking complete streamed stale resolve json={json}"
    (← IO.getStdout).flush
    let (got, growth, ms) ← measureActions fun _ =>
      (rrActions true (some rows) 123 B req).getD [.err "read resolve unexpectedly deferred\n"]
    IO.println s!"complete streamed stale resolve json={json}: {ms} ms; sampled peak resident increment {growth} kB (Rd.ofState sharing)"
    (← IO.getStdout).flush
    IO.println s!"checking reference stale resolve json={json}"
    (← IO.getStdout).flush
    let want := daemonPlan true (some rows) 123 req ⟨ob2,lb2,.ok sb⟩
    let plan := actionsPlan got
    bad := bad + (← note "Cove complete streamed stale resolve plan" (planData plan == planData want))
    bad := bad + (← note "Cove streamed resolve lands a batch" plan.batch.isSome)
  for json in [false,true] do
    let inp : Mochi.Remote.InputB := { files := W, base := (Base.change n).render.toUTF8 }
    let ws := "footcheck_p6_multi"
    IO.println s!"checking fork refusal for refresh json={json}"
    (← IO.getStdout).flush
    let got ← timed "Cove multihead refresh" fun _ => RefreshRd.tryPlan B rows 123 ws json inp
    let want := daemonPlan true (some rows) 123 (.agent (.refresh ws json) inp) ⟨ob2,lb2,.ok sb⟩
    bad := bad + (← note "Cove fork cannot refresh" (got.isNone && refusedRefresh want json))
  return bad

def run (dir ws : String) : IO UInt32 := do
  IO.println "footcheck_p6: streamed refresh and stale-resolve plans, plus read components"
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let .ok st := FState.loadB ob lb | throw (IO.userError "store load failed")
  IO.println s!"loaded {st.storeOrder.size} changes"
  (← IO.getStdout).flush
  let R := Rd.ofState st
  let files ← walkB (System.FilePath.mk ws) []
  let W := mkWorkspaceB files
  let some edited := (W.find? fun x => (x.1.getLast?.getD "").endsWith ".md").or W.head?
    | throw (IO.userError "need a file for the one-line edit")
  let changed := W.map fun (p, b) =>
    (p, if p == edited.1 then b ++ "footcheck_p4 read-driven snapshot\n".toUTF8 else b)
  let mut bad ← unitChecks
  bad := bad + (← note "hotGate" (hotGateRd R == hotGate st))
  bad := bad + (← note "frontier" (frontierRd R == st.frontier))
  bad := bad + (← note "head base" (baseOnRd R (.head st.frontier) == baseOn st (.head st.frontier)))
  bad := bad + (← note "stale head base" (baseOnRd R (.head [0]) == baseOn st (.head [0])))
  let keys := (st.head.toList.filterMap fun (p, _) => match p with
    | ["f", s] => s.toNat?
    | _ => none).toArray
  if keys.size < 50 then throw (IO.userError "need 50 file keys")
  let mut random : UInt64 := 270404
  for _ in [:50] do
    random := random * 6364136223846793005 + 1442695040888963407
    let f := keys[random.toNat % keys.size]!
    let norm := fun r : Option (List (Nat × ByteArray)) => r.map (List.map BA.entL)
    bad := bad + (← note s!"head lines {f}" (norm (headLinesARd R f) == norm (st.headView.fileLinesA f)))
  let (headObj, peak, ms) ← measureSnapshot fun _ => snapshotHeadRd R changed "footcheck_p4" "one-line edit" []
  IO.println s!"head snapshot {ms} ms; sampled peak resident increment {peak} kB (Rd.ofState sharing)"
  (← IO.getStdout).flush
  bad := bad + (← note "head snapshot" (sameObj headObj
    (st.headView.snapshotB changed st.nextChange st.frontier ⟨"footcheck_p4", "one-line edit"⟩ st.nextId [])))
  if R.main.size < 2 then throw (IO.userError "need an older landed base")
  let i := R.main[R.main.size - 2]!
  bad := bad + (← note "change base" (baseOnRd R (.change i) == baseOn st (.change i)))
  let (o, peak, ms) ← measureSnapshot fun _ => snapshotOnRd R i changed "footcheck_p4" "older base" []
  IO.println s!"older-base snapshot {ms} ms; sampled peak resident increment {peak} kB (Rd.ofState sharing)"
  (← IO.getStdout).flush
  bad := bad + (← note "older-base snapshot" (sameObj o
    ((st.changeView i).snapshotB changed st.nextChange [i] ⟨"footcheck_p4", "older base"⟩ st.nextId [])))
  bad := bad + (← note "typed fields" (fieldStatusRd R (some i) changed == fieldStatusB st (some i) changed))
  bad := bad + (← note "undecided" (undecidedRd R (some i) [] == undecided st (some i) []))
  for on in [none, some i, some (R.nextChange + 10)] do
    let some got := trySnapshotActionsRd R changed on "footcheck_p4" "actions" []
      | throw (IO.userError "unexpected existing snapshot hash")
    bad := bad + (← note "snapshot actions" (resultData got ==
      resultData ((st.doSnapshotB changed on "footcheck_p4" "actions" []).map (·.2))))
  let p4a := p4OnRd R changed (some i)
  let p4b := p4OnB st changed (some i)
  bad := bad + (← note "P4 rebase" (eqWB p4a.1 p4b.1 && p4a.2 == p4b.2))
  let .ok (st2, _) := st.doSnapshotB changed none "footcheck_p4" "one-line edit" []
    | throw (IO.userError "reference one-line landing failed")
  for p in treePath :: headObj.edits.map (·.key) ++ [["missing"]] do
    bad := bad + (← note "updated head snapshot" (sameRC (LandState.snapshot R headObj p) (st2.snapAt headObj.id p)))
  let headHash := objHash ((cobjB.enc headObj ByteArray.empty).toList)
  let A := PreviewRd.result R headObj
  let R2 := Rd.ofState st2
  bad := bad + (← note "Cove updated metadata" (A.main == R2.main && A.storeOrder == R2.storeOrder &&
    A.nextId == R2.nextId && A.nextChange == R2.nextChange && A.headIs == R2.headIs))
  bad := bad + (← note "Cove updated hash membership" (A.hasObj headHash == R2.hasObj headHash))
  bad := bad + (← note "Cove updated log" (A.log == R2.log))
  for p in treePath :: headObj.edits.map (·.key) ++ [["missing"]] do
    bad := bad + (← note "Cove updated head" (sameRC (A.head p) (R2.head p)))
    bad := bad + (← note "Cove updated writers" (A.writers p == R2.writers p))
    for j in [R.main[0]!, R.main.back!, headObj.id] do
      bad := bad + (← note "Cove preserved snapshot" (sameRC (A.snap j p) (R2.snap j p)))
  IO.println "post-landing reads checked; checking report"
  (← IO.getStdout).flush
  bad := bad + (← note "Cove read-driven hot report" (reportData (ReportRd.report A headObj.id) ==
    reportData ((hotRep st2 headObj.id).map fun (_, c, r) => (c, r))))
  let .ok (c, r) := ReportRd.report A headObj.id | throw (IO.userError "read-driven report failed")
  let oldF := buildWithInventory (st.objs.objs.map Prod.fst) R ({} : Need)
  for json in [false, true] do
    let (gotReply, growth, ms) ← measureActions fun _ =>
      PreviewRd.replyFresh needReply replyF oldF R headObj ({} : Input) json "footcheck_p6" "footcheck_p6"
        (fun _ _ => ([], [], 0)) [] false
    IO.println s!"virtual footprint reply json={json}: {ms} ms; sampled peak resident increment {growth} kB (Rd.ofState sharing)"
    (← IO.getStdout).flush
    let wantReply := landReplyOfO ({} : Input) json "footcheck_p6" "footcheck_p6" headObj.id noExtra [] false (.ok (st2, c, r))
    bad := bad + (← note "Cove virtual footprint reply" (gotReply.map actionData == wantReply.map actionData))
  for json in [false, true] do
    let inp : Mochi.Remote.InputB := { files := W, base := (Base.change R.main.back!).render.toUTF8 }
    let req := Mochi.Remote.ReqB.agent (.refresh "footcheck_p6" json) inp
    IO.println s!"checking complete streamed refresh json={json}"
    (← IO.getStdout).flush
    let (acts, growth, ms) ← measureActions fun _ =>
      (rrActions true (some []) 123 A req).getD [.err "read refresh unexpectedly deferred\n"]
    IO.println s!"complete streamed refresh json={json}: {ms} ms; sampled peak resident increment {growth} kB (Rd.ofState sharing)"
    (← IO.getStdout).flush
    IO.println s!"checking reference refresh json={json}"
    (← IO.getStdout).flush
    let want := daemonPlan true (some []) 123 req ⟨ByteArray.empty, ByteArray.empty, .ok st2⟩
    bad := bad + (← note "Cove complete streamed refresh plan" (planData (actionsPlan acts) == planData want))
  IO.println "virtual footprint reply checked"
  (← IO.getStdout).flush
  let pre := fun j => if j == st.nextChange then some st else none
  let base := Base.head st.frontier
  let got := priorLandingRd R2 pre "footcheck_p4" "one-line edit" base changed
  bad := bad + (← note "Cove exact retry selector" (RetryRd.find A "footcheck_p4" "one-line edit" base changed == some (some headObj.id)))
  let want := priorLandingWB st2 pre "footcheck_p4" "one-line edit" base changed
  bad := bad + (← note "retry candidate equality" (got == want))
  bad := bad + (← note "retry recognizes first landing" (got == some st.nextChange))
  let some other := W.find? (fun x => x.1 != edited.1 && !(x.1.getLast?.getD "").endsWith ".lean" &&
      (let e := x.1.getLast?.getD ""; e.endsWith ".md" || e.endsWith ".txt" || e.endsWith ".c" || e.endsWith ".ml" || e.endsWith ".mli"))
    | throw (IO.userError "need a second untyped Cove file for stale resolve")
  bad := bad + (← coveResolveChecks st R ob lb W edited.1 other.1)
  IO.println s!"process peak {(← memoryKB "VmHWM:")} kB"
  IO.println s!"mismatches {bad} (streamed refresh and stale resolve; explicit fallbacks remain)"
  return if bad == 0 then 0 else 1

def profileRefresh (dir ws : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  let .ok st := FState.loadB ob lb | throw (IO.userError "store load failed")
  let R := Rd.ofState st
  let W := mkWorkspaceB (← walkB (System.FilePath.mk ws) [])
  let some edited := W.find? fun x => (x.1.getLast?.getD "").endsWith ".md"
    | throw (IO.userError "need Markdown file")
  IO.println s!"loaded {R.storeOrder.size}; nextId {R.nextId}; files {W.length}"
  (← IO.getStdout).flush
  let changed := W.map fun (p,b) => (p, if p == edited.1 then b ++ "footcheck_p4 read-driven snapshot\n".toUTF8 else b)
  let o ← timed "head object" fun _ => snapshotObjRd R (mkWorkspaceB changed) none "footcheck_p4" "one-line edit" []
  IO.println s!"head edits {o.edits.length}; texts {o.texts.length}"
  let A ← timed "head overlay" fun _ => PreviewRd.result R o
  let n := R.main.back!
  let h := o.id
  let _ ← timed "read gate" fun _ => readGate A
  let _ ← timed "frontier" fun _ => frontierRd A
  let _ ← timed "base undecided" fun _ => undecidedRd A (some n) []
  let _ ← timed "head undecided" fun _ => undecidedRd A (some h) []
  let o2 ← timed "refresh object" fun _ => snapshotObjRd A (mkWorkspaceB W) (some n) "footcheck_p6" "refresh" []
  IO.println s!"refresh edits {o2.edits.length}; texts {o2.texts.length}"
  let B ← timed "refresh overlay" fun _ => PreviewRd.result A o2
  let _ ← timed "refresh report" fun _ => ReportRd.report B o2.id
  let files ← timed "checkout" fun _ => RefreshRd.viewFilesAnyB B none
  let _ ← timed "conflicts" fun _ => RefreshRd.conflictFilesRead B
  let _ ← timed "changed paths" fun _ => RefreshRd.changedIndexed (ReplyRd.view A (some n)) (ReplyRd.view A (some h))
  let _ ← timed "sync actions" fun _ => RefreshRd.syncActsB "ws/footcheck_p6" W files
  let _ ← timed "open hints" fun _ => RefreshRd.openItems A [] "footcheck_p6"
  return 0

structure MappedTables where
  ops : OpTable
  anc : Std.HashMap Nat NSet
  deps : Std.HashMap Nat (List Nat)
  writers : Std.HashMap Path (List Nat)
  main : Array Nat
  keys : Array Path

/-- The per-change metadata the mapped reader needs, one compact object at a
time (the same construction P1's check uses; no state is built). -/
def mappedTables (om xm : Mochi.Disk.Mmap) (lb : ByteArray) : IO MappedTables := do
  let mut rows := #[]
  let mut order := #[]
  let mut anc : Std.HashMap Nat NSet := {}
  let mut deps : Std.HashMap Nat (List Nat) := {}
  let mut writers : Std.HashMap Path (List Nat) := {}
  for n in [0:xm.u64 8 / 3] do
    let i := Mochi.Disk.cellM xm (3 * n)
    let some o := Mochi.Disk.changeAtMS om xm i | throw (IO.userError s!"missing object {i}")
    order := order.push o.id
    if let some e := o.edits.head? then rows := rows.push (e.id, o.id)
    anc := ancStep anc o
    deps := deps.insert o.id o.deps
    for p in (o.edits.map (·.key)).eraseDups do
      writers := writers.insert p (o.id :: writers.getD p [])
  writers := writers.toList.foldl (fun m (p, cs) => m.insert p cs.reverse) {}
  let keys := writers.toList.map (·.1) |>.toArray
  let opTable : OpTable := ⟨rows, order.toList, {}⟩
  return ⟨opTable, anc, deps, writers, (Mochi.Disk.mainD lb).toArray, keys⟩

/-- C31-G7: the same refresh terms, with the reads answered by the **mapped
tables** instead of a loaded state. Run it beside `--profile-refresh` on one
store: the difference per term is what the mapped reads cost, which is the one
gate left before production can default to the mapped daemon (a mapped refresh
must come within about 1.2 times the loaded one). -/
def profileRefreshMapped (dir out ws : String) : IO UInt32 := do
  let ob ← IO.FS.readBinFile s!"{dir}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{dir}/.mochi/log"
  IO.FS.createDirAll out
  unless ← (System.FilePath.mk s!"{out}/kc").pathExists do
    let t0 ← IO.monoMsNow
    let ix := Mochi.Disk.ixL ob lb
    IO.FS.writeBinFile s!"{out}/index" (Mochi.Disk.encIx ix)
    let om ← Mochi.Disk.Mmap.open s!"{dir}/.mochi/objects"
    let xm ← Mochi.Disk.Mmap.open s!"{out}/index"
    let T ← mappedTables om xm lb
    let (kc,kb,wi,wc) := Mochi.Disk.writersTabsF T.writers 4096
    IO.FS.writeBinFile s!"{out}/kc" (Mochi.Disk.encTM Mochi.Disk.tabMagic kc)
    IO.FS.writeBinFile s!"{out}/kb" kb.toByteArray
    IO.FS.writeBinFile s!"{out}/wi" (Mochi.Disk.encIx wi)
    IO.FS.writeBinFile s!"{out}/wc" (Mochi.Disk.encTM Mochi.Disk.tabMagic wc)
    IO.println s!"prepared {ix.length} changes, {T.keys.size} keys in {(← IO.monoMsNow) - t0} ms"
  let t1 ← IO.monoMsNow
  let om ← Mochi.Disk.Mmap.open s!"{dir}/.mochi/objects"
  let xm ← Mochi.Disk.Mmap.open s!"{out}/index"
  let small ← match Mochi.Foot.bootScan ob lb with
    | .error e => throw (IO.userError e)
    | .ok s => pure s
  let get := Mochi.Disk.changeAtMS om xm
  let D : Mochi.Disk.RdTables := {
    objects := om, index := xm
    keyCells := ← Mochi.Disk.Mmap.open s!"{out}/kc"
    keyBytes := ← Mochi.Disk.Mmap.open s!"{out}/kb"
    writerIndex := ← Mochi.Disk.Mmap.open s!"{out}/wi"
    writerCells := ← Mochi.Disk.Mmap.open s!"{out}/wc"
    buckets := 4096, base := small.storeOrder.size, small
    locs := Mochi.Disk.objLocs ob
    owners := Mochi.Disk.ownRowsScan get small.storeOrder.toList
    mono := Mochi.Disk.monoTexts get small.storeOrder.toList }
  let tx ← try pure (some (← Mochi.Disk.Mmap.open s!"{out}/text-index")) catch _ => pure none
  IO.println s!"open tables: {(← IO.monoMsNow) - t1} ms (text index {tx.isSome})"
  -- the daemon's own reader over those tables (`preparedStoreText`), so this
  -- profile measures what a mapped request measures, not a check's reader
  let R ← timed "mapped reader" fun _ => (Mochi.Foot.preparedStoreText D tx).reads
  let W := mkWorkspaceB (← walkB (System.FilePath.mk ws) [])
  let some edited := W.find? fun x => (x.1.getLast?.getD "").endsWith ".md"
    | throw (IO.userError "need Markdown file")
  IO.println s!"mapped {R.storeOrder.size} changes; nextId {R.nextId}; files {W.length}"
  (← IO.getStdout).flush
  let changed := W.map fun (p,b) =>
    (p, if p == edited.1 then b ++ "footcheck_p6 mapped refresh\n".toUTF8 else b)
  let o ← timed "head object" fun _ => snapshotObjRd R (mkWorkspaceB changed) none "footcheck_p6" "one-line edit" []
  IO.println s!"head edits {o.edits.length}; texts {o.texts.length}"
  let A ← timed "head overlay" fun _ => PreviewRd.result R o
  let n := R.main.back!
  let h := o.id
  let _ ← timed "read gate" fun _ => readGate A
  let _ ← timed "frontier" fun _ => frontierRd A
  let _ ← timed "base undecided" fun _ => undecidedRd A (some n) []
  let _ ← timed "head undecided" fun _ => undecidedRd A (some h) []
  let o2 ← timed "refresh object" fun _ => snapshotObjRd A (mkWorkspaceB W) (some n) "footcheck_p6" "refresh" []
  IO.println s!"refresh edits {o2.edits.length}; texts {o2.texts.length}"
  let B ← timed "refresh overlay" fun _ => PreviewRd.result A o2
  let _ ← timed "refresh report" fun _ => ReportRd.report B o2.id
  let files ← timed "checkout" fun _ => RefreshRd.viewFilesAnyB B none
  let _ ← timed "conflicts" fun _ => RefreshRd.conflictFilesRead B
  let _ ← timed "changed paths" fun _ => RefreshRd.changedIndexed (ReplyRd.view A (some n)) (ReplyRd.view A (some h))
  let _ ← timed "sync actions" fun _ => RefreshRd.syncActsB s!"ws/{ws}" W files
  let _ ← timed "open hints" fun _ => RefreshRd.openItems A [] "footcheck_p6"
  IO.println s!"process peak {(← memoryKB "VmHWM:")} kB"
  return 0

end LandReadCheck

def LandReadCheck.main (args : List String) : IO UInt32 := do
  match args with
  | [dir, ws, "--profile-refresh"] => LandReadCheck.profileRefresh dir ws
  | [dir, out, ws, "--profile-refresh-mapped"] => LandReadCheck.profileRefreshMapped dir out ws
  | [dir, ws] => LandReadCheck.run dir ws
  | _ =>
    IO.eprintln "usage: footcheck_p6 STORE WORKSPACE [--profile-refresh] | STORE TABLES WORKSPACE --profile-refresh-mapped"
    return 1
