import Mochi.Shell.Upload
import Mochi.Remote.PublicationStore
import Mochi.Shell.Build
import Mochi.Foot.CheckoutDelta
import Mochi.Shell.CoordIO
import Mochi.Remote.ResolveRefusalPacked
import Mochi.Remote.ResolveReplyEffectPacked
import Mochi.Remote.LandBase
import Mochi.Remote.ResolveSidesRd
import Mochi.Remote.WorkspaceDiff
import Mochi.Disk.BootLocated
import Mochi.Disk.LocatedDense
import Mochi.Foot.ReaderIxFuse
import Mochi.Disk.BootVerifyText
import Mochi.Impl.Agent.Overlap
import Mochi.Disk.BootTexts
import Mochi.Remote.ReplanViews
import Mochi.Remote.ReplanDeadline
import Mochi.Remote.CheckedMerge
import Mochi.Foot.RequiredMergeQuery
import Mochi.Remote.ReplanViewsLoaded
import Mochi.Remote.ReplanViewsU
import Mochi.Remote.LandGuardPost
import Mochi.Remote.ReplanPacketB
import Mochi.Remote.LandTransport
import Mochi.Remote.LoadedStatus
import Mochi.Remote.CliRead
import Mochi.Remote.CliGet
import Mochi.Foot.CliRead
import Mochi.Foot.LogAll
import Mochi.Foot.ConflictsRead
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
import Mochi.Remote.PullRanges
import Mochi.Remote.Http
import Mochi.Remote.TextGate
import Mochi.Remote.TreeGate
import Mochi.Remote.TreeGateEarly
import Mochi.Foot.LivePathsTab
import Mochi.Remote.RepairGate
import Mochi.Remote.RepairParallel
import Mochi.Foot.RepairGuarded
import Mochi.Foot.CachedRepair
import Mochi.Foot.RequestHeads
import Mochi.Foot.RefreshFramed
import Mochi.Foot.PackedColumns
import Mochi.Foot.RunColumns
import Mochi.Foot.FlatBootKeys
import Mochi.Foot.FlatParent
import Mochi.Foot.LandTable
import Mochi.Foot.UntouchedPlan
import Mochi.Foot.ReportFlagsThin
import Mochi.Foot.UntouchedKeys
import Mochi.Foot.ResolveSnapshots
import Mochi.Foot.ResolveAdmission
import Mochi.Foot.BoundedReadPlan
import Mochi.Foot.SearchOwnerMemo
import Mochi.Foot.AttemptMemo
import Mochi.Foot.PatchFlatLand
import Mochi.Foot.UFlatRetry
import Mochi.Foot.ReplyTabPlan
import Mochi.Foot.LandTreeMemo
import Mochi.Foot.LandTextCache
import Mochi.Foot.EverydayIndexed
import Mochi.Foot.RefreshFlatPlan
import Mochi.Foot.RefreshRetreatPlan
import Mochi.Foot.MappedRefreshTree
import Mochi.Foot.ConflictsDrops
import Mochi.Foot.PrepareResolve
import Mochi.Foot.PlainCheckout
import Mochi.Foot.MergedCached
import Mochi.Foot.PublicationRows
import Mochi.Foot.EverydayBasis
import Mochi.Foot.FullStatusBasis
import Mochi.Foot.IndexedConflictStatus
import Mochi.Foot.ForkFlags
import Mochi.Foot.RecoverRows
import Mochi.Foot.CheckoutPrefix
import Mochi.Foot.CheckoutSaved
import Mochi.Impl.Agent.ProjectGuard
import Mochi.Foot.NoTreeReply
import Mochi.Foot.QueueBytes
import Mochi.Foot.ReadPlan
import Mochi.Foot.ForgeAllRead
import Mochi.Foot.SpecialRead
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
import Mochi.Remote.LoadedFlags
import Mochi.Remote.LoadedReplay
import Mochi.Remote.PlanX
import Mochi.Remote.PlanXH
import Mochi.Remote.PlanXK
import Mochi.Remote.PlanXKB
import Mochi.Remote.Limits
import Mochi.Remote.MappedWriter
import Mochi.Remote.MappedRetry
import Mochi.Remote.HotRefresh
import Mochi.Foot.CheckoutMergePacked
import Mochi.Remote.Projects
import Mochi.Shell.Store
import Mochi.Shell.WsNewGuard
import Mochi.Shell.FootRead
import Mochi.Shell.FlatBoot
import Mochi.Shell.FlatBootStamp
import Mochi.Foot.FlatBootPacket
import Mochi.Foot.FlatPacketRefs
import Mochi.Foot.PackedKeys
import Mochi.Foot.LandAdmission
import Mochi.Foot.SavedBasis
import Mochi.Foot.BasisPacket
import Mochi.Foot.AfterLookup
import Std.Time
import Std.Async.Timer
import Std.Sync.Mutex
import Std.Sync.Channel
import Mochi.Remote.WireB
import Mochi.Remote.Rix
import Mochi.Remote.Flat
import Mochi.Remote.FlatReads
import Mochi.Remote.Bix
import Mochi.Remote.PlanChild
import Mochi.Remote.DaemonReplyB
import Mochi.Remote.PlanReplyBWire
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

open Mochi.Impl Mochi.Impl.Cli Mochi.Remote

/-- The most a request may carry (a workspace walk). -/
def maxBody : Nat := 1024 * 1024 * 1024

/-- Read one HTTP request from standard input: its head and body. -/
partial def readRequest : IO (Except Bytes (Http.Head × Bytes)) := do
  let stdin ← IO.getStdin
  -- byte by byte up to the blank line (`read` waits for all it asks for), then exactly the body
  let rec readHead (acc : ByteArray) : IO (Option (Nat × ByteArray)) := do
    if acc.size ≥ 4 then
      if let some n := Http.headEnd (acc.extract (acc.size - 4) acc.size).toList then
        return some (acc.size - 4 + n, acc)
    if acc.size > 65536 then return none
    let chunk ← stdin.read 1
    if chunk.isEmpty then return none
    readHead (acc ++ chunk)
  let some (n, acc) ← readHead ByteArray.empty | return .error (Http.response 400 "text/plain" "bad request\n".toUTF8.toList)
  let some h := Http.parseHead (acc.extract 0 n).toList | return .error (Http.response 400 "text/plain" "bad request\n".toUTF8.toList)
  if h.contentLength > maxBody then return .error (Http.response 413 "text/plain" "too large\n".toUTF8.toList)
  let mut body := acc.extract n acc.size
  while body.size < h.contentLength do
    let chunk ← stdin.read (h.contentLength - body.size).toUSize
    if chunk.isEmpty then break
    body := body ++ chunk
  if body.size < h.contentLength then return .error (Http.response 400 "text/plain" "short body\n".toUTF8.toList)
  return .ok (h, (body.extract 0 h.contentLength).toList)

def send (b : Bytes) : IO Unit := do
  let out ← IO.getStdout
  out.write b.toByteArray
  out.flush

open Mochi.Remote.Publication (Receipt preflight writer Admission)

/-- Interpret the process machine: system calls with `sys`; a delivery
performs the plan's server messages and sends the response; a failure sends
its response. -/
partial def interp (policy : Admission) (mk : Bytes → Bytes → Plan) (rt : Http.Route) (s : PState)
    (render : Resp → Bytes := Http.render rt) (request : Option ReqB := none)
    (receipt : Option Receipt := none)
    (recovered : Option (Thunk (Except String Mochi.Foot.StoreRd)) := none) : IO UInt32 :=
  match pNext mk s with
    | .call x k => do interp policy mk rt (k (← sys x)) render request receipt recovered
    | .emit (.recovered o l) k =>
      let store := Thunk.mk fun _ =>
        (Mochi.Impl.Fast.FState.load (frames o) (frames l)).map Mochi.Foot.StoreRd.ofState
      interp policy mk rt k render request receipt (some store)
    | .emit _ k => interp policy mk rt k render request receipt recovered
    | .recv b k => do
      let some req := request | return 1
      let some store := recovered | return 1
      policy.commit (writer req) store b (0,0) receipt
        (fun r => do send (render r); return 1)
        (fun _ => interp policy mk rt k render request receipt none)
    | .deliver p k => do
      discard <| performAll p.server
      send (render p.reply)
      interp policy mk rt k render
    | .fail r => do send (render r); return 1
    | .done => return 0

def oneShot : IO UInt32 := do
  let policy ← Admission.openStore
  match ← readRequest with
  | .error resp => send resp; return 1
  | .ok (h, body) =>
    -- Same CLI GET dispatch and reply builders as the loaded accept loop.
    -- Use the process machine, so recovery precedes even a read-only reply.
    if let some target := CliGet.target h then
      unless ← (mochiDir : System.FilePath).isDir do
        send (CliGet.render (.fail "the server has no store\n")); return 1
      let lock ← lockStore
      try
        return ← interp policy (CliGet.plan target) (.forge .files) pInit CliGet.render
      finally
        if let some l := lock then unlockStore l
    if h.method == "GET" && h.target == "/api/publication" then
      send (Http.render (Http.text 200 policy.response) (.fail "")); return 0
    if h.method == "GET" && h.target == "/api/checked-merge" then
      send (Http.render (Http.text 200 "mochi checked merge 2\n") (.fail "")); return 0
    -- C27-R-project-id: the project's own identity, so a client can tell one project
    -- from another BEFORE it writes (C27-R-cross-project-land). It is the hash of change
    -- 1's object, read from the log's first `submit` record: store-derived, so nobody
    -- types it and nobody can mistype it, and `projectId_stable` proves it does not change
    -- as the project grows. No lock and no recovery: the first frame is long since
    -- durable, and a torn tail cannot affect the first record.
    if h.method = "GET" ∧ (h.target.splitOn "?").headD "" = "/api/project" then
      unless ← (mochiDir : System.FilePath).isDir do
        send (Http.render (Http.text 503 "the server has no store\n") (.fail "")); return 1
      let lb ← try IO.FS.readBinFile logFile catch _ => pure ByteArray.empty
      match Mochi.Impl.Agent.ProjectGuard.projectId lb.toList with
      | some pid => send (Http.render (Http.text 200 (pid ++ "\n")) (.fail "")); return 0
      | none =>
        send (Http.render (Http.text 404 "this store has no landed change to identify it by\n")
          (.fail ""))
        return 1
    if let some n := WorkspaceDiff.target h.method h.target then
      unless ← (mochiDir : System.FilePath).isDir do
        send (WorkspaceDiff.basisResponse (.fail "the server has no store\n")); return 1
      let lock ← lockStore
      let code ← interp policy (WorkspaceDiff.basisPlan n) (.forge .files) pInit WorkspaceDiff.basisResponse
      if let some l := lock then unlockStore l
      return code
    let rt := Http.route h body
    match Http.reqOf rt with
    | none => send (Http.render rt (.fail "")); return 0
    | some (.error m) => send (Http.render rt (.fail m)); return 1
    | some (.ok req) =>
      -- The proved source-text rule runs before entering the store protocol.
      if let some reply := Mochi.Remote.TextGate.refusal req then
        send (Http.render rt reply)
        return 1
      unless ← (mochiDir : System.FilePath).isDir do
        send (Http.render rt (.fail "the server has no store\n")); return 1
      -- Speculation before locking. Recovery and admission recheck the result.
      let receipt ← if policy.checked then do
          let st := Mochi.Impl.Fast.FState.loadB (← readArr objFile) (← readArr logFile)
          preflight (0,0) (writer (.other req)) (st.map Mochi.Foot.StoreRd.ofState)
        else pure none
      let some lock ← lockStore | send (Http.render rt (.fail "store busy\n")); return 1
      let lock := some lock
      if let .agent cmd _ := req then
        if let some acts ← Mochi.Shell.WsNewGuard.check
            (Mochi.Impl.Agent.WsNewGuard.adoptsTarget h.target) cmd then
          send (Http.render rt (.acts acts))
          if let some l := lock then unlockStore l
          return 1
      -- C31-R-join-gates: the one-shot path has its OWN coordination shortcut, and it
      -- ran before the plan pipeline that carries the merge refusal, so a legacy
      -- head-based resolve was answered by coordination ("unknown conflict F1") instead
      -- of being told it bypasses the pinned-tree merge check. `legacyHead` needs only
      -- the command and its base, both in hand here; the pinned half of the test needs
      -- the loaded state, so the decision itself stays where it was -- this only stops
      -- the shortcut pre-empting it, and `RequiredMerge.admitted` still has the last
      -- word on the plan below.
      if let .agent cmd@(.resolve _ _ intent ..) inp := req then
        if !Mochi.Foot.RequiredMerge.legacyHead cmd inp.base then
        if let some q := Mochi.Coord.request cmd (Mochi.Coord.targetToken h.target) then
          let input : InputB := {base := inp.base.toByteArray, files := inp.files.map fun (p,b) => (p,b.toByteArray)}
          if let some acts ← Mochi.Shell.CoordIO.onDisk q intent input then
            send (Http.render rt (.acts acts))
            if let some l := lock then unlockStore l
            return 0
      let ck := (← readArr (inStore Mochi.Crash.headF)).toList
      let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
      -- a resolve reads again what the landings it names read (C27-R-resolve-noread), as
      -- `serve` does: from the state of the bytes the plan is made on
      let flagged (state : Thunk (Except String Mochi.Impl.Fast.FState)) : Req := match req with
        | .agent cmd@(.resolve ..) inp => match state.get with
          | .ok st => .agent (Mochi.Impl.Agent.ACmd.withFlagReads st inp cmd) inp
          | .error _ => req
        | r => r
      let code ← interp policy (fun co cl =>
        let state := Thunk.mk fun _ => Mochi.Impl.Fast.FState.load co cl
        let r := flagged state
        let p := Mochi.Remote.ResolveSides.forReq r state
          (Mochi.Remote.RepairGate.guardLazy (Mochi.Remote.TreeGate.checkedReq r)
            (Mochi.Remote.RepairGate.baseReq r) state (planR now ck r co cl))
        let p := Mochi.Remote.ResolveRefusalGuard.guardReq r p
        let p := if p.batch.isSome then policy.plan (writer (.other req))
          (Thunk.mk fun _ => state.get.map Mochi.Foot.StoreRd.ofState) p else p
        let p := Mochi.Remote.ResolveReplyEffect.forReq r p
        let p := Mochi.Remote.LandBase.forReq r p
        match r with
        | .agent cmd inp =>
          if Mochi.Foot.RequiredMerge.mayPublish cmd then
            match state.get with
            | .ok st => Mochi.Foot.RequiredMerge.admitted
                (Mochi.Foot.RequiredMerge.stateRefusal st cmd inp.base inp.wsFacts.toByteArray) p
            | .error _ => p
          else p
        | _ => p) rt pInit (request := some (.other req)) (receipt := receipt)
      if let some l := lock then unlockStore l
      return code

/-! ## The daemon (`mochid serve`)

One process holds the store lock for its life, runs the proved daemon machine
`Remote.dNext` (boot, recovery, landings) on one worker thread, and answers
reads from the snapshot the machine last published (`Remote.planOn`), on one
thread per connection. The limits are `Remote.Limits` (`checkHead`, `admit`).
What only the shell can enforce (deadlines on reading a request, the time
and memory caps on planning, answering a read `503` at its soft deadline) is
done here and listed in `docs/TCB.md`: a cap that cannot be met stops the
daemon, which is safe by T10 (`daemon_run`) and is never done once a
landing's batch has begun (the cap applies only while the plan is computed,
before any system call for it).
-/

open Std.Async
open Mochi (Flag ChangeId)
open Mochi.Impl.Agent (mainOf extendRows bootRows loadRows PreK)

/-! ## The planning lane (C27-R-planlane)

Requests are planned concurrently on an immutable published bundle and committed
in one FIFO lane, which is `worker` as before. `Mochi.Remote.ParallelPlan` proves
this gives the serial FIFO's answers: `recheck_eq` for one request and
`runFIFO_eq_serial` for the whole ordered round, and `validatedWait_eq` for the
daemon state a validated plan enters. The shell's part of that is the publication
invariant those proofs assume, and it is the reason `Pub` exists:

* a bundle is **installed through this one reference**, after the machine has
  published its snapshot, and never edited afterwards;
* `gen` counts those installations, so it is monotone and (as the commit lane is
  the only writer) it names the whole bundle: `gen` equal means bundle equal,
  which is what `recheck`'s generation test needs;
* a plan reads nothing mutable: every input it has comes out of its pinned
  bundle, so the generation test covers all of them.

This is the `snapshots : Nat → SnapT` of `validatedWait_eq`, pinned rather than
ghostly: a candidate holds the bundle it planned on, so its plan stays the old
planner's plan on that generation however long it waited. -/

/-- An immutable published bundle: everything a plan is computed from, for one
publication generation. `rows`, `kept` and `tab` are the values the serial worker
read out of `d.flags`/`d.kept`/`d.tab` at the moment it planned; `S` is the
snapshot `planSnapT` of the machine state waiting at that moment. -/
structure Pub where
  gen : Nat
  S : SnapT
  /-- the flags table of `S` if it was already to hand (`rowsFor` with no replay);
  `none` means a request that needs it computes it (`withRows`, once per bundle) -/
  rows : Option (List (ChangeId × List Flag))
  kept : Option PreK
  tab : Option Mochi.Impl.Fast.TabI
  /-- Canonical byte-array workspaces for immutable numbered changes.
  At most four entries, together at most 128 MiB; never a history-sized cache.
  This memo is not an input to the speculative commit planner: its changing
  contents do not change any plan on this generation. -/
  statusBases : IO.Ref (List (Nat × Mochi.Impl.Fast.WorkspaceB))

/-- What a planning attempt produced for one request. `ws` is the `workspace new`
reply the worker answers without the machine (`wsNewOnB_eq`); `plan` is the plan
for the machine, with the request as prepared for it (a resolve's `withFlagReads`).
`capped` is an attempt its own child ended at a cap. `unplanned` means the lane
must plan it itself, exactly as before this change (no bundle yet, or a shape the
speculator does not handle). -/
inductive Cand where
  | ws (gen : Nat) (srv : List Action) (bytes : ByteArray)
  | plan (gen : Nat) (req : ReqB) (p : Plan)
  | capped (what : String)
  /-- SPEED/writer-dispatch: handed off to be re-planned OFF the lane and requeued. The
  lane must neither answer it nor plan it -- it simply moves on, and the job comes back
  with a fresh ticket (`replanOffLane`). -/
  | offLane
  | unplanned

instance : Nonempty Cand := ⟨.unplanned⟩

/-- For the journal line. -/
def Cand.name : Cand → String
  | .ws .. => "ws"
  | .plan .. => "plan"
  | .capped what => "capped-" ++ what
  | .offLane => "off-lane"
  | .unplanned => "none"

def Cand.gen? : Cand → Option Nat
  | .ws g .. => some g
  | .plan g .. => some g
  | _ => none

/-- Journal metadata only. Queue order here is by enqueue time with request id
as a tie breaker. The worker can select any ticket without consulting this map. -/
structure WriterTurn where
  id : Nat
  kind : String
  start : Nat
  phase : String
  since : Nat

def compareTicket (a b : Nat × Nat) : Ordering :=
  if a.1 == b.1 then compare a.2 b.2 else compare a.1 b.1

structure WriterWatch where
  waiting : Std.TreeMap (Nat × Nat) String compareTicket := {}
  current : Option WriterTurn := none

def WriterWatch.enqueue (w : WriterWatch) (ticket : Nat × Nat) (kind : String) : WriterWatch :=
  { w with waiting := w.waiting.insert ticket kind }

def WriterWatch.take (w : WriterWatch) (ticket : Nat × Nat) (kind : String) (now : Nat) : WriterWatch :=
  ⟨w.waiting.erase ticket, some ⟨ticket.2, kind, now, "dispatch", now⟩⟩

def WriterWatch.stage (w : WriterWatch) (name : String) (now : Nat) : WriterWatch :=
  { w with current := w.current.map fun t => { t with phase := name, since := now } }

/-- One line for the whole lane. A loaded worker may still be waiting for a
candidate before taking a turn. No request contents or workspace names. -/
def WriterWatch.sample (w : WriterWatch) (now budget : Nat) : Option String := do
  let oldest := w.waiting.minEntry?
  let waitMs := (oldest.map fun e => now - e.1.1).getD 0
  let elapsed := (w.current.map fun t => now - t.start).getD 0
  guard (max elapsed waitMs >= 30000)
  let active := match w.current with
    | some t => s!"writer_id={t.id} kind={t.kind} phase={t.phase} phase_ms={now - t.since}"
    | none => "writer_id=- kind=- phase=queue phase_ms=0"
  let head := match oldest with
    | some ((_,id),kind) => s!" oldest_id={id} oldest_kind={kind}"
    | none => ""
  return s!"writer-stall {active} writer_ms={elapsed} queued={w.waiting.size} oldest_ms={waitMs}{head} plan_budget_ms={budget}"

/-- The watchdog polls once a second and emits at most one line a minute
across all tickets, including a queue with no current writer. -/
def WriterWatch.poll (w : WriterWatch) (now next budget : Nat) : Nat × Option String :=
  if now < next then (next, none)
  else match w.sample now budget with
    | none => (now + 1000, none)
    | some msg => (now + 60000, some msg)

structure Job where
  /-- `?mochi-auto=1` on the request's target: one of OUR OWN automation jobs (the
  statement checker, the build-cache fill, auto-check, auto-join), not an agent (board
  SPEED). Two things follow from it and nothing else does: the job is held to `autoPool`
  slots of the planning pool, and a checkout whose only server action is the audit event
  may be answered off the commit lane. It is never a licence to skip a check: the lane
  decision still TESTS the plan it is about to act on. -/
  auto : Bool := false
  now : Nat
  /-- the request without its files (`ReqB.light`): its kind, cap refusal and table use -/
  req : Req
  /-- the request as decoded, its files byte arrays (`decodeReqB`) -/
  reqB : ReqB
  rt : Http.Route
  /-- when it was admitted (monotonic ms): its FIFO ticket's start, so the lane can
  say how much of its time was the queue (C27-R-concurrency: the journal `ms`
  includes that wait, and the planning cap excludes it) -/
  adm : Nat
  answer : IO.Promise ByteArray
  /-- the engine path the worker took, for the journal line -/
  path : IO.Ref String
  /-- C27-R-planlane: the speculative plan, computed on the bundle published when
  this request was admitted, while earlier tickets are still committing -/
  cand : IO.Promise Cand
  /-- how long that attempt took; written by the attempt before it resolves `cand` -/
  planMs : IO.Ref Nat
  /-- the commit lane's own phase times for the journal line (`queue_ms` and the rest) -/
  phase : IO.Ref String
  /-- Request-local analysis; populated only by this job's capped planning child. -/
  memo : IO.Ref Mochi.Remote.ReplanViews.Memo
  /-- Explicit adoption intent; never inferred from a caller's empty checkout. -/
  adoptWorkspace : Bool := false
  /-- A watchdog refusal is terminal, even if parent computation finishes before exit. -/
  refused : IO.Ref (Option String)
  /-- The exact heads of a joined tree checked before this request was sent. -/
  checkedHead : Option (List Nat) := none
  /-- Why this request was refused, for its journal line, or `none` if it was answered.
  Separate from `refused`, which the watchdog uses to make a refusal terminal: this one
  only records what to SAY, so setting it cannot change what the daemon does.

  C27's line said `outcome=answered` for every request that got a reply at all, and a
  refusal is a reply. Three production refusals in two days were read as successes
  because of it: a Mochi land and a Kensa resolve refused at the per-child cap, and a
  Kensa resolve refused for open conflicts, all logged `answered`. -/
  endedAs : IO.Ref (Option String)
  lease : Option Nat := none
  /-- Enqueue time (zero until sent) and the request id, known before planning. -/
  journalTicket : Nat × Nat := (0,0)
  durable : IO.Ref Bool
  mappedPlan : Option (Nat × ReqB × Mochi.Remote.PlanReplyB.Packed) := none
  /-- A complete checkout still needs the writer's ownership check and audit. -/
  checkout : Option (Nat × List Action × ByteArray) := none
  /-- First refresh's planning and queue time, only on its single retry. -/
  hotPrior : Option (Nat × Nat) := none
  /-- Only a first mapped refresh can wake its handler for replacement.
  The payload is time in the first queue. No plan is sent back. -/
  mappedRetry : Option (IO.Promise Nat) := none
  /-- C31-R-wsnew-delta: the manifest a compact checkout sent, the paths and
  text ids the client already holds. A checkout carrying one is answered with
  only the files whose ids differ here; without one the plan is the one that
  was there before, which `PlainCheckout.wsDelta_all` is about. -/
  clientRows : Option (List (List String × Option (List Nat))) := none
  /-- SPEED/writer-dispatch: set when this job has ALREADY been re-planned off the lane
  once, with (plan_ms, queue_ms) of the attempt before it -- the same role `hotPrior`
  plays for a hot refresh, kept separate so that path is untouched.

  A candidate whose generation no longer matches the installed bundle used to be planned
  again INSIDE the writer turn, so every request whose bundle moved while it queued paid
  a full plan on the serial lane: on the box to 2026-12-24, plans of about 155 s with
  queue_ms of 139-274 s behind them, and one resolve holding the lane 742 s for a write of
  0 ms. It is now re-planned off the lane and requeued, as a hot refresh is. Bounded twice
  over: at most ONE hand-off per request, PROVED by `HotRefresh.retry_once` and
  `retry_budget`, with `moved_again` for what follows; and the budget is
  `HotRefresh.remaining limit job.adm`, measured against the ORIGINAL admission, so a
  requeued job's remaining time only shrinks and it cannot cycle. -/
  offLanePrior : Option (Nat × Nat) := none
  receipt : Option Receipt := none
  permit : Option Admission.Permit := none

/-- A request in flight, for its journal line (C27): its kind, when it started
(monotonic ms), resident memory then and the most seen since (bytes, sampled
by the watchdog every 100 ms), the most requests in flight at once, and
whether the whole-request memory cap applies to it (reads; a landing is capped
while it is planned, never once its batch is being written). -/
structure ReqRec where
  kind : String
  t0 : Nat
  rss0 : Nat
  peak : Nat
  concurrent : Nat
  capped : Bool
  /-- the workspace it names, for attributing an incident to one (C27-R-refreshcost) -/
  ws : String := ""
  readFailure : Option String := none
  trace : String := ""
  slotMs : Nat := 0
  arrived : Option Nat := none
  bodyMs : Nat := 0

/-- The flagged landings of `main`'s first `m` landings (`Agent.flagTab`), kept
for the snapshot whose log had `ll` bytes hashing to `lh`. The daemon keeps one
in memory and in `.mochi-flags` next to the store, so `conflicts`, `resolve`
and refresh read it instead of replaying the store (`planOnGT_eq`, `planOnGI_itemsC`). -/
structure FlagsKept where
  ll : Nat
  lh : UInt64
  m : Nat
  rows : List (ChangeId × List Flag)
  deriving BEq

structure Occupancy where
  total : Nat := 0
  automation : Nat := 0
  deriving Inhabited, DecidableEq

structure Daemon where
  policy : Admission
  /-- Diagnostic only: repeated stale dirty-tree repairs in this daemon session.
  The commit lane is the sole writer; a landed land/resolve clears the count. -/
  repairRefusals : IO.Ref (Std.HashMap String Nat)
  L : Limits
  tok : Option String
  load : Std.Mutex Load
  snap : IO.Ref (Option SnapT)
  jobs : Std.CloseableChannel Job
  writerWatch : IO.Ref WriterWatch
  restartPending : Std.Mutex Bool
  mappedQ : Std.Mutex (MappedWriter.Queue Job)
  mappedWake : Std.CloseableChannel Unit
  /-- Tickets issued and served for planning a landing ahead of the writer (`withPlanTurn`). -/
  planTurn : Std.Mutex (Nat × Nat)
  /-- C27-R-planlane: the planning attempts running now, id ↦ when it started
  (monotonic ms), resident memory then, its job, and whether it is in a child.
  This replaces the single `planning` slot, which could only describe one attempt
  (C27-R-concurrency: "per-attempt accounting"). An attempt in a child has its own
  caps (`planChild`), so the watchdog does not stop the daemon for it. -/
  attempts : IO.Ref (Std.HashMap Nat (Nat × Option Nat × Job × Bool × Nat × Option String))
  /-- plan in a child; always true since C31-R-one-serve -/
  child : Bool
  /-- C31-R-status-nonhead-base: the biggest status basis this daemon will keep,
  in bytes (`--status-basis-mb`, default 96 MB -- the constant that was written
  here before, so an unset flag is exactly the old behaviour). A basis over it is
  not cached, and on a tree whose basis never fits, every status reproduces it:
  that is what spent two 30-minute budgets on ws=bfix2. It lives on `Daemon`
  rather than on `Mochi.Remote.Limits`, which is a spec definition. -/
  statusBasisBytes : Nat := 96 * 1024 * 1024
  /-- C31-R-status-nonhead-base (a): how many status bases to keep, under the same
  byte cap (`--status-bases`, default 2 -- the current basis and one predecessor,
  which is what `BasisSharing.keep` kept, so an unset flag is the old behaviour
  exactly, by `BasisSharing.keepN_two`). Two means a workspace parked at an old base
  is always the entry evicted, so every status of it reproduces its basis. -/
  statusBases : Nat := 2
  /-- C27-R-writelane: let a ready batchless candidate commit ahead of requests
  still being planned (`nextJob`). `--no-write-lane` turns it off. -/
  writeLane : Bool
  /-- C27-R-planlane: the published bundle every plan is computed on (`Pub`) -/
  pub : IO.Ref (Option Pub)
  /-- the generation of the next bundle to install -/
  nextGen : IO.Ref Nat
  /-- the flags table computed for one bundle, so the planning attempts of a
  generation replay the store at most once between them: generation ↦ its table -/
  rowsAt : IO.Ref (Option (Nat × Option (List (ChangeId × List Flag))))
  /-- held while a table is being computed, so only one attempt replays -/
  rowsM : Std.Mutex Unit
  /-- C31-R-conflicts-gen: the items `mochi conflicts` lists, for one bundle.
  `ConflictsDrops.itemsOf` is a function of the publication alone -- the key
  tables, the head source, the conflicted and dropped files, and the flag rows
  pinned with it -- so every request recomputed the same answer: 7 s of tables
  and 3 GB of churn before a single row was looked at, on production's 2,118
  changes. Generation ↦ those items; `planWith_itemsOf` renders either mode
  from them, so the bytes are the ones `plan` would have produced. -/
  confAt : IO.Ref (Option (Nat × Except String (List Mochi.Impl.Agent.Item)))
  /-- C31-R-status-basis-warm: the base whose status basis to build next, and a wake.
  `f.bases` holds a basis per BASE CHANGE -- a basis for change n is immutable, which is
  why that cache survives a landing -- so the FIRST `workspace status` at a new head
  produces it in a child while an agent waits, and every one after is a hash lookup:
  12,456 ms then 1,624 ms on production. The publish site cannot call
  `statusBasisInFoot` (it is defined much later in this file), so it leaves the head here
  and wakes the loop that can. -/
  basisWant : IO.Ref (Option Nat)
  basisWake : Std.CloseableChannel Unit
  /-- Held while those items are being built. Its own mutex and not `rowsM`:
  a build runs for seconds in the background after a landing, and the commit
  lane takes `rowsM` for every batch it delivers. Sharing one would have put
  this behind a landing's flag table and a landing behind this. -/
  confM : Std.Mutex Unit
  /-- C31-R-obligations-gen: one publication's `mochi obligations` reply, as the bytes
  that publication's request renders to. `obligationsActs json st = queueActs json
  (queue st)` is a function of the state alone -- the open `sorry` obligations of the
  head view with their holders -- and it is `ReadLane.ReadOnly`: no batch, no event,
  nothing written, and it does not read `now`. An agent request's render target is
  `Http.Route.proto req write`, so the request bytes ARE part of what the reply renders
  from; keying on them with the generation is exact rather than approximate. On
  production this read cost 7,678 ms in the daemon and forked a planning child for it. -/
  oblAt : IO.Ref (Option (Nat × List ((Bool × Bytes × Bool) × ByteArray)))
  /-- ids for planning attempts, kept apart from `nextId` so the journal's request
  ids still count requests -/
  nextAttempt : IO.Ref Nat
  /-- planning attempts allowed at once. A ref, not a field, because it is sized at
  boot from the machine (`poolFor`) once the parent's resident size is known, which
  is only after the store has loaded. `--plan-pool N` sets it before boot instead. -/
  pool : IO.Ref Nat
  /-- planning attempts started and not yet finished, for `pool` -/
  running : Std.Mutex Occupancy
  /-- the planner family the worker used to interpret the machine (`mkOfResolveCT d.prov`),
  held here so a planning attempt computes the very same plan off the lane -/
  plan : Option (List (ChangeId × List Flag)) → Option PreK → Option Mochi.Impl.Fast.TabI →
    Nat → ReqB → SnapT → Plan
  /-- The same planner with exact-key retained analysis (`ReplanViews.guarded_eq`). -/
  planMemo : Mochi.Remote.ReplanViews.Memo →
    Option (List (ChangeId × List Flag)) → Option PreK → Option Mochi.Impl.Fast.TabI →
    Nat → ReqB → SnapT → Plan × Mochi.Remote.ReplanViews.Memo
  /-- An exact encoding of this planner. The proof makes transport specialization
  independent of how a Daemon is constructed. -/
  planMemoBytes :
    { f : Mochi.Remote.ReplanViews.Memo → Option (List (ChangeId × List Flag)) →
        Option PreK → Option Mochi.Impl.Fast.TabI → Nat → ReqB → SnapT →
        List (Array Mochi.Tree.Op) → ByteArray //
      ∀ memo rows kept tab now req S ctx, f memo rows kept tab now req S ctx =
        Mochi.Remote.ReplanPacketB.encode memo ctx (planMemo memo rows kept tab now req S) } :=
    ⟨fun memo rows kept tab now req S ctx =>
      Mochi.Remote.ReplanPacketB.encode memo ctx (planMemo memo rows kept tab now req S),
      fun _ _ _ _ _ _ _ _ => rfl⟩
  /-- Diagnostic control: keep the same planner, but discard analysis after each attempt. -/
  keepMemo : Bool
  /-- Unbounded in-process reads: real request id ↦ original journal record.
  Bounded mapped children cannot trigger a daemon-wide hard-cap exit. -/
  reading : IO.Ref (Std.HashMap Nat ReqRec)
  nextId : IO.Ref Nat
  /-- every request in flight (C27 journal): id ↦ its record -/
  active : IO.Ref (Std.HashMap Nat ReqRec)
  /-- the read index of the latest snapshot a read used (`Remote.Rix`) -/
  rix : IO.Ref (Option Rix.Rix)
  /-- each live file's flattened lines, for the last snapshot a read used (`Remote.Flat`) -/
  flat : IO.Ref (Option Flat.Flat)
  /-- the checkpoint's two expensive parts, for the last snapshot a clone used
  (`CkptClone.Parts`) -/
  ckpt : IO.Ref (Option CkptClone.Parts)
  /-- the keys landings wrote since those parts were taken, so a clone after a landing
  re-flattens only those (`CkptClone.docsExt_agree`) -/
  ckptWrote : IO.Ref (List Mochi.Path)
  /-- the writers of each key, for the last snapshot a blame used (`Flat.Bix`) -/
  bix : IO.Ref (Option Flat.Bix)
  /-- each key's writers with their ops grouped by key, for the last snapshot a search used (`Flat.BixG`) -/
  bixg : IO.Ref (Option Flat.BixG)
  /-- `--hot`: this store's provenance was verified (board C27-G), so landings and refresh
  may plan on the hot state when the runtime checkers pass (`planOnG`, `gateOn`; run as
  `planOnGI`: refresh from the head source, `planOnGH_eq`, and `conflicts`, `resolve` and
  refresh reading the kept flags table on the thin store, `planOnGI_itemsC`) -/
  prov : Bool
  /-- `--private`: this project answers NOTHING without its token, a read as much as a
  landing (board H12; `Remote.checkHeadP`, `checkHeadP_auth`). Set from the registry's
  fifth field by `mochid-project`. False is the default and is exactly the behaviour
  before this existed (`checkHeadP_public`). -/
  priv : Bool
  /-- the flags table kept for the latest snapshot that needed it (C27-M (b), `FlagsKept`) -/
  flags : IO.Ref (Option FlagsKept)
  /-- the snapshot before the last landing and that landing's batch (C27-P3-D, `PreK.ofSnap`):
  a retry of that landing takes its field report's state from it (`planOnXK`) -/
  kept : IO.Ref (Option PreK)
  /-- each file's line ids in the last landed change's view, for the current snapshot
  (C27-S4, `TabI`): built at a publish (`TabI.build_ok`), moved along at each delivered
  batch (`TabI.OK_extend`, the frame, then `TabI.step_ok`); a landing on any base
  compares its workspace against it (`mkOfG_eq`) -/
  tab : IO.Ref (Option Mochi.Impl.Fast.TabI)

def wallMs : IO Nat := return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

/-- Resident memory in bytes (Linux `/proc`); none elsewhere. -/
def residentBytes : IO (Option Nat) := do
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    return ((s.splitOn " ")[1]?.bind String.toNat?).map (· * 4096)
  catch _ => return none

/-- Peak resident memory in bytes (Linux `/proc`'s VmHWM); none elsewhere. -/
def peakBytes : IO (Option Nat) := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for l in (s.splitOn "\n") do
      if l.startsWith "VmHWM:" then
        let t : String := (l.splitOn ":")[1]!
        let ws := ((t.splitOn " ").flatMap (fun x => x.splitOn "\t")).filter (fun x => x != "")
        return (ws[0]?.bind String.toNat?).map (fun n => n * 1024)
    return none
  catch _ => return none

def logD (m : String) : IO Unit := do
  let e ← IO.getStderr; e.putStrLn s!"mochid: {m}"; e.flush

def cmdKind : Mochi.Impl.Agent.ACmd → String
  | .wsNew .. => "workspace-new" | .wsView .. => "workspace-view" | .wsRm .. => "workspace-rm"
  | .land .. => "land"
  | .resolve .. => "resolve" | .conflicts .. => "conflicts" | .obligations .. => "obligations"
  | .claim .. => "claim" | .release .. => "release" | .refresh .. => "refresh" | .status .. => "status"

/-- The workspace a command names, for its journal line (C27-R-refreshcost: the
refresh incidents could not be attributed to a workspace from the log, because the
line said only the kind). Empty for the commands that name none.

Not `Remote.cmdWs`, which names only `land` and `resolve` because it exists for the
idempotence proofs; this is for the journal and wants every command that has one. -/
def logWs : Mochi.Impl.Agent.ACmd → String
  | .wsNew n .. | .wsView n _ | .wsRm n _ => n
  | .land ws .. | .resolve _ ws .. | .refresh ws _ | .status ws _ => ws
  | .claim _ ws _ | .release _ ws _ => ws
  | .conflicts _ | .obligations _ => ""

def reqWs : Req → String
  | .agent c _ => logWs c
  | _ => ""

def queryKind : Mochi.Forge.Api.Query → String
  | .changes => "changes" | .files => "files" | .conflicts => "conflicts" | .blame .. => "blame"
  | .bundle => "bundle" | .tree .. => "tree" | .history .. => "history" | .change .. => "change"
  | .search .. => "search" | .histories => "histories" | .raw .. => "raw" | .raws => "raws"

def reqKind : Req → String
  | .agent c _ => "agent:" ++ cmdKind c
  | .pull .. => "pull"
  | .forge q => "forge:" ++ queryKind q
  | .search .. => "search"

/-- Register before sending so a quick receiver cannot leave a phantom waiter.
Only the worker clears its turn, even if a watchdog already answered the client. -/
def journalQueued (d : Daemon) (job : Job) : IO Job := do
  let ticket := (← IO.monoMsNow, job.journalTicket.2)
  d.writerWatch.modify (·.enqueue ticket (reqKind job.req))
  return { job with journalTicket := ticket }

/-- A watchdog restart and the beginning of a turn share a gate. Once
a turn has begun, only the worker may honor a pending restart, after
delivery or refusal. The gate is never held over a disk operation. -/
def journalTurn (d : Daemon) (job : Job) (now : Nat) : IO Unit :=
  d.restartPending.atomically (m := IO) (β := Unit) do
    if ← get then IO.Process.exit 75
    d.writerWatch.modify (·.take job.journalTicket (reqKind job.req) now)

def finishTurn (d : Daemon) : IO Unit :=
  d.restartPending.atomically (m := IO) (β := Unit) do
    d.writerWatch.modify fun state => { state with current := none }
    if ← get then IO.Process.exit 75

def requestRestart (d : Daemon) : IO Unit :=
  d.restartPending.atomically (m := IO) (β := Unit) do
    set true
    if (← d.writerWatch.get).current.isNone then IO.Process.exit 75

def journalStage (d : Daemon) (name : String) : IO Unit := do
  let now ← IO.monoMsNow
  d.writerWatch.modify (·.stage name now)

/-- Annotate only a committed refusal reply, never a speculative attempt.
No store or workspace write is performed, and no priority/order changes. -/
def repairReply (d : Daemon) (job : Job) (p : Plan) : IO Resp := do
  let ws := reqWs job.req
  if Mochi.Remote.RepairGate.movedReply p.reply then
    let n ← d.repairRefusals.modifyGet fun counts =>
      let n := counts.getD ws 0 + 1
      (n, counts.insert ws n)
    logD s!"repair-refused ws={ws} reason=main-moved count={n}"
    return Mochi.Remote.RepairGate.repeatNote n p.reply
  if p.batch.isSome then
    match job.req with
    | .agent (.land ..) _ | .agent (.resolve ..) _ =>
      d.repairRefusals.modify (·.erase ws)
    | _ => pure ()
  return p.reply

/-- How a planning attempt ended, as the operator and the agent are told it.
`"memory"` and `"time"` are caps the child actually passed. `"plan"` is a child
that ended **without** passing a cap: a crash, a non-zero exit (the plan throwing
is `_exit 4`), a short write, or bytes that did not decode -- which includes being
killed from outside, so a cgroup `MemoryMax` kill of the child arrives here and not
at the cap. `mochid_fork.c` returns status 2 for all of those and 5 for the cap.

Keeping them apart is not cosmetic. C27-R-childcap records two production incidents
on 2026-12-13 (05:59 and 07:53) spent "looking for 40 GB that was never used"
because status 2 was reported as the memory cap; it landed a distinguishing log
line but left both the operator's refusal and the agent's reply saying "memory
cap", so the same reading was still available to make. It was made again on
2026-12-18. The two also want opposite advice: a request that passed a cap will
pass it again, while a child that died is worth one retry. -/
def planEnded (what : String) : Bool := what == "plan"

/-- The refusal for a request stopped at a cap: a landing "was not landed"; any
other request (a refresh, `conflicts`, `workspace new`) is named, since an agent
that asked for a list should not read that a landing failed (C31-G2). A child that
ended without a usable plan (`planEnded`) says so instead of naming a cap, and says
the retry is worth making -- `Main.timeCapHint`'s "do not retry" hint keys on the
cap wording, so it correctly stays silent for this. -/
def capRefusal (req : Req) (what : String) : String :=
  if planEnded what then
    match req with
    | .agent (.land ..) _ | .agent (.resolve ..) _ =>
      "the server could not plan the landing: its planning child ended without a usable plan (a crash, a non-zero exit, a short write, or a reply that did not decode); it was not landed and nothing of it was written. This is not a cap, so sending it again is worth one attempt.\n"
    | .agent c _ => s!"the server could not plan this request (mochi {(cmdKind c).replace "-" " "}): its planning child ended without a usable plan (a crash, a non-zero exit, a short write, or a reply that did not decode); nothing was written. This is not a cap, so sending it again is worth one attempt.\n"
    | r => s!"the server could not plan this request ({reqKind r}): its planning child ended without a usable plan; nothing was written. This is not a cap, so sending it again is worth one attempt.\n"
  else
  match req with
  | .agent (.land ..) _ | .agent (.resolve ..) _ =>
    s!"the landing exceeded the server's {what} cap; it was not landed\n"
  | .agent c _ => s!"this request (mochi {(cmdKind c).replace "-" " "}) exceeded the server's {what} cap; nothing was written\n"
  | r => s!"this request ({reqKind r}) exceeded the server's {what} cap; nothing was written\n"

/-- The operator's line for a planning attempt that ended, for the three sites that
plan in a child. Same split as `capRefusal`, so the journal and the agent's reply
cannot disagree about whether a cap was reached. -/
def plannedEndLine (kind what : String) : String :=
  if planEnded what then
    s!"a request ({kind}) ended without a usable plan in its planning child (a crash, a non-zero exit, a short write, or bytes that did not decode -- NOT a cap, C27-R-childcap); refused, nothing of it was written"
  else
    s!"a request ({kind}) exceeded the {what} cap while being planned (in a child); refused, nothing of it was written"

/-- The engine path of a request before the worker says otherwise (C27-G): the worker
sets `hot` or `history` for a landing, refresh or resolve from the gate (`gateOn`), and
`bytes` or `merge` for `workspace new`. -/
def reqPath : Req → String
  | _ => "-"

-- Keep this header out of the request protocol and vendor-specific routing.
-- An untrusted client can supply only a fixed-width hex ID and its request number.
private def requestTrace (head : ByteArray) : String := Id.run do
  let some text := String.fromUTF8? head | return ""
  for header in text.splitOn "\r\n" do
    let [name, value] := header.splitOn ":" | continue
    if name.trimAscii.toString.toLower != "mochi-trace" then continue
    let value := value.trimAscii.toString
    let [id, seq] := value.splitOn "." | return ""
    if id.length == 32 && id.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
        seq.length ≤ 9 && seq.toNat?.any (· > 0) then
      return value
    return ""
  return ""

def beginReq (d : Daemon) (kind : String) (capped : Bool) (ws : String := "")
    (since : Option Nat := none) (trace : String := "") (slotMs : Nat := 0) (arrived : Option Nat := none) (bodyMs : Nat := 0) : IO Nat := do
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  let rss := (← residentBytes).getD 0
  -- `since` is when the request actually started, for a line written at the end
  -- of one that was refused: without it a refusal reads `ms=0`, and the time it
  -- really took -- a head that used the whole head deadline, a body that stalled
  -- for the idle bound -- is exactly what we wanted to see.
  let t0 ← match since with | some t => pure t | none => IO.monoMsNow
  d.active.modify fun m =>
    let m := m.insert id ⟨kind, t0, rss, rss, 1, capped, ws, none, trace, slotMs, arrived, bodyMs⟩
    m.fold (fun acc k r => acc.insert k { r with concurrent := max r.concurrent m.size }) m
  return id

def mb (b : Nat) : Nat := b / 1048576

/-! ## Refused requests get a journal line too (C27-R-refusal-journal)

A request refused before `beginReq` -- the token, the size caps, a chunked body,
a bad or slow head, a body that did not arrive, an unknown query, a daemon that
cannot take it -- was answered and forgotten: no journal line at all. So a day in
which agents hit 400s all over the fleet left a production journal with nothing
in it but two memory caps, and we could not see what they were hitting. These
log the same `request id=...` line an answered request gets, with the status and
a reason added where `endReq` puts the lane's phase.
-/

/-- A short reason for the statuses `checkHead` refuses with. -/
def headReason : Nat → String
  | 401 => "no-token"
  | 411 => "chunked-body"
  | 413 => "too-large"
  | _ => "refused-head"


/-- `refused:<why>` when a request was refused, `answered` otherwise. The reason goes in
the same field rather than a new one so that `grep outcome=refused` finds every refusal
whatever its cause. -/
def outcomeOf : Option String → String
  | some why => "refused:" ++ why
  | none => "answered"

/-- A watchdog can resolve the promise before the lane retires its attempt.
Keep the first reason, and set it before waking the request handler. -/
def Job.noteRefusal (job : Job) (why : String) : IO Unit := do
  -- Retirement may observe the watchdog's claim before it wakes the handler.
  let why := (← job.refused.get).getD why
  let reason := if why == "worker unavailable" then "worker-unavailable"
    else if why.startsWith "preparation " then "preparation" else why
  job.endedAs.modify fun prev => prev.orElse (fun _ => some reason)

/-- Preserve the first observed read failure. No inference from wire text. -/
def noteReadFailure (d : Daemon) (rid : Nat) (why : String) : IO Unit := do
  let reason := if why == "worker availability" then "worker-unavailable"
    else if why == "basis packet" then "basis-packet" else why
  d.active.modify fun m =>
    match m[rid]? with
    | some r => m.insert rid {r with readFailure := r.readFailure.orElse fun _ => some reason}
    | none => m

/-- The journal line of a finished request (C27, one per request). `phase` is the
lane's own split of that time (C27-R-planlane): `queue_ms` waiting for its FIFO
turn, `plan_ms` the speculative attempt, `wait_ms` the turn spent waiting for that
attempt, `replan_ms` an attempt made again because the bundle moved, `commit_ms`
the machine's own step. The total `ms` is the whole request as before. -/
def endReq (d : Daemon) (id : Nat) (path outcome : String) (phase : String := "") : IO Unit := do
  let some r := (← d.active.get).get? id | return
  d.active.modify (·.erase id)
  let rss := (← residentBytes).getD 0
  let peak := max r.peak rss
  let outcome := if r.readFailure.isSome then outcomeOf r.readFailure else outcome
  let trace := if r.trace.isEmpty then "" else s!" trace={r.trace} slot_wait_ms={r.slotMs} body_ms={r.bodyMs}"
  logD s!"request id={id} kind={r.kind} ws={r.ws} ms={(← IO.monoMsNow) - r.arrived.getD r.t0} rss_start_mb={mb r.rss0} peak_mb={mb peak} grow_mb={mb (peak - r.rss0)} concurrent={r.concurrent} path={path}{phase}{trace} outcome={outcome}"

/-- One completion path for pooled and queued plans on either engine. Report
configured limits, since queue time and parent RSS cannot measure child usage. -/
def endJob (d : Daemon) (id : Nat) (path : String) (job : Job) : IO Unit := do
  let why ← job.endedAs.get
  let limits := if why == some "time" || why == some "memory" then
      s!" plan_limit_ms={d.L.landHardMs} plan_limit_mb={mb d.L.landMemBytes}"
    else ""
  let durable := if ← job.durable.get then 1 else 0
  let phases ← job.phase.get
  let fields := ((phases.splitOn " ").filter (!·.isEmpty)).map fun field =>
    ((field.splitOn "=").headD "", field)
  let waits := ["turn_wait_ms", "pool_wait_ms", "writer_wait_ms"]
  let additive := "plan_work_ms" :: waits
  let totals := additive.filterMap fun key =>
    let values := fields.filterMap fun (k, field) =>
      if k == key then ((field.drop (key.length + 1)).toString).toNat? else none
    if values.isEmpty then none else some (key, values.foldl (· + ·) 0)
  let waitParts := totals.filterMap fun (key, ms) => if waits.contains key then some ms else none
  let queue := if waitParts.isEmpty then [] else [s!"queue_ms={waitParts.foldl (· + ·) 0}"]
  -- A retry appends observations. The original plan/replan fields still
  -- describe the final attempt and occur only once in the completion line.
  let last := ["plan_ms", "replan_ms", "off_lane"]
  let rest := fields.filterMap fun (key, field) =>
    if (last ++ additive).contains key then none else some field
  let finalAttempt := last.filterMap fun key => fields.reverse.lookup key
  let summed := totals.map fun (key, ms) => s!"{key}={ms}"
  let phase := " ".intercalate ("" :: rest ++ finalAttempt ++ summed ++ queue)
  endReq d id path (outcomeOf why) (phase ++ limits ++ s!" durable={durable}")

/-! ## The flags table (C27-M (b))

`planOnGI_itemsC` needs, for the snapshot a request is planned on, its table
`flagTab (storeOf st) (mainOf st)`. The daemon keeps the table of an earlier
snapshot (or the one in `.mochi-flags`, if its log is a prefix of the store's
log) and brings it up to date: by the new landing's row (`extendRows_eq`: the
row from the hot report), or, when more than one landing is new or there is no
table, by loading the store again with each landing's row from the hot report
on the state just after it (`loadRows_eq`, C27-P4; `bootRows`'s replay of the
reference store does not fit in memory on a store of Cove's size). A kept table is valid for a later
snapshot because the store only grows and `main` only extends (`daemon_snaps`),
and a landing's flags do not change when later changes are added to the store
(`flagTab_append`). -/

def flagsFile : System.FilePath := ".mochi-flags"

def flagCode : Flag → String
  | .clean => "k" | .conflicted => "c" | .stale => "s"

def flagOfCode : Char → Option Flag
  | 'k' => some .clean | 'c' => some .conflicted | 's' => some .stale | _ => none

def renderKept (k : FlagsKept) : String :=
  s!"mochi-flags 1 {k.ll} {k.lh} {k.m}\n" ++
    String.join (k.rows.map fun (i, fs) => s!"{i} {String.join (fs.map flagCode)}\n")

def parseKept (t : String) : Option FlagsKept := do
  let h :: rest := t.splitOn "\n" | none
  match h.splitOn " " with
  | ["mochi-flags", "1", a, b, c] =>
    let ll ← a.toNat?
    let lh ← b.toNat?
    let m ← c.toNat?
    let rows ← (rest.filter (· != "")).mapM fun r => match r.splitOn " " with
      | [i, f] => do
        let i ← i.toNat?
        let fs ← f.toList.mapM flagOfCode
        pure (i, fs)
      | _ => none
    pure ⟨ll, lh.toUInt64, m, rows⟩
  | _ => none

/-- Write the table next to the store (only if it reads back as itself). -/
def saveKept (k : FlagsKept) : IO Unit := do
  let t := renderKept k
  if parseKept t != some k then logD "flags table: not saved (it does not read back)"; return
  try
    let tmp : System.FilePath := ".mochi-flags.tmp"
    IO.FS.writeFile tmp t
    IO.FS.rename tmp flagsFile
  catch e => logD s!"flags table: not saved: {e}"

/-! ## Overlap warnings: the footprint table (`.mochi-footprints`)

Kensa's ask (3). Which other OPEN workspaces have unlanded edits to the files you are about
to touch -- told at `workspace new` and before a `land` plans, as a warning and never a
refusal. The table lives beside the store exactly as `.mochi-flags` does, is written only by
the workspace that reported, and is NEVER published: agents learn of an overlap from the
daemon's reply, so a private project does not leak who is editing what through a file the
forge serves.

Every agent request carries the workspace's files and base, so a footprint is taken on
`status`, `refresh` and `land` alike with nothing new on the wire. A workspace that checks
out, edits and runs none of those is invisible until it does -- the warning says "as of its
last report" rather than pretending otherwise. -/

def footprintsFile : System.FilePath := ".mochi-footprints"

/-- Read the table; an absent or unreadable table is no claims at all, never an error: a
warning that cannot be computed is simply not given. -/
def loadFootprints : IO (List Mochi.Impl.Agent.Overlap.Entry) := do
  try
    if ← footprintsFile.pathExists then
      pure ((Mochi.Impl.Agent.Overlap.parse (← IO.FS.readFile footprintsFile)).getD [])
    else pure []
  catch _ => pure []

/-- Write the table next to the store, only if it reads back as itself (`saveKept`'s rule). -/
def saveFootprints (es : List Mochi.Impl.Agent.Overlap.Entry) : IO Unit := do
  let t := Mochi.Impl.Agent.Overlap.render es
  if Mochi.Impl.Agent.Overlap.parse t != some es then logD "footprints: not saved (it does not read back)"; return
  try
    let tmp : System.FilePath := ".mochi-footprints.tmp"
    IO.FS.writeFile tmp t
    IO.FS.rename tmp footprintsFile
  catch e => logD s!"footprints: not saved: {e}"

/-- Record this request's footprint and say what it overlaps. The table is read, this
workspace's claims are replaced by the ones its files give, the result is written back, and
the OTHER workspaces' claims on the same paths become the warning's lines. -/
def footprintWarnings (now : Nat) (ws : String) (mine base : List (List String × Bytes)) :
    IO (List Action) := do
  let fresh := Mochi.Impl.Agent.Overlap.footOf ws now mine base
  let es ← loadFootprints
  saveFootprints (Mochi.Impl.Agent.Overlap.replace es ws fresh)
  let overlaps := Mochi.Impl.Agent.Overlap.predictConflict (Mochi.Impl.Agent.wsId ws) (fresh.map (·.path)) es
  pure ((Mochi.Impl.Agent.Overlap.warnLines 5 overlaps).map fun l => Action.out (l ++ "\n").toUTF8.toList)

/-- The hash of a log (the same as `hash` of its list of bytes). -/
def logHash (b : ByteArray) : UInt64 := b.foldl (fun r a => mixHash r (hash a)) 7

/-- The identical prefix hash without an intermediate copy of the prefix. -/
def logHashPrefix (b : ByteArray) (n : Nat) : UInt64 :=
  Mochi.Disk.prefixFold b n (fun r a => mixHash r (hash a)) 7

theorem logHashPrefix_eq (b : ByteArray) (n : Nat) :
    logHashPrefix b n = logHash (b.extract 0 n) :=
  Mochi.Disk.prefixFold_eq b n _ _

#print axioms logHashPrefix_eq

/-- The table in `.mochi-flags`, if it was kept for a prefix of `l`. -/
def loadKept (l : ByteArray) : IO (Option FlagsKept) := do
  try
    if !(← flagsFile.pathExists) then return none
    let some k := parseKept (← IO.FS.readFile flagsFile) | return none
    if k.ll ≤ l.size && logHash (l.extract 0 k.ll) == k.lh then return some k
    logD "flags table: .mochi-flags is for another log; ignored"
    return none
  catch _ => return none

/-- The table of snapshot `S`, if the hot gate holds on it (otherwise no plan
reads it): the kept one, or the one in `.mochi-flags`, brought up to date by the
new landing's row. When that is not enough (no table, or more than one new
landing), derive the rows from the already loaded state if `replay`, with the
old compatibility producer on unsupported input; otherwise there is none. -/
def rowsFor (d : Daemon) (S : SnapT) (replay : Bool) : IO (Option (List (ChangeId × List Flag))) := do
  if !gateOn d.prov S.hollow then return none
  let .ok st := S.st | return none
  let M := mainOf st
  let kept ← match ← d.flags.get with
    | some k => pure (some k)
    | none => do
      let k ← loadKept S.l
      if let some k := k then
        logD s!"flags table: loaded from {flagsFile} for {k.m} landings ({k.rows.length} flagged)"
        d.flags.set (some k)
      pure k
  if let some k := kept then
    if k.m == M.length then return some k.rows
  let ext := match kept with
    | some k => k.m < M.length && M.length ≤ k.m + 1
    | none => false
  if !ext && !replay then return none
  let t0 ← IO.monoMsNow
  let rss0 := (← residentBytes).getD 0
  -- The direct producer returns the reference bootRows under the original
  -- load/invariant premises (LoadedFlags.fromState_eq_bootRows), without
  -- materializing another FState. Clean-boot warmup finishes before listen.
  -- The compatibility path retains the old behavior when no table is certified.
  let load := fun (_ : Unit) =>
    match Mochi.Remote.LoadedFlags.fromState st with
    | some rows => (rows, "derived from loaded snapshot")
    | none => match Mochi.Impl.Agent.loadRowsAncB S.bytes S.l with
      | .ok (_, rows) => (rows, "loaded compatibility")
      | .error _ => (bootRows (Mochi.Impl.Agent.storeOf st) M, "replayed compatibility")
  let (rows, how) := match kept with
    | some k => if ext then (Mochi.Impl.Agent.ResolveThin.extendRows st k.m k.rows, "extended") else load ()
    | none => load ()
  let k : FlagsKept := ⟨S.l.size, logHash S.l, M.length, rows⟩
  d.flags.set (some k)
  saveKept k
  logD s!"flags table: {how} to {M.length} landings ({rows.length} flagged) ms={(← IO.monoMsNow) - t0} rss_start_mb={mb rss0} rss_mb={mb ((← residentBytes).getD 0)}"
  return some rows

/-- Install the certified rows from the very replay that built this snapshot.
The seed's proof ties every row to the old loader on these exact bytes. -/
def installBootRows (d : Daemon) (seed : Option Mochi.Remote.BootRowSeed) : IO Unit := do
  let some seed := seed | return
  let .ok st := seed.snap.st | return
  let k : FlagsKept := ⟨seed.snap.l.size, logHash seed.snap.l, (mainOf st).length, seed.rows⟩
  d.flags.set (some k)
  saveKept k
  logD s!"flags table: shared boot replay for {k.m} landings ({k.rows.length} flagged)"

/-- The planner on an array snapshot, with the table if there is one: the
conflicts list from it on the thin store, and `resolve` on the hot reply with the
table extended by its own landing (`planOnBR_H`: on a store built by `mochi`
commands whose kept table it is, the plan from the head source), else without it
(`planOnBH`); `planOnBH_eq`: the plan from the head source on the snapshot it
stands for. Each with a retried landing answered with its first reply's extra
and refresh's sides (`planOnX`, C15c-R2; `planOnX_planOn`: the same batch), the
retry on the hot reply under the gate (`planOnXH`, C27-P3; `planOnXH_eq`). With
the table, a refresh across several heads reads the merged state's open landings
from the table extended by the merge (`planOnBRR`, C27-P4; `planOnBRR_eq`: `planOnBR`'s plan).
A retry's state before its landing is taken from `kept`, the snapshot before the
last landing with that landing's batch, when it is that landing's (`planOnXK`,
C27-P3-D; a P4 retry recognised from it too, `planOnXKP_eq`; `planOnXK_eq`: `planOnXH`'s plan, as `kept` describes the snapshot: the
daemon's next snapshot is `S0.after p`, `daemon_snaps`, and `PreK.ofSnap_ok`). -/
def mkOf (prov : Bool) : Option (List (ChangeId × List Flag)) → Option PreK → Nat → Req → SnapB → Plan
  | some rows, kept => planOnXKP prov (some rows) kept (planOnBRR prov rows)
  | none, kept => planOnXKP prov none kept (planOnBH prov)

/-- Build the line-id table of `S`'s last landed change (`TabI.build`, OK by `TabI.build_ok`). -/
def setTab (d : Daemon) (S : SnapT) : IO Unit := do
  if !d.prov then return
  let .ok st := S.st | return
  let some c := st.main.back? | return
  let t0 ← IO.monoMsNow
  let t := Mochi.Impl.Fast.TabI.build st c
  d.tab.set (some t)
  logD s!"tab: built for change {c}, {t.m.size} files, {(← IO.monoMsNow) - t0} ms"

/-- Move the table `t` (OK for the previous snapshot's state) to `S`'s last landed change:
still OK for `S`'s state (`TabI.OK_extend`), then moved (`TabI.step_ok`). -/
def stepTab (d : Daemon) (t : Option Mochi.Impl.Fast.TabI) (S : SnapT) : IO Unit := do
  match t with
  | none => setTab d S
  | some t =>
    if !d.prov then return
    let .ok st := S.st | return
    let some c := st.main.back? | return
    if c == t.c then d.tab.set (some t); return
    let t0 ← IO.monoMsNow
    let t' := t.step st c
    d.tab.set (some t')
    logD s!"tab: moved to change {c}, {t'.m.size} files, {(← IO.monoMsNow) - t0} ms"

/-- The boot snapshot with its objects read from a mapping of `.mochi/objects` instead of
held in memory (C27-S4): the same bytes, as the shim's model of a file opened before any
landing is the file's bytes (trusted, `docs/TCB.md`), checked here by size; otherwise
`S` itself. -/
def mapObjs (S : SnapT) : IO SnapT := do
  try
    let m ← Mochi.Disk.Mmap.open objFile
    let n := S.o.get.size
    if S.ot.isEmpty && m.size == n then
      logD s!"objects: mapped ({n / 1048576} MB)"
      return { S with o := Thunk.mk fun _ => m.slice 0 n }
    else
      logD s!"objects: not mapped (file {m.size} bytes, snapshot {n})"
      return S
  catch e =>
    logD s!"objects: not mapped ({e})"
    return S

/-- The machine's state with its snapshot replaced (`mapObjs`'s, the same bytes). -/
def withSnapD (S : SnapT) : DStateT → DStateT
  | .wal c (some _) pend begun => .wal c (some S) pend begun
  | s => s

/-- C27-D-overcap (`c/mochid_fork.c`, trusted, `docs/TCB.md`): `f ()` computed in a
forked child held to `cap` bytes of **private resident memory** (C27-R-childcap: the
parent samples `/proc/PID/smaps_rollup`, Private_Clean plus Private_Dirty, and kills the child past it;
`RLIMIT_AS` remains only as a loose guard at eight times `cap`) and `ms` milliseconds.
Status 5 is the memory cap and 2 is a child that ended without a usable plan — a crash,
a non-zero exit or a short write — which the old code reported as the cap. `(0, its
bytes)`; `1` past the time; `2` the child ended otherwise (out of memory, a crash);
`3` no child (the caller plans in-process). -/
@[extern "mochid_plan_child"]
opaque planChildRaw (f : Unit → ByteArray) (cap : UInt64) (ms : UInt32) : IO (UInt8 × ByteArray)

/-- A plan computed in a child (`Remote.PlanChild`): the plan decoded is the
child's (`decodePlan_encodePlan`). `.error what` when the child passed a cap (`what`
is "memory" or "time"); `none` when there was no child, so the caller plans
in-process as before. The plan alone crosses the pipe: stepping the machine with it
is the commit lane's work (`stepWith`), which is what lets a plan be computed
before its turn. -/
def planIn (d : Daemon) (f : Unit → Plan) : IO (Option (Except String Plan)) := do
  let (st, out) ← planChildRaw (fun _ => ⟨(encodePlan (f ())).toArray⟩)
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  match st with
  | 0 =>
    match decodePlan out.toList with
    | some p => return some (.ok p)
    | none =>
      -- C27-R-childcap: say what happened. This is not the memory cap.
      logD "the planning child exited cleanly but its bytes did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  -- past the memory cap, measured as private resident memory (C27-R-childcap)
  | 5 => return some (.error "memory")
  | _ =>
    -- The old code reported this as the memory cap, which sent two production
    -- incidents (05:59 and 07:53 on 2026-12-13) looking for 40 GB that was never
    -- used. `mochid_fork.c` returns it for a crash, a non-zero exit (the plan
    -- throwing is `_exit 4`) or a short write.
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

def planReplyIn (d : Daemon) (f : Unit → Plan) : IO (Option (Except String Mochi.Remote.PlanReplyB.Packed)) := do
  let (st, out) ← planChildRaw (fun _ => Mochi.Remote.ReplanPacketB.planEnc (f ()) ByteArray.empty)
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  match st with
  | 0 =>
    match Mochi.Remote.PlanReplyB.decode out with
    | some p => return some (.ok p)
    | none =>
      -- C27-R-childcap: say what happened. This is not the memory cap.
      logD "the planning child exited cleanly but its bytes did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  -- past the memory cap, measured as private resident memory (C27-R-childcap)
  | 5 => return some (.error "memory")
  | _ =>
    -- The old code reported this as the memory cap, which sent two production
    -- incidents (05:59 and 07:53 on 2026-12-13) looking for 40 GB that was never
    -- used. `mochid_fork.c` returns it for a crash, a non-zero exit (the plan
    -- throwing is `_exit 4`) or a short write.
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

/-- The existing capped transport, extended by a request-local analysis packet.
`ReplanViews.packet_roundtrip` preserves the Plan and restores sound caches. Cache soundness comes
from the empty constructor and `ReplanViews.guarded_sound`, not from client data. -/
def planInMemo (d : Daemon) (old : Mochi.Remote.ReplanViews.Memo) (ctx : List (Array Mochi.Tree.Op)) (f : Unit → Plan × Mochi.Remote.ReplanViews.Memo) :
    IO (Option (Except String (Plan × Mochi.Remote.ReplanViews.Memo))) := do
  let (st, out) ← planChildRaw (fun _ =>
    Mochi.Remote.ReplanPacketB.encode old ctx (f ()))
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  match st with
  | 0 =>
    match Mochi.Remote.ReplanViews.decode old ctx out.toList with
    | some p => return some (.ok p)
    | none =>
      logD "the planning child exited cleanly but its analysis packet did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  | 5 => return some (.error "memory")
  | _ =>
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

/-- The same capped transport with a proved-equal pre-encoded packet. -/
def planInMemoBytes (d : Daemon) (old : Mochi.Remote.ReplanViews.Memo) (ctx : List (Array Mochi.Tree.Op)) (encoded : Unit → ByteArray) :
    IO (Option (Except String (Plan × Mochi.Remote.ReplanViews.Memo))) := do
  let (st, out) ← planChildRaw encoded
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  match st with
  | 0 =>
    match Mochi.Remote.ReplanViews.decode old ctx out.toList with
    | some p => return some (.ok p)
    | none =>
      logD "the planning child exited cleanly but its analysis packet did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  | 5 => return some (.error "memory")
  | _ =>
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

theorem planInMemoBytes_eq (d : Daemon) (old : Mochi.Remote.ReplanViews.Memo)
    (ctx : List (Array Mochi.Tree.Op)) (f : Unit → Plan × Mochi.Remote.ReplanViews.Memo)
    (encoded : Unit → ByteArray)
    (h : ∀ u, encoded u = Mochi.Remote.ReplanPacketB.encode old ctx (f u)) :
    planInMemoBytes d old ctx encoded = planInMemo d old ctx f := by
  have he : encoded = fun _ => Mochi.Remote.ReplanPacketB.encode old ctx (f ()) := by
    funext u; cases u; exact h ()
  unfold planInMemoBytes planInMemo
  rw [he]

theorem daemonPlanBytes_eq (d : Daemon) (memo : Mochi.Remote.ReplanViews.Memo)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (tab : Option Mochi.Impl.Fast.TabI) (now : Nat) (req : ReqB) (S : SnapT)
    (ctx : List (Array Mochi.Tree.Op)) :
    planInMemoBytes d memo ctx (fun _ => d.planMemoBytes.val memo rows kept tab now req S ctx) =
      planInMemo d memo ctx (fun _ => d.planMemo memo rows kept tab now req S) := by
  apply planInMemoBytes_eq
  intro u
  exact d.planMemoBytes.property memo rows kept tab now req S ctx

#print axioms planInMemoBytes_eq
#print axioms daemonPlanBytes_eq

/-- The machine's next state from waiting state `s`, stepped with a plan already
computed as a constant planner. This is `ParallelPlan.validatedWait`, and
`validatedWait_eq` (from `waitStep_const`) says it is the state the real planner
`old` reaches, **given** `planSnapT s` is the snapshot that plan was computed on.
The commit lane supplies that hypothesis by validating the candidate's generation
against the installed bundle before calling this: the bundle's `S` is the snapshot
the machine published, and a generation names its whole bundle. So the state this
enters, its WAL calls, begin/ack, resulting snapshot and reply are the serial
worker's, and the existing proofs about them carry over unchanged. -/
def stepWith (s : DStateT) (now : Nat) (req : ReqB) (p : Plan) : Option DStateT :=
  waitStep (dNextT (fun _ _ _ => p) s) (now, req)

/-! ### Planning attempts off the commit lane -/

/-! ### Sizing the planning pool from the machine (C27-R-planlane)

The box this daemon runs on is temporary, so the pool is not a constant: it is
computed at boot from the CPUs and the memory this process may actually use, against
costs measured on a production copy. `--plan-pool N` overrides the whole calculation,
and the "ready on" line prints the value and every input it came from. -/

/-- Bytes one planning child may add, worst case. C27-R-concurrency measured a
**writing resolve**'s plan at a 3,222 MiB process peak, and this takes that whole
peak as the per-child increment. That is deliberately conservative — the peak
includes the parent's own footprint, so the true increment is smaller — and
conservative is the direction to be wrong in when the consequence is the cgroup
killing the daemon. For scale, the cheapest request that forks at all, `conflicts`,
measured 900 MB per child. -/
def planChildBytes : Nat := 3222 * 1048576

/-- The percentage of the memory budget the parent and its planning children may
take between them. The rest is for the read path, whose indexes (`Rix`, `Flat`,
`Bix`, `BixG`) are built on demand and are not in the parent's resident size at
boot, and for slack. -/
def planMemPct : Nat := 80

/-- The pool to use when `--plan-pool` is absent: the smaller of what the memory
budget affords once the parent is paid for, and half the CPUs — the commit lane, the
read tasks and the watchdog need the other half. At least 1, so a machine too small
for even one speculative plan still serves (that one attempt is the request's own
plan, which the serial worker would have computed anyway).

`Nat` subtraction truncating at zero is load-bearing: on a machine whose budget the
parent alone exceeds, `byMem` is 0 and the clamp gives 1. -/
def poolFor (cpus memBudget parentRss : Nat) : Nat :=
  let forPlanning := memBudget * planMemPct / 100
  let byMem := (forPlanning - parentRss) / planChildBytes
  max 1 (min byMem (cpus / 2))

-- The box today: 32 CPUs, the service's `MemoryMax=16G`, and the ~4.8 GB parent
-- C27-R-concurrency observed in production. The worst-case per-child cost is what
-- makes this small; at 32G it is 6.
#guard poolFor 32 (16 * 1073741824) (4800 * 1048576) == 2
#guard poolFor 32 (32 * 1073741824) (4800 * 1048576) == 6
-- Half the CPUs is deliberate on an SMT machine: `/proc/cpuinfo` counts logical
-- CPUs, so half of them is about the physical core count, and a planning child is
-- CPU-bound. 12 here stands for a 12-logical-CPU machine under a 24G limit.
#guard poolFor 12 (24 * 1073741824) (1735 * 1048576) == 5
-- Half the CPUs binds on a large-memory machine.
#guard poolFor 64 (512 * 1073741824) (5000 * 1048576) == 32
-- A machine whose budget the parent alone exceeds still serves, with one attempt.
#guard poolFor 2 (2 * 1073741824) (1735 * 1048576) == 1
#guard poolFor 1 (64 * 1073741824) (1000 * 1048576) == 1

/-- This process's cgroup v2 path (the `0::` line of `/proc/self/cgroup`). -/
def cgroupPath : IO (Option String) := do
  try
    let s ← IO.FS.readFile "/proc/self/cgroup"
    for l in s.splitOn "\n" do
      match l.splitOn ":" with
      | ["0", "", p] => return some p.trimAscii.toString
      | _ => pure ()
    return none
  catch _ => return none

/-- A `/sys/fs/cgroup` file of this cgroup, as a number; none when it is absent,
unreadable or the literal `max`. -/
def cgroupNat (name : String) : IO (Option Nat) := do
  let some cg ← cgroupPath | return none
  try
    return (← IO.FS.readFile s!"/sys/fs/cgroup{cg}/{name}").trimAscii.toString.toNat?
  catch _ => return none

/-- The memory this process may use, and where the number came from: the cgroup's
`memory.max` (the unit's `MemoryMax`) when there is one, else `MemAvailable`. -/
def memBudget : IO (Option (Nat × String)) := do
  if let some n ← cgroupNat "memory.max" then
    return some (n, "cgroup memory.max")
  try
    let s ← IO.FS.readFile "/proc/meminfo"
    for l in s.splitOn "\n" do
      if l.startsWith "MemAvailable:" then
        if let some kb := ((l.splitOn " ").filter (· != ""))[1]?.bind String.toNat? then
          return some (kb * 1024, "MemAvailable")
  catch _ => pure ()
  return none

/-- The CPUs this process may use, and where from: the cgroup's `cpu.max` quota
(`QUOTA PERIOD`, rounded up) when there is one, else the `processor` lines of
`/proc/cpuinfo`. -/
def cpuCount : IO (Nat × String) := do
  if let some cg ← cgroupPath then
    try
      let t := (← IO.FS.readFile s!"/sys/fs/cgroup{cg}/cpu.max").trimAscii.toString
      match (t.splitOn " ").filter (· != "") with
      | [q, p] =>
        if let (some q, some p) := (q.toNat?, p.toNat?) then
          if p > 0 then return (max 1 ((q + p - 1) / p), "cgroup cpu.max")
      | _ => pure ()
    catch _ => pure ()
  try
    let s ← IO.FS.readFile "/proc/cpuinfo"
    let n := (s.splitOn "\n").countP (·.startsWith "processor")
    if n > 0 then return (n, "/proc/cpuinfo")
  catch _ => pure ()
  return (1, "unknown")

/-- At most this many planning slots may be held by our own automation at once, so a
burst of statement-check, fill and auto-check jobs can never fill the pool ahead of an
agent (board SPEED). With the production pool of 3 this leaves two slots for agents at
all times.

It costs automation nothing real: each of those jobs already serialises itself under its
own `flock` (`mochi-build-cache-fill`, `mochi-statement-check`), so there is never more
than one of a kind in flight to be held back. -/
def autoPool : Nat := 1

/-- Slots held back for requests whose plan is known to be CHEAP (board SPEED).

In production's hour to 2026-12-24, `agent:workspace-rm` waited 1,224 s and 861 s IN THE
QUEUE for plans of 0.43 s and 0.48 s, behind land and resolve plans of 400-580 s in the
three-slot pool. The waiting was the whole cost: the work itself was half a second. A
reservation is what makes that impossible -- an expensive plan may not occupy the last
slot, so a cheap request waits at most for another cheap one. -/
def cheapReserve : Nat := 1

/-- What a request is allowed to do to the planning pool. -/
inductive PoolUse where
  /-- An ordinary agent plan: land, resolve, refresh, workspace-new. -/
  | agentPlan
  /-- One of OUR OWN automation jobs (SPEED/H29): capped, never reserved for. -/
  | automation
  /-- A plan known to be cheap by its COMMAND: workspace-rm and the read-only
  commands. Not by a measured time, which is not known until the plan is made. -/
  | cheap
  deriving DecidableEq, Repr

/-- The name used in the journal, so a gate can assert the DECISION rather than race a
clock. A timing test cannot show this on a small store -- nothing there is expensive
enough to hold a slot -- and the same lesson was learned on the automation lane, where
the gate asserts the lane decision and not the client's wall time. -/
def PoolUse.name : PoolUse → String
  | .agentPlan => "agent"
  | .automation => "auto"
  | .cheap => "cheap"

#guard PoolUse.name .cheap == "cheap"
#guard PoolUse.name .agentPlan == "agent"
#guard PoolUse.name .automation == "auto"

/-- The ceiling on the shared `running` counter for each use.

`agentPlan` keeps `cheapReserve` slots free so a cheap request never queues behind a
long land -- but never below one slot, or a daemon run with `--plan-pool 1` could admit
no agent plan at all and would deadlock instead of merely queueing. -/
def poolCapFor (cap : Nat) : PoolUse → Nat
  | .automation => min cap (max 1 (cap - cheapReserve - 1))
  | .agentPlan  => max 1 (cap - cheapReserve)
  | .cheap      => cap

-- the production pool: two of the three slots for ordinary plans, all three reachable
-- by a cheap request, one by automation
#guard poolCapFor 3 .agentPlan == 2
#guard poolCapFor 3 .cheap == 3
#guard poolCapFor 3 .automation == 1
-- a one-slot pool cannot reserve anything, and must not deadlock trying
#guard poolCapFor 1 .agentPlan == 1
#guard poolCapFor 1 .cheap == 1
#guard poolCapFor 2 .agentPlan == 1

/-- The agent commands whose plan is their reply and nothing else. `conflictsActs`,
`obligationsActs` and `statusActs` are `outJ`/`say` and an exit code: no batch, no
`event`, no file written, nothing appended. They are `ReadLane.ReadOnly`.

`workspace new` is deliberately **not** here even though it has no batch: it appends
an audit event (`event ... "workspace_new"`, an `appendAfter`), so where it sits in
the order is observable, and 671's acceptance includes the ordered event log. It
keeps its ticket; it no longer waits behind a `conflicts`, which is what mattered. -/
def readOnlyCmd : Req → Bool
  | .agent (.conflicts ..) _ | .agent (.obligations ..) _ | .agent (.status ..) _ => true
  | _ => false

/-- Requests whose plan is known to be CHEAP from the command alone (board SPEED).

`workspace rm` plans a removal -- 0.43 s and 0.48 s in the production hour where two of
them waited 1,224 s and 861 s for a slot -- and the read-only commands answer from the
bundle they pinned. Classified by COMMAND and not by a measured time, because the time is
not known until the plan has been made, which is the thing being queued for.

A misclassification is bounded in the direction that matters: a "cheap" plan that turns
out expensive occupies the reserved slot and makes other CHEAP requests queue behind it,
which is today's behaviour for that class. It can never starve an expensive plan, because
the reservation is one slot of three. -/
def cheapCmd : Req → Bool
  | .agent (.wsRm ..) _ => true
  | r => readOnlyCmd r

/-- Which pool ceiling a job is held to. Automation is tested FIRST: one of our own
checkouts is not cheap however it is spelled, and holding it to `autoPool` is the
stronger guarantee (SPEED/H29). -/
def poolUseOf (job : Job) : PoolUse :=
  if job.auto then .automation
  else if cheapCmd job.req then .cheap
  else .agentPlan

-- The automation quota counts only automated jobs. The total ceiling
-- still leaves room for one ordinary job and one cheap job when possible.
def Occupancy.take (s : Occupancy) (limit : Nat) (auto : Bool) : Option Occupancy := do
  if auto && s.automation >= autoPool then return ← none
  let n ← MappedWriter.reserve limit s.total
  return ⟨n, if auto then s.automation + 1 else s.automation⟩

def Occupancy.release (s : Occupancy) (auto : Bool) : Occupancy :=
  ⟨s.total - 1, if auto then s.automation - 1 else s.automation⟩

theorem Occupancy.take_ok {s t : Occupancy} {limit : Nat} {auto : Bool}
    (hs : s.automation ≤ autoPool) (h : s.take limit auto = some t) :
    t.total ≤ limit ∧ t.automation ≤ autoPool ∧ t.release auto = s := by
  cases auto <;> simp [take, MappedWriter.reserve, autoPool] at h hs ⊢ <;>
    split at h <;> simp at h
  · subst t; exact ⟨by dsimp; omega,hs,by simp [release]⟩
  · obtain ⟨ha,rfl⟩ := h
    exact ⟨by dsimp; omega,by dsimp; omega,by simp [release]⟩

#guard (Occupancy.mk 1 0).take (poolCapFor 8 .automation) true = some ⟨2,1⟩
#guard (Occupancy.mk 1 1).take (poolCapFor 8 .automation) true = none
#guard (Occupancy.mk 6 0).take (poolCapFor 8 .automation) true = none

def poolTry (d : Daemon) (limit : Nat) (auto : Bool := false) : IO Bool :=
  d.running.atomically (m := IO) (β := Bool) do
    let some next := (← get).take limit auto | return false
    set next
    return true

partial def poolTake (d : Daemon) (use : PoolUse := .agentPlan) : IO Unit := do
  let cap ← d.pool.get
  if ← poolTry d (poolCapFor cap use) (decide (use = .automation)) then return
  IO.sleep 5
  poolTake d use

def poolDrop (d : Daemon) (use : PoolUse := .agentPlan) : IO Unit :=
  d.running.atomically (m := IO) (β := Unit)
    (modify fun s => s.release (decide (use = .automation)))

/-- The flags table of a bundle. `rowsFor`'s value is a function of the snapshot,
so the table one attempt computes is the table every attempt of that generation
wants: it is computed at most once per bundle, and only one attempt at a time
replays the store for it (the replay is minutes of CPU, C27-M (b)). Bundles
published after a landing carry their table already (`extendRows`), so this path
is for a cold table or a merge of several heads. -/
def withRows (d : Daemon) (P : Pub) : IO (Option (List (ChangeId × List Flag))) := do
  if P.rows.isSome then return P.rows
  if let some (g, r) ← d.rowsAt.get then
    if g == P.gen then return r
  d.rowsM.atomically (m := IO) (β := Option (List (ChangeId × List Flag))) do
    let seen ← (d.rowsAt.get : IO (Option (Nat × Option (List (ChangeId × List Flag)))))
    if let some (g, r) := seen then
      if g == P.gen then return r
    let r ← (rowsFor d P.S true : IO (Option (List (ChangeId × List Flag))))
    (d.rowsAt.set (some (P.gen, r)) : IO Unit)
    return r

/-- A request as the serial worker prepared it on the snapshot it planned on: a
resolve reads again what the landings it names read (`Agent.flagReads`,
C27-R-resolve-noread), as if its author had passed those paths with `--read`.
Pure, and a function of the bundle's snapshot alone, so the prepared request is
part of what the generation test covers. -/
def prepReq (S : SnapT) (reqB : ReqB) : ReqB :=
  match reqB with
  | .agent cmd i =>
    match cmd with
    | .resolve .. =>
      match S.st with
      -- C27-R-resolve-cost keeps the request a `ReqB.agent` with its own files, so
      -- the complete-plan planner reads the reply per key instead of rebuilding an
      -- `Input` (`mkOfResolveCT_eq`); `i.meta` is that input without its files.
      | .ok st => ReqB.agent (Mochi.Impl.Agent.ACmd.withFlagReads st i.meta cmd) i
      | .error _ => reqB
    | _ => reqB
  | r => r

/-- The engine path of a request on bundle `P`, for its journal line (C27-G). -/
def setPath (d : Daemon) (P : Pub) (job : Job) : IO Unit := do
  if let .agent cmd _ := job.req then
    match cmd with
    | .land .. | .refresh .. | .resolve .. =>
      job.path.set (if gateOn d.prov P.S.hollow then "hot" else "history")
    | .wsNew .. => job.path.set "merge"
    | _ => pure ()

def planInWith (d : Daemon) (f : Unit → Plan) (onChildEnd : IO Unit := pure ()) : IO (Option (Except String Plan)) := do
  let (st, out) ← planChildRaw (fun _ => ⟨(encodePlan (f ())).toArray⟩)
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  onChildEnd
  match st with
  | 0 =>
    match decodePlan out.toList with
    | some p => return some (.ok p)
    | none =>
      -- C27-R-childcap: say what happened. This is not the memory cap.
      logD "the planning child exited cleanly but its bytes did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  -- past the memory cap, measured as private resident memory (C27-R-childcap)
  | 5 => return some (.error "memory")
  | _ =>
    -- The old code reported this as the memory cap, which sent two production
    -- incidents (05:59 and 07:53 on 2026-12-13) looking for 40 GB that was never
    -- used. `mochid_fork.c` returns it for a crash, a non-zero exit (the plan
    -- throwing is `_exit 4`) or a short write.
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

theorem planInWith_eq (d : Daemon) (f : Unit → Plan) :
    planInWith d f (pure ()) = planIn d f := rfl

#print axioms planInWith_eq

def planPacketInWith (d : Daemon) (f : Unit → ByteArray) (onChildEnd : IO Unit := pure ()) : IO (Option (Except String Mochi.Remote.PlanReplyB.Packed)) := do
  let (st, out) ← planChildRaw f
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  onChildEnd
  match st with
  | 0 =>
    match Mochi.Remote.PlanReplyB.decode out with
    | some p => return some (.ok p)
    | none =>
      -- C27-R-childcap: say what happened. This is not the memory cap.
      logD "the planning child exited cleanly but its bytes did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  -- past the memory cap, measured as private resident memory (C27-R-childcap)
  | 5 => return some (.error "memory")
  | _ =>
    -- The old code reported this as the memory cap, which sent two production
    -- incidents (05:59 and 07:53 on 2026-12-13) looking for 40 GB that was never
    -- used. `mochid_fork.c` returns it for a crash, a non-zero exit (the plan
    -- throwing is `_exit 4`) or a short write.
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

def planReplyInWith (d : Daemon) (f : Unit → Plan) (onChildEnd : IO Unit := pure ()) : IO (Option (Except String Mochi.Remote.PlanReplyB.Packed)) :=
  planPacketInWith d (fun _ => Mochi.Remote.ReplanPacketB.planEnc (f ()) ByteArray.empty) onChildEnd

theorem planReplyInWith_eq (d : Daemon) (f : Unit → Plan) :
    planReplyInWith d f (pure ()) = planReplyIn d f := rfl

#print axioms planReplyInWith_eq

def planInMemoBytesWith (d : Daemon) (old : Mochi.Remote.ReplanViews.Memo) (ctx : List (Array Mochi.Tree.Op)) (encoded : Unit → ByteArray) (onChildEnd : IO Unit := pure ()) :
    IO (Option (Except String (Plan × Mochi.Remote.ReplanViews.Memo))) := do
  let (st, out) ← planChildRaw encoded
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  onChildEnd
  match st with
  | 0 =>
    match Mochi.Remote.ReplanViews.decode old ctx out.toList with
    | some p => return some (.ok p)
    | none =>
      logD "the planning child exited cleanly but its analysis packet did not decode; refused (not the memory cap)"
      return some (.error "plan")
  | 1 => return some (.error "time")
  | 3 => return none
  | 5 => return some (.error "memory")
  | _ =>
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "plan")

theorem planInMemoBytesWith_eq (d : Daemon) (old : Mochi.Remote.ReplanViews.Memo) (ctx : List (Array Mochi.Tree.Op)) (encoded : Unit → ByteArray) :
    planInMemoBytesWith d old ctx encoded (pure ()) = planInMemoBytes d old ctx encoded := rfl

#print axioms planInMemoBytesWith_eq

/-- Atomically retire an attempt. A watchdog may claim a live attempt for
refusal, but cannot refuse a retired plan or race it into the WAL. -/
def finishAttempt (d : Daemon) (aid : Nat) (job : Job) : IO Unit := do
  let why ← d.attempts.modifyGet fun m =>
    (m[aid]?.bind (fun (_,_,_,_,_,why) => why), m.erase aid)
  if let some why := why then job.refused.set (some why)

/-- The native child has ended; decoding is parent work under the same deadline. -/
def planningParent (d : Daemon) (aid : Nat) : IO Unit :=
  d.attempts.modify fun m => match m[aid]? with
    | some (t,r,j,_,deadline,why) => m.insert aid (t,r,j,false,deadline,why)
    | none => m

/-- Only the actual bounded child is exempt from the parent watchdog. Preparation,
packet decoding and fallback are not child work. The absolute deadline is retained. -/
def inPlanningChild (d : Daemon) (aid : Nat) (f : IO α) : IO α := do
  let mark := fun (child : Bool) => d.attempts.modify fun m =>
    match m[aid]? with
    | some (t,r,j,_,deadline,why) => m.insert aid (t,r,j,child,deadline,why)
    | none => m
  mark true
  try f finally mark false

/-- The old single-head checkout shortcut, forced inside the existing bounded
transport. A fork failure is a refusal, never an in-process reload. -/
def wsAttemptBounded (d : Daemon) (aid : Nat) (P : Pub) (job : Job) :
    IO (Except String (Option (List Action × ByteArray))) := do
  let (code,bytes) ← inPlanningChild d aid <| planChildRaw
    (fun _ => Mochi.Foot.wsEncode (wsNewOnBT job.now job.rt job.reqB.toReq P.S))
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  match code with
  | 0 => match Mochi.Foot.wsDecode bytes with
    | some result => return .ok result
    -- not the cap: the child exited 0 and its bytes did not decode (`planEnded`)
    | none => return .error "plan"
  | 1 => return .error "time"
  | 3 => return .error "worker unavailable"
  | 5 => return .error "memory"
  -- a crash, a non-zero exit or a short write: `mochid_fork.c` status 2, not the cap
  | _ => return .error "plan"

/-- The old recheck planner, with resolve preparation delayed into its child. -/
def retryValue (d : Daemon) (P : Pub) (job : Job) (memo : Mochi.Remote.ReplanViews.Memo)
    (rows : Option (List (ChangeId × List Flag))) : Plan :=
  (d.planMemo memo rows P.kept P.tab job.now (prepReq P.S job.reqB) P.S).1

theorem retryValue_eq (d : Daemon) (P : Pub) (job : Job)
    (memo : Mochi.Remote.ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag))) :
    retryValue d P job memo rows =
      (d.planMemo memo rows P.kept P.tab job.now (prepReq P.S job.reqB) P.S).1 := rfl

theorem retryValue_step_eq (d : Daemon) (P : Pub) (job : Job)
    (memo : Mochi.Remote.ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag)))
    {s : DStateT} (hs : planSnapT s = some P.S) :
    stepWith s job.now job.reqB (retryValue d P job memo rows) =
      waitStep (dNextT (fun now req S => (d.planMemo memo rows P.kept P.tab now req S).1) s)
        (job.now, prepReq P.S job.reqB) := by
  unfold stepWith
  rw [Mochi.Remote.ReplanDeadline.constant_request_eq hs job.now job.reqB (prepReq P.S job.reqB)]
  simpa only [retryValue] using
    (waitStep_const (mk := fun now req S => (d.planMemo memo rows P.kept P.tab now req S).1)
      hs job.now (prepReq P.S job.reqB))

#print axioms retryValue_eq
#print axioms retryValue_step_eq

/-- Preserve the existing packed encoder. The new retry needs no output memo,
so an empty parent graph context is sufficient; resolve preparation stays in the child. -/
def retryEncoded (d : Daemon) (P : Pub) (job : Job) (memo : Mochi.Remote.ReplanViews.Memo)
    (rows : Option (List (ChangeId × List Flag))) : ByteArray :=
  d.planMemoBytes.val memo rows P.kept P.tab job.now (prepReq P.S job.reqB) P.S []

theorem retryEncoded_eq (d : Daemon) (P : Pub) (job : Job)
    (memo : Mochi.Remote.ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag))) :
    retryEncoded d P job memo rows = Mochi.Remote.ReplanPacketB.encode memo []
      (d.planMemo memo rows P.kept P.tab job.now (prepReq P.S job.reqB) P.S) :=
  d.planMemoBytes.property memo rows P.kept P.tab job.now (prepReq P.S job.reqB) P.S []

theorem retryEncoded_roundtrip (d : Daemon) (P : Pub) (job : Job)
    (memo : Mochi.Remote.ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag))) :
    (Mochi.Remote.ReplanViews.decode memo [] (retryEncoded d P job memo rows).toList).map (·.1) =
      some (retryValue d P job memo rows) := by
  rw [retryEncoded_eq,Mochi.Remote.ReplanPacketB.encode_toList,
    Mochi.Remote.ReplanViews.packet_roundtrip]
  rfl

#print axioms retryEncoded_eq
#print axioms retryEncoded_roundtrip

/-- A retry never replays the flags table in the commit lane. Its entire pure
preparation, including a possible loaded-store fallback, stays inside the child.
Only the already sound input memo is retained; no parent-side tree context is built. -/
def retryBounded (d : Daemon) (P : Pub) (job : Job) (aid start : Nat) : IO Cand := do
  let budget := Mochi.Remote.ReplanDeadline.retryBudget d.L.landHardMs
  logD s!"retry kind={reqKind job.req} ws={reqWs job.req} gen={P.gen} budget_ms={budget} where=child"
  let bounded := fun (left : Nat) => { d with L := { d.L with landHardMs := left } }
  if (match job.req with | .agent (.wsNew ..) _ | .agent (.wsView ..) _ => true | _ => false) then
    let left := Mochi.Remote.ReplanDeadline.remaining start budget (← IO.monoMsNow)
    if left == 0 then return .capped "time"
    match ← wsAttemptBounded (bounded left) aid P job with
    | .error e => return .capped e
    | .ok (some (srv,bytes)) => job.path.set "bytes"; return .ws P.gen srv bytes
    | .ok none => pure ()
  let rows ← if !usesRows job.req then pure none else match P.rows with
    | some rows => pure (some rows)
    | none => do
      match ← d.rowsAt.get with
      | some (g,rows) => pure (if g == P.gen then rows else none)
      | none => pure none
  -- C31-R-conflicts-phases (2): refuse in milliseconds rather than replay. The
  -- guard used to require `d.prov` (`--hot`), so a daemon without it fell through
  -- to the replay instead. Measured on a clone at 1,933 changes with no usable
  -- table, that replay cost 119-123 s and exceeded a 24,000 MB child cap: it does
  -- not answer, it only takes two minutes to fail. `usesRows` is true for exactly
  -- `conflicts`, `resolve` and `refresh`. Behaviour change worth stating: where
  -- rows are unreachable these now fail FAST instead of slowly, a latency win and
  -- not a capability loss, because the slow path was measured to fail too.
  if usesRows job.req && rows.isNone then
    logD s!"retry kind={reqKind job.req} ws={reqWs job.req} flags not ready; refused without replay (prov={d.prov})"
    return .capped "preparation (flags not ready; retry)"
  let memo ← job.memo.get
  let left := Mochi.Remote.ReplanDeadline.remaining start budget (← IO.monoMsNow)
  if left == 0 then return .capped "time"
  let result ← inPlanningChild d aid <| planInMemoBytesWith (bounded left) memo []
    (fun _ => retryEncoded d P job memo rows) (planningParent d aid)
  match result with
  | some (.ok (p,_)) => return .plan P.gen job.reqB p
  | some (.error e) => return .capped e
  | none => return .capped "worker unavailable"

/-- One planning attempt for `job` on bundle `P`: exactly the value the serial
worker computed, from the same planner family (`d.plan`) and the same three inputs
(`rows`, `kept`, `tab`) it read from the refs — here read out of the pinned bundle
instead. It performs **no** server action, append, event write or reply: planning
only, so running it before its turn cannot be observed. -/
def attemptOn (d : Daemon) (P : Pub) (job : Job) (aid start : Nat) : IO Cand := do
  -- `workspace new` on a single head: its reply as bytes from the head texts
  -- (`wsNewOnB_eq`: no batch, and the server messages and bytes of `planOn`'s plan
  -- on the snapshot it stands for). With no batch the machine would deliver that
  -- plan on the same snapshot and wait again (`dNextB`, batch `none`), so the lane
  -- answers it without the machine.
  if (match job.req with | .agent (.wsNew ..) _ | .agent (.wsView ..) _ => true | _ => false) then
    if d.child then
      let left := Mochi.Remote.ReplanDeadline.remaining start d.L.landHardMs (← IO.monoMsNow)
      if left == 0 then return .capped "time"
      let short := { d with L := { d.L with landHardMs := left } }
      match ← wsAttemptBounded short aid P job with
      | .error e => return .capped e
      | .ok (some (srv,bytes)) => job.path.set "bytes"; return .ws P.gen srv bytes
      | .ok none => pure ()
    else
      if let some (srv,bytes) := wsNewOnBT job.now job.rt job.reqB.toReq P.S then
        job.path.set "bytes"
        return .ws P.gen srv bytes
  -- Each step before the child is forked is timed on its own, because every one of
  -- them used to run on the commit lane and none of them was in the journal: this is
  -- what the planner child's start waits for (C27-R-concurrency: the child starting
  -- long after the parent).
  let a0 ← IO.monoMsNow
  setPath d P job
  let a1 ← IO.monoMsNow
  -- `conflicts`, `resolve` and refresh read the snapshot's flags table (`planOnGI_itemsC`)
  let rows ← if usesRows job.req then withRows d P else pure none
  let a2 ← IO.monoMsNow
  let memo ← job.memo.get
  let planner := d.planMemo memo rows P.kept P.tab
  let req := prepReq P.S job.reqB
  let a3 ← IO.monoMsNow
  let ctx := Mochi.Remote.ReplanViews.context memo req P.S
  let f := fun (_ : Unit) => planner job.now req P.S
  let left := Mochi.Remote.ReplanDeadline.remaining start d.L.landHardMs (← IO.monoMsNow)
  if left == 0 then return .capped "time"
  let short := { d with L := { d.L with landHardMs := left } }
  let r ← if d.child then
      -- C27-D-overcap: planned in a child, so a plan past a cap ends the child alone
      match ← inPlanningChild d aid <| planInMemoBytesWith short memo ctx (fun _ =>
          d.planMemoBytes.val memo rows P.kept P.tab job.now req P.S ctx) (planningParent d aid) with
      | some (.ok (p, m)) =>
        job.memo.set (if d.keepMemo then m else Mochi.Remote.ReplanViews.empty)
        pure (Cand.plan P.gen req p)
      | some (.error what) => pure (Cand.capped what)
      | none => pure (Cand.capped "worker unavailable")
    else
      let (p, m) := f ()
      job.memo.set (if d.keepMemo then m else Mochi.Remote.ReplanViews.empty)
      pure (Cand.plan P.gen req p)
  let memoOut ← job.memo.get
  let memoHits := memoOut.old.align.countP fun e => memo.old.align.any fun q => decide (e.input = q.input)
  let viewCommon := memoOut.views.countP fun e => memo.views.any fun q => Mochi.Remote.TreeGuardMemo.same e.ops q.ops
  let treeCommon := memoOut.old.trees.countP fun e => memo.old.trees.any fun q => Mochi.Remote.TreeGuardMemo.same e.ops q.ops
  let a4 ← IO.monoMsNow
  -- C27-R-itemscost: which branch a refresh took, so a slow one is readable
  -- (`Remote.refreshBranch`); `-` for every other kind of request.
  let branch := match r with
    | .plan _ _ p => if reqKind job.req == "agent:refresh" then Mochi.Remote.refreshBranch p else "-"
    | _ => "-"
  logD s!"attempt kind={reqKind job.req} ws={reqWs job.req} pool={(poolUseOf job).name} gen={P.gen} gate_ms={a1 - a0} rows_ms={a2 - a1} prep_ms={a3 - a2} plan_ms={a4 - a3} branch={branch} memo_in={memo.old.align.length} memo_out={memoOut.old.align.length} memo_common_keys={memoHits} tree_keys_in={memo.old.trees.length} tree_keys_out={memoOut.old.trees.length} tree_common_keys={treeCommon} view_keys_in={memo.views.length} view_keys_out={memoOut.views.length} view_common_keys={viewCommon} where={if d.child then "child" else "process"}"
  return r

/-- `attemptOn` with its row in `d.attempts`, so the watchdog's time and memory caps
apply to it, and (unless it is the head ticket's retry, which must run) a slot of
the planning pool. Returns the candidate and how long the attempt took. -/
def attemptIn (d : Daemon) (P : Pub) (job : Job) (usePool : Bool)
    (reserved : Bool := false) : IO (Cand × Nat) := do
  if usePool && !reserved then poolTake d (poolUseOf job)
  let aid ← d.nextAttempt.modifyGet fun n => (n, n + 1)
  let t0 ← IO.monoMsNow
  let budget :=
    if reserved then HotRefresh.remaining d.L.landHardMs job.adm t0
    else if usePool then d.L.landHardMs else Mochi.Remote.ReplanDeadline.retryBudget d.L.landHardMs
  if reserved && budget == 0 then return (.capped "time", 0)
  d.attempts.modify (·.insert aid (t0, ← residentBytes, job, false, t0 + budget, none))
  let c ← try
      if d.child && !usePool then retryBounded d P job aid t0
      else if reserved then attemptOn {d with L := {d.L with landHardMs := budget}} P job aid t0
      else attemptOn d P job aid t0
    finally
      finishAttempt d aid job
      if usePool && !reserved then poolDrop d (poolUseOf job)
  let ms := (← IO.monoMsNow) - t0
  let c := match ← job.refused.get with | some why => Cand.capped why | none => c
  return (if ms >= budget then Cand.capped "time" else c, ms)

/-- The loaded hot refresh is a prepared candidate, just like a mapped
refresh. Explicit strict FIFO and in-process modes keep their own policy. -/
def hotRefresh (d : Daemon) (job : Job) : Bool :=
  d.prov && d.child && d.writeLane && MappedWriter.offLane job.reqB

def refuseRefresh (job : Job) (reason msg : String) : IO Unit := do
  job.noteRefusal reason
  job.answer.resolve (renderB job.rt (.fail msg))

def reservePlanner (d : Daemon) : IO Bool := do
  poolTry d (← d.pool.get)

/-- Never put a promise for unfinished work on the writer. The first
candidate and the optional replacement share one hard deadline. No
replanning on the serialized retry path, no fallback from a capped attempt. -/
def prepareHotRefresh (d : Daemon) (job : Job) : IO Unit := do
  let some P ← d.pub.get
    | return ← refuseRefresh job "unavailable" "No snapshot for refresh. Nothing written. Retry later.\n"
  unless ← reservePlanner d do
    return ← refuseRefresh job "pool-full" "Refresh planning pool busy. Nothing written. Retry later.\n"
  let (cv, ms) ← try
      let left := HotRefresh.remaining d.L.landHardMs job.adm (← IO.monoMsNow)
      if left == 0 then pure (Cand.capped "time", 0)
      else
        logD s!"hot-refresh attempt={if job.hotPrior.isSome then 2 else 1} gen={P.gen} budget_ms={left} request_id={job.journalTicket.2}"
        attemptIn d P job true true
    finally poolDrop d
  job.planMs.set ms
  let prev := job.hotPrior.getD (ms,0)
  job.phase.set s!" plan_ms={prev.1} replan_ms={if job.hotPrior.isSome then ms else 0} queue_ms={prev.2} off_lane=true"
  match cv with
  | .plan .. =>
    job.cand.resolve cv
    let _ ← d.jobs.send (← journalQueued d job)
    pure ()
  | .capped why =>
    logD (plannedEndLine (reqKind job.req) why)
    refuseRefresh job why (capRefusal job.req why ++ "(the server kept running)\n")
  | _ => refuseRefresh job "invalid-plan" "No valid refresh plan. Nothing written.\n"

def scheduleHotRefresh (d : Daemon) (job : Job) : IO Unit := do
  discard <| IO.asTask (prio := .dedicated) do
    try prepareHotRefresh d job
    catch _ => refuseRefresh job "preparation" "Refresh planning failed. Nothing written.\n"

/-- SPEED/writer-dispatch: re-plan a stale candidate OFF the lane and requeue it.

The stale branch used to call `attemptIn d P job false` inside the writer turn, so a
request whose bundle moved while it queued paid a full plan serially, with everything
behind it waiting: on the box to 2026-12-24, plans of about 155 s with queue_ms of
139-274 s, and one resolve holding the lane 742 s for a write of 0 ms.

This is `prepareHotRefresh`'s shape for the general case: take a planner slot, plan on the
bundle installed NOW, and send the job back through `journalQueued` for a fresh turn. The
lane is free the moment this is scheduled. Two bounds make the requeue safe:

* at most ONE hand-off per request, and that is PROVED, not assumed:
  `HotRefresh.retry_once` says a `.retry` implies the job had not been handed off before
  and had budget left, `retry_budget` says that after one hand-off no later state routes
  to `.retry` again (`∀ fresh, route true fresh limit t later ≠ .retry`), and
  `moved_again` says a still-stale candidate is then `.expired` or `.stale`. So the lane
  plans a request at most once however often its bundle moves; and
* the budget is `HotRefresh.remaining limit job.adm`, measured against the ORIGINAL
  admission, and `retry_budget` also gives `(later - t) + use ≤ limit` -- so a requeued
  job's remaining time only shrinks and it cannot cycle. That was the livelock risk worth
  checking before writing any of this, and it was already answered.

A refusal here is the ordinary one, not the refresh wording: this path serves every
command, and `capRefusal` already says what the cap was. -/
def replanOffLane (d : Daemon) (job : Job) (planMs queueMs : Nat) : IO Unit := do
  discard <| IO.asTask (prio := .dedicated) do
    try
      let some P ← d.pub.get
        | do job.noteRefusal "unavailable"
             job.answer.resolve (renderB job.rt (.fail "no snapshot to plan on; nothing written; retry\n"))
      unless ← reservePlanner d do
        job.noteRefusal "pool-full"
        return ← job.answer.resolve
          (renderB job.rt (.fail "the planning pool is busy; nothing written; retry\n"))
      let (cv, ms) ← try
          let left := HotRefresh.remaining d.L.landHardMs job.adm (← IO.monoMsNow)
          if left == 0 then pure (Cand.capped "time", 0)
          else do
            logD s!"replan-off-lane kind={reqKind job.req} ws={reqWs job.req} gen={P.gen} \
budget_ms={left} request_id={job.journalTicket.2}"
            attemptIn d P job true true
        finally poolDrop d
      job.planMs.set ms
      job.phase.set s!" plan_ms={planMs} replan_ms={ms} queue_ms={queueMs} off_lane=true"
      match cv with
      | .plan .. =>
        job.cand.resolve cv
        let _ ← d.jobs.send (← journalQueued d { job with offLanePrior := some (planMs, queueMs) })
        pure ()
      | .capped why =>
        logD (plannedEndLine (reqKind job.req) why)
        job.noteRefusal why
        job.answer.resolve (renderB job.rt (.fail (capRefusal job.req why ++ "(the server kept running)\n")))
      | _ =>
        job.noteRefusal "invalid-plan"
        job.answer.resolve (renderB job.rt (.fail "no valid plan off the lane; nothing written; retry\n"))
    catch _ =>
      job.noteRefusal "replan"
      job.answer.resolve (renderB job.rt (.fail "planning failed; nothing written; retry\n"))

/-- Install the bundle every plan is computed on (C27-R-planlane), after the machine
has published snapshot `S` and the lane has brought `tab` and the flags table to it.
`gen` counts installations, so it is monotone, and because this is called only from
the commit lane there is exactly one writer and one order — the machine's. That is
what makes the generation test enough: a generation names its whole bundle. -/
def publishPub (d : Daemon) (S : SnapT) (rows : Option (List (ChangeId × List Flag))) : IO Unit := do
  let g ← d.nextGen.modifyGet fun n => (n, n + 1)
  -- Publishing another append does not change an already numbered snapshot.
  -- Keep the bounded canonical dictionaries when unrelated work lands.
  let bases ← match ← d.pub.get with
    | some P => pure P.statusBases
    | none => IO.mkRef []
  d.pub.set (some ⟨g, S, rows, ← d.kept.get, ← d.tab.get, bases⟩)

/-- How the lane's own attempt ended: the machine moved and this job is the one it
will answer; or the job is already answered (or refused) and the machine did not. -/
inductive Laned where
  | step (s : DStateT)
  | answered

/-- The serial path, as the worker did it before C27-R-planlane: the lane plans the
request itself, with the table of the snapshot it is planned on (`rowsFor`), and
steps the machine. The lane takes this path when there is no bundle to plan on, when
the installed bundle does not describe the state the machine is waiting on, and when
there was no child to plan in. -/
def planHere (d : Daemon) (s : DStateT) (k : Nat × ReqB → DStateT) (job : Job) :
    IO Laned := do
  journalStage d "plan"
  let aid ← d.nextAttempt.modifyGet fun n => (n, n + 1)
  let t0 ← IO.monoMsNow
  d.attempts.modify (·.insert aid (t0, ← residentBytes, job, false, t0 + d.L.landHardMs, none))
  -- `workspace new` on a single head is still answered from the head texts without
  -- the machine (`wsNewOnB_eq`), as it was before the lane
  if (match job.req with | .agent (.wsNew ..) _ | .agent (.wsView ..) _ => true | _ => false) then
    if let some S ← d.snap.get then
      if let some (srv, bytes) := wsNewOnBT job.now job.rt job.reqB.toReq S then
        -- Retire before effects: the watchdog may already have refused this
        -- parent computation. A late checkout must not emit its audit event.
        finishAttempt d aid job
        match Mochi.Remote.ReplanDeadline.completion (← job.refused.get)
            ((← IO.monoMsNow) - t0) d.L.landHardMs (srv, bytes) with
        | .error why =>
          job.noteRefusal why
          job.answer.resolve (renderB job.rt (.fail (capRefusal job.req why)))
        | .ok (srv, bytes) =>
          job.path.set "bytes"
          discard <| performAll srv
          job.answer.resolve bytes
        return .answered
  -- `conflicts`, `resolve` and refresh read the snapshot's flags table (`planOnGI_itemsC`)
  let rows ← if usesRows job.req then
      match ← d.snap.get with
      | some S => rowsFor d S true
      | none => pure none
    else pure none
  let original := d.plan rows (← d.kept.get) (← d.tab.get)
  let planner := fun now req S => Mochi.Remote.LandBase.forB req (Mochi.Remote.ResolveReplyEffect.forB req (original now req S))
  -- the continuation of the machine under *this* planner, not the rows-free one the
  -- loop matched on
  let k := match dNextT planner s with
    | .wait k' => k'
    | _ => k
  let req := match ← d.snap.get with
    | some S => prepReq S job.reqB
    | none => job.reqB
  let s' ← IO.wait (Task.spawn (prio := .dedicated) fun _ => k (job.now, req))
  finishAttempt d aid job
  match Mochi.Remote.ReplanDeadline.completion (← job.refused.get)
      ((← IO.monoMsNow) - t0) d.L.landHardMs s' with
  | .error why =>
    job.noteRefusal why
    job.answer.resolve (renderB job.rt (.fail (capRefusal job.req why)))
    return .answered
  | .ok s' =>
    journalStage d "commit"
    return .step s'

/-- C27-R-writelane: a candidate that appends no change. `.ws` is batchless by
construction (`workspace new` emits its audit event and its bytes, no batch); a
planned candidate is batchless when its plan carries none. A capped or unplanned
candidate is not a candidate to bring forward. -/
def Cand.appendsNothing : Cand → Bool
  | .ws .. => true
  | .plan _ _ p => p.batch.isNone
  | _ => false

/-- Everything the channel can give right now, appended to what is already held.
Non-blocking: `tryRecv` is `none` when nothing is waiting. -/
partial def drainJobs (d : Daemon) (acc : List Job) : IO (List Job) := do
  match ← d.jobs.tryRecv with
  | some j => drainJobs d (acc ++ [j])
  | none => pure acc

/-- The first job whose plan is finished and appends nothing, and the rest in order. -/
partial def firstReadyBatchless : List Job → IO (Option (Job × List Job))
  | [] => pure none
  | j :: rest => do
    if ← j.cand.isResolved then
      let c ← IO.wait j.cand.result!
      if c.appendsNothing then
        return some (j, rest)
      else
        -- C27-R-refreshlane: say why a request that is READY still waits. A plan with
        -- a batch cannot be brought forward -- the store is an append-only log, so two
        -- appending commits in either order give the changes swapped ids. Without this
        -- line there is no way to tell from the journal whether a queued request was
        -- waiting for its own plan or was ineligible. A refresh is the case that
        -- prompted it: `Agent.refresh_store` says its store effect is identity or one
        -- `merge-heads`, and only the second carries a batch. Logged at most once per
        -- job, by its empty phase.
        if (← j.phase.get).isEmpty then
          j.phase.set s!" lane=ready-with-batch cand={c.name}"
          logD s!"a request ({reqKind j.req}) has its plan but it writes ({c.name}), so it keeps its place in the commit order (C27-R-refreshlane)"
    match ← firstReadyBatchless rest with
    | some (x, rest') => return some (x, j :: rest')
    | none => return none

/-- **C27-R-writelane: the next job to commit.** FIFO, with one exception.

Production: a `workspace new` waited 1,510 s in line at 09:09 on 2026-12-13 behind
slow landings, for under 3 s of work; earlier the same day a refresh planned for 677 s
while a land and a resolve whose own plans had finished waited 664 s and 568 s. 673's
lane plans in parallel but commits in admission order, so the head holds everything.

When the head's plan is **not finished yet**, a later candidate that **appends no
change** may commit first. `WriteLane.batchless_early_harmless` is why that is safe for
everyone else: such a plan does not advance the generation (`.deliver` calls
`publishPub` only when `p.batch.isSome`), so the queue's generation does not move,
every other request still gets exactly its serial FIFO answer, and the candidates
already planned on the installed bundle stay valid — nothing is invalidated and nothing
is replanned.

What it costs, and it is the price `ReadLane` already pays for reads: the request
brought forward is answered on the generation it was **admitted** on rather than the one
its turn would have given it, and its audit event takes its place in the log at the
commit. The lead accepted that on 2026-12-13, as the same weakening accepted for the
read lane in 684. `WriteLane.writeEarly_noAdvance` is the case where even that is exact;
`WriteLane.FpDisjoint` is the general condition, which this lane cannot test, because the
earlier requests are the ones still planning.

A candidate carrying a batch is never brought forward: the store is an append-only log,
so two appending commits in either order give the two changes swapped ids and do not
commute at all (`WriteLane.appending_writes_do_not_commute`), whatever their footprints
say. `--no-write-lane` restores 673's strict admission order. -/
partial def nextJob (d : Daemon) (pend : List Job) : IO (Option (Job × List Job)) := do
  let pend ← drainJobs d pend
  match pend with
  | [] =>
    -- nothing held: block for the next arrival, as the lane always did
    let some j ← IO.wait (← d.jobs.recv) | return none
    nextJob d [j]
  | head :: rest =>
    -- the head's plan is finished, or the lane is off: strict admission order
    if (← head.cand.isResolved) || !d.writeLane then return some (head, rest)
    match ← firstReadyBatchless rest with
    | some (j, rest') =>
      logD s!"a request ({reqKind j.req}) appends nothing and its plan is ready, so it commits ahead of {rest.length + 1} request(s) still being planned (C27-R-writelane)"
      j.phase.set s!" lane=write-early ahead_of={rest.length + 1}"
      return some (j, head :: rest')
    | none =>
      -- The head is still planning and nothing behind it is ready yet. Do NOT block on
      -- the head's own candidate: that is what held the queue, because a request that
      -- arrives while the head plans would never be looked at. Wait a moment for
      -- either, as `poolTake` waits for a pool slot, then look again.
      IO.sleep 10
      nextJob d pend

/-- Use the existing capped planning child. Only reply bytes or lease metadata
cross this boundary. A failed child can never authorize a resolve. -/
def coordinationWorker (d : Daemon) : Mochi.Shell.CoordIO.Worker := fun compute => do
  unless d.child do return compute ()
  let codec := Mochi.Coord.codec
  let (status, raw) ← planChildRaw (fun _ => (codec.enc (compute ())).toByteArray)
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  unless status == 0 do throw (IO.userError s!"coordination child refused ({status})")
  let some result := codec.decode raw.toList | throw (IO.userError "invalid coordination reply")
  return result

def coordinationCheck (d : Daemon) (job : Job)
    (evaluate : Mochi.Coord.Request → String → InputB → Mochi.Shell.CoordIO.Eval) :
    IO Bool := do
  let .agent cmd@(.resolve _ _ intent ..) inp := job.reqB | return false
  let some q := Mochi.Coord.request cmd job.lease | return false
  let some acts ← Mochi.Shell.CoordIO.check q (evaluate q intent inp) (coordinationWorker d)
    | return false
  job.answer.resolve (renderB job.rt (.acts acts))
  return true
/-- Interpret the daemon machine on the worker thread, its requests `ReqB`s
(`dNextT`; `drunR_drunB`: its runs are `dNextB`'s, planned with `mkOf`, since
`mkOfB_some`/`mkOfB_none` plan each as `mkOf` plans `r.toReq`). `cur` is the landing
being answered. Every other step does not plan (`dNext_congr`).

C27-R-planlane: this is now the **commit lane** alone. A request's plan is computed
off this thread, on the bundle published when it was admitted (`attemptIn` from
`handle`); at its FIFO turn the lane validates that candidate's generation against
the installed bundle and either accepts it or plans it again on the current one —
`ParallelPlan.recheck`, whose `recheck_eq` says the accepted plan is the old
planner's plan on the current generation either way, and whose `runFIFO_eq_serial`
says the whole ordered round is the serial fold's. Validation, the durable commit,
publication and the reply stay here, in admission order, as before. -/
partial def worker (d : Daemon) (s : DStateT) (cur : Option Job)
    (pend : List Job := []) : IO Unit := do
  -- The old `.emit _ k` branch discards this observation (`fastBootNext_sound`).
  let fast := if d.prov then Mochi.Remote.fastBootNextRows s
    else (fastBootNext s).map fun k => (k, none)
  if let some (k, rows) := fast then
    installBootRows d rows
    return ← worker d k cur pend
  let planner := fun now req S => Mochi.Remote.LandBase.forB req (Mochi.Remote.ResolveReplyEffect.forB req (d.plan none none none now req S))
  let (act, rows) := if d.prov then Mochi.Remote.dNextRows planner s
    else (dNextT planner s, none)
  installBootRows d rows
  match act with
  | .call x k => worker d (k (← sys x)) cur pend
  | .emit _ k => worker d k cur pend
  | .recv b k =>
    let (.wal ctl (some S) _ _) := s | throw (IO.userError "missing commit snapshot")
    let some job := cur | throw (IO.userError "missing commit request")
    d.policy.commit (writer job.reqB) (Thunk.mk fun _ => S.st.map Mochi.Foot.StoreRd.ofState) b (job.journalTicket.2,0) job.receipt
      (fun r => do
        job.noteRefusal "publication"
        job.answer.resolve (renderB job.rt r)
        worker d (.wal ctl (some S) none false) none pend)
      (fun _ => worker d k cur pend)
  | .wait k =>
    -- C27-R-writelane: FIFO, unless the head is still planning and a later
    -- candidate appends nothing (`nextJob`).
    finishTurn d
    let some (job, pend) ← nextJob d pend | return
    journalTurn d job (← IO.monoMsNow)
    -- C31-R-join-gates: the merge refusal goes FIRST. A request that may publish a
    -- merge without a joined-tree checker receipt must be told so; when
    -- `coordinationCheck` ran first it answered that request itself -- with a
    -- coordination verdict, or "no coordination snapshot" -- and the client never saw
    -- why its merge was refused. checked_refresh_gate asserts the reply names the
    -- joined-tree statement check, for every command and every malformed receipt.
    -- Mandatory for every client, including an older/raw protocol sender.
    -- A head header alone cannot replace the joined-tree checker receipt.
    if let .agent cmd inp := job.reqB then
      if Mochi.Foot.RequiredMerge.mayPublish cmd then
        if let some S := planSnapT s then
          if let .ok st := S.st then
            if let some r := Mochi.Foot.RequiredMerge.stateRefusal st cmd inp.base.toList inp.wsFacts then
              job.noteRefusal "admission"
              job.answer.resolve (renderB job.rt r)
              return ← worker d s none pend
    if ← coordinationCheck d job (fun q intent inp state now events =>
        match (planSnapT s).bind (fun S => S.st.toOption) with
        | none => some (Mochi.Coord.failure q "no coordination snapshot")
        | some st => Mochi.Coord.loaded q intent inp st state now events) then
      return ← worker d s none pend
    -- Read at the commit boundary, before effects or any replan. A new head
    -- invalidates a checked merge rather than silently changing its checked tree.
    if job.checkedHead.isSome then
      let actual := (planSnapT s).bind fun S => match S.st with
        | .ok st => some st.frontier
        | .error _ => none
      if let some r := Mochi.Remote.CheckedMerge.refusal job.checkedHead actual then
        job.noteRefusal "head"
        job.answer.resolve (renderB job.rt r)
        return ← worker d s none pend
    -- Check at commit, even when speculation planned two creations on the same
    -- generation. The earlier checkout's audit event reserves its name.
    if let .agent cmd _ := job.req then
      if let some acts ← Mochi.Shell.WsNewGuard.check job.adoptWorkspace cmd then
        job.noteRefusal "workspace"
        job.answer.resolve (renderB job.rt (.acts acts))
        return ← worker d s none pend
    -- its FIFO turn: what it spent queued is everything up to here
    let turn ← IO.monoMsNow
    journalStage d "candidate"
    let cand0 ← IO.wait job.cand.result!
    let waitMs := (← IO.monoMsNow) - turn
    let planMs ← job.planMs.get
    let here ← d.pub.get
    -- The snapshot the machine is waiting on. The old serial worker planned in a
    -- child only when this was `some` (otherwise in-process), and the lane keeps
    -- that: with no snapshot to pin a plan to, the request takes the serial path.
    let mSnap := planSnapT s
    -- `ParallelPlan.recheck`: the candidate if it was planned on the bundle this
    -- lane holds, else the plan on that bundle, computed now. The retry keeps the
    -- same request and the same frozen `now`, and skips the pool, so the eligible
    -- ticket is never held behind speculation for later ones.
    --
    -- Two things are tested, not one. The generation says the bundle is the one
    -- installed now; the log size says that bundle's snapshot is the snapshot this
    -- machine state is waiting on, which is `validatedWait_eq`'s hypothesis
    -- `planSnapT s = some (snapshots current)`. The daemon's snapshots only grow
    -- (`daemon_snaps`: each is `S0.after p`), so an equal log size identifies the
    -- same snapshot — the same kind of witness `rixFor` uses for a kept index and
    -- `loadKept` for a kept flags table. So the hypothesis is checked here rather
    -- than assumed of the scheduler.
    let agrees := match here, mSnap with
      | some P, some S0 => S0.l.size == P.S.l.size
      | _, _ => false
    -- the candidate was planned on that same bundle
    let fresh := agrees && match here, cand0.gen? with
      | some P, some g => g == P.gen
      | _, _ => false
    journalStage d "recheck"
    if hotRefresh d job then
      let queue := turn - job.journalTicket.1 + (job.hotPrior.map Prod.snd).getD 0
      match HotRefresh.route job.hotPrior.isSome fresh d.L.landHardMs job.adm (← IO.monoMsNow) with
      | .expired =>
        refuseRefresh job "time" (capRefusal job.req "time" ++ "(the server kept running)\n")
        return ← worker d s none pend
      | .stale =>
        refuseRefresh job "stale" "Main changed again during refresh. Nothing written. Retry refresh against the new head.\n"
        return ← worker d s none pend
      | .retry =>
        -- No effects from this candidate. Drop it before starting another
        -- attempt. Recheck all admission guards again on the next turn.
        let cand ← IO.Promise.new
        scheduleHotRefresh d {job with cand, hotPrior := some (planMs,queue)}
        return ← worker d s none pend
      | .accept => pure ()
    let (cand, replanMs) ←
      match cand0 with
      -- An attempt its own child ended at a cap is a **refusal**, not a stale plan.
      -- It carries no generation, so the freshness test below would call it stale
      -- and plan it again — spending the cap a second time and doubling the very
      -- wait this change exists to remove. The serial worker refused such a plan
      -- outright, and so does this.
      | .capped _ => pure (cand0, 0)
      | _ =>
        if fresh then pure (cand0, 0)
        else match here, agrees with
          -- SPEED/writer-dispatch: the bundle moved under this candidate. Planning it
          -- again HERE is what held the lane -- 155 s plans with 139-274 s of queue
          -- behind them, and a 742 s resolve whose write was 0 ms. Hand it off the lane
          -- and let the next request have its turn; `route` allows this ONCE per request
          -- (`.stale` afterwards, proved by `retry_budget`), and the budget is measured
          -- against the original admission, so a requeued job cannot cycle.
          | some P, true =>
            match HotRefresh.route job.offLanePrior.isSome false d.L.landHardMs job.adm
                    (← IO.monoMsNow) with
            | .retry =>
              replanOffLane d job planMs (job.adm - job.now)
              pure (Cand.offLane, 0)
            -- already handed off once, or the deadline is gone: the old behaviour, which
            -- is bounded because it then happens at most once per request
            | _ => attemptIn d P job false
          -- no bundle, or one that does not describe this state: the serial path
          | _, _ => pure (Cand.unplanned, 0)
    let tookMs := if fresh then planMs else replanMs
    -- `replanned=1` means there *was* a plan and the bundle had moved under it, so
    -- the speculation went to waste. `cand=` says what the attempt actually gave,
    -- so "no candidate at all" and "a candidate the cap ended" do not both read as
    -- a wasted replan.
    let had := cand0.gen?.isSome
    if hotRefresh d job then
      let prev := job.hotPrior.getD (planMs,0)
      job.phase.set s!" queue_ms={prev.2 + (turn - job.journalTicket.1)} plan_ms={prev.1} wait_ms={waitMs} replan_ms={if job.hotPrior.isSome then planMs else 0} replanned={if job.hotPrior.isSome then 1 else 0} off_lane=true cand={cand0.name}"
    else
      job.phase.set s!" queue_ms={turn - job.adm} plan_ms={planMs} wait_ms={waitMs} replan_ms={replanMs} replanned={if fresh || !had then 0 else 1} cand={cand0.name}"
    match cand with
    | .offLane =>
      -- handed off: the lane is free now and this job returns with its own ticket
      worker d s none pend
    | .capped what =>
      logD (plannedEndLine (reqKind job.req) what)
      job.noteRefusal what
      job.answer.resolve (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)
")))
      worker d s none pend
    | .ws _ srv bytes =>
      -- the `workspace new` reply the machine would deliver on this same snapshot
      -- before waiting again (`wsNewOnB_eq`): its server messages, then its bytes
      discard <| performAll srv
      job.answer.resolve bytes
      worker d s none pend
    | .plan _ req p =>
      let p := Mochi.Remote.ResolveRefusalGuard.guardB req p
      let p := match planSnapT s,p.batch with
        | some S,some _ => d.policy.plan (writer job.reqB) (Thunk.mk fun _ => S.st.map Mochi.Foot.StoreRd.ofState) p
        | _,_ => p
      let p := Mochi.Remote.ResolveReplyEffect.forB req p
      let p := Mochi.Remote.LandBase.forB req p
      if tookMs > d.L.landHardMs then
        -- planned past the cap (the watchdog stops a plan still running; this one
        -- ended): refuse it, as if it never arrived; nothing was written
        job.noteRefusal "time"
        job.answer.resolve (renderB job.rt (.fail (capRefusal job.req "time")))
        worker d s none pend
      else match Mochi.Remote.ReplanDeadline.enter 0 d.L.landHardMs tookMs s job.now req (some p) with
        | some s' =>
          journalStage d "commit"
          worker d s' (some job) pend
        | none =>
          -- the machine was not waiting for this plan after all (`waitStep_const`
          -- says it is, given the snapshot test above, so this is a guard): plan it
          -- on the lane instead, exactly as before this change
          if d.child then
            job.noteRefusal "validation"
            job.answer.resolve (renderB job.rt (.fail "the plan could not be validated; refused, nothing written; retry\n"))
            worker d s none pend
          else
            match ← planHere d s k job with
            | .step s' => worker d s' (some job) pend
            | .answered => worker d s none pend
    | .unplanned =>
      if d.child then
        job.noteRefusal "unplanned"
        job.answer.resolve (renderB job.rt (.fail "no bounded planning candidate; refused, nothing written; retry\n"))
        worker d s none pend
      else
        match ← planHere d s k job with
        | .step s' => worker d s' (some job) pend
        | .answered => worker d s none pend
  | .publish S0 k =>
    let S ← mapObjs S0
    let k := withSnapD S k
    d.tab.set none
    d.snap.set (some S)
    d.kept.set none
    setTab d S
    -- the flags table from `.mochi-flags`, if it is there (`rowsFor`; no replay at boot)
    let rows ← rowsFor d S false
    publishPub d S rows
    worker d k cur pend
  | .deliver p S k =>
    journalStage d "deliver"
    discard <| performAll p.server
    let snapBefore ← d.snap.get
    -- the snapshot before this landing and its batch (`PreK.ofSnap`, as `ofSnapL` holds it: `ofSnapL_eq`); no batch: `S` is the same snapshot
    if let some b := p.batch then
      d.kept.set (match ← d.snap.get with | some S0 => PreK.ofSnapLT S0 b | none => none)
      -- the keys this landing wrote, so the next checkpoint reply re-flattens only those
      -- (`CkptClone.docsExt_agree`); read off the batch's own objects, nothing recomputed
      d.ckptWrote.modify (· ++ CkptClone.wroteOf b.objs)
    let t0 ← d.tab.get
    d.tab.set none
    d.snap.set (some S)
    -- Finish the bundle before acknowledging. Reads pin `d.pub`, not `d.snap`:
    -- answering here used to let a completed land disappear from status/log
    -- until flags extension finished (C27-T-read-after-land).
    -- The line-id table moves to the new snapshot (`TabI.step`).
    stepTab d t0 S
    -- Bring the flags table up to date if no replay is needed (`rowsFor`).
    let rows ← rowsFor d S false
    -- A batchless plan leaves the snapshot, the kept state and the table as they
    -- were, so the installed bundle still describes them: keep its generation, and
    -- the candidates planned on it stay valid (C27-R-concurrency: "for a batchless
    -- plan ... keep the store generation unchanged").
    -- C27-R-refreshlane: a publish installs a new bundle and so invalidates every
    -- candidate planned on the old one. This line says whether the commit that
    -- published actually moved the snapshot, which is what `agrees` identifies a
    -- bundle by (its log size). Measured with it on a production copy: of eight
    -- commits, the six batchless ones published nothing and the two with a batch both
    -- grew the log, so there was no publish to avoid -- which is why the publishing
    -- rule below is left exactly as it is.
    if let some S0 := snapBefore then
      logD s!"commit batch={if p.batch.isSome then "some" else "none"} log_before={S0.l.size} log_after={S.l.size} published={p.batch.isSome}"
    if p.batch.isSome then publishPub d S rows
    -- Every read admitted after this promise resolves can now pin this bundle
    -- or a later one. A batchless plan keeps the already-current generation.
    if let some j := cur then
      j.durable.set (p.batch.any fun b => !b.objs.isEmpty)
      j.answer.resolve (renderB j.rt (← repairReply d j p))
    worker d k none pend
  | .refuse r k =>
    if let some j := cur then
      j.noteRefusal "wal"
      j.answer.resolve (renderB j.rt r)
    worker d k none pend
  | .done r =>
    if let some j := cur then
      j.noteRefusal "wal"
      j.answer.resolve (renderB j.rt (r.getD stopResp))
    logD "the store protocol stopped (a system call failed); exiting so the next start recovers"
    IO.sleep 300
    IO.Process.exit 1

/-- The read index for snapshot `S` (`Rix.readIx_eq` needs `Rix.of` of its state): the kept
one if it was built for a state of the same sizes (snapshots only grow, by `Snap.after`),
otherwise built now and kept. -/
def rixFor (d : Daemon) (S : SnapT) : IO Rix.Rix := do
  match S.st with
  | .error _ => return Rix.Rix.none
  | .ok st =>
    if let some ix ← d.rix.get then
      if ix.fits st then return ix
    let ix := Rix.Rix.of st
    d.rix.set (some ix)
    return ix

/-- The flattened lines for snapshot `S` (`Flat.readFl_eq`), kept as `rixFor` keeps the index. -/
def flatFor (d : Daemon) (S : SnapT) : IO Flat.Flat := do
  match S.st with
  | .error _ => return Flat.Flat.none
  | .ok st =>
    if let some fl ← d.flat.get then
      if fl.fits st then return fl
    let fl := Flat.Flat.of st
    d.flat.set (some fl)
    return fl

/-- The checkpoint's two expensive parts for snapshot `S`, kept as `flatFor` keeps the
lines: hashing every change and flattening every head key are 18.7 s and 3.2 s of a
Cove-sized reply and depend only on store state, so a clone of an unchanged store pays
neither (`CkptClone.ckptBodyOn_eq`: the kept parts build the body the proofs are about). -/
def ckptFor (d : Daemon) (S : SnapT) : IO CkptClone.Parts := do
  match S.st with
  | .error _ => return ⟨0, 0, [], []⟩
  | .ok st =>
    let old ← d.ckpt.get
    if let some p := old then
      if p.fits st then return p
    -- carry the kept parts across the landings since they were taken: the hashes are
    -- extended, and the docs keep every key no landing wrote (`CkptClone.extendOn_agree`).
    -- Only the first `wrote.length` entries are consumed, so a landing recorded while this
    -- was building is kept for the next one -- dropping too many keys only re-flattens
    -- them, dropping too few would be wrong.
    let wrote ← d.ckptWrote.get
    let p := (old.getD ⟨0, 0, [], []⟩).extendOn st wrote
    d.ckpt.set (some p)
    d.ckptWrote.modify (·.drop wrote.length)
    return p

/-- The writers index for snapshot `S` (`Flat.readBl_eq`), kept as `flatFor` keeps the lines. -/
def bixFor (d : Daemon) (S : SnapT) : IO Flat.Bix := do
  match S.st with
  | .error _ => return Flat.Bix.none
  | .ok st =>
    if let some bx ← d.bix.get then
      if bx.fits st then return bx
    let bx := Flat.Bix.of st
    d.bix.set (some bx)
    return bx

/-- The grouped writers index for snapshot `S` (`Flat.readSrG_eq`), kept as `bixFor` keeps its index. -/
def bixgFor (d : Daemon) (S : SnapT) : IO Flat.BixG := do
  match S.st with
  | .error _ => return Flat.BixG.none
  | .ok st =>
    if let some bg ← d.bixg.get then
      if bg.fits st then return bg
    let bg := Flat.BixG.of st
    d.bixg.set (some bg)
    return bg

/-- A read's reply: from the flattened lines (files, conflicts, tree, raw, blame, one change; `Flat.readFl2_eq`, `Flat.readBl_eq`), the index (change list,
history) or `planOn` (`Flat.readFl_eq`, `Rix.readIx_eq`, `readFl_other`, `readIx_other`). -/
def readReply (d : Daemon) (now : Nat) (rt : Http.Route) (req : Req) (S : SnapT) : IO ByteArray := do
  if let some wire := PullB.onT rt req S then return wire
  -- the reads from an index answer only forge queries (`uses_stateOnly`), which plan the
  -- same on the snapshot with no bytes (`planOn_hollow`), so they are given `S.hollow`;
  -- anything else is `readB`, the plan on the snapshot `S` stands for (`readB_eq`)
  let H := S.hollow
  -- C27-R-forge-files-null: a forge query read off main's flattened tree has no
  -- answer when main has no flattening, and must not reply null or `[]` as a
  -- readable main would. One test ahead of every reader below covers them all;
  -- `Flat.noTreeReply_none` is that nothing else changes, and
  -- `Http.forgeResponse_err` that what it replies is a 500, not a 200.
  if (match req with | .forge q => Mochi.Forge.Fast.needsTree q | _ => false) then
    if let some b := Flat.noTreeReply rt req H (← flatFor d S) then return b
  if Flat.usesRw req then return Flat.readRw now rt req H (← flatFor d S)
  if Flat.usesBd req then return Flat.readBd now rt req H (← flatFor d S) (← bixgFor d S) (← rixFor d S)
  if Flat.usesHs req then return Flat.readHs now rt req H (← rixFor d S)
  if Flat.usesSr req then return Flat.readSrG now rt req H (← flatFor d S) (← bixgFor d S) (← bixFor d S)
  if Flat.usesBl req then return Flat.readBl now rt req H (← flatFor d S) (← bixFor d S)
  if Flat.usesFl2 req then return Flat.readFl2 now rt req H (← flatFor d S)
  if Rix.usesIx req then return Rix.readIx now rt req H (← rixFor d S)
  return renderB rt (readBT now req S).reply

-- Only accept transfers a connection out of the kernel queue.
structure Connection where
  fd : UInt32

@[extern "mochid_listen"] opaque openListener (port : UInt16) : IO UInt32
@[extern "mochid_pending"] opaque listenerPending (listener : UInt32) : IO Bool
@[extern "mochid_accept"] opaque acceptOne (listener : UInt32) : IO UInt32
@[extern "mochid_recv"] opaque Connection.recv (c : Connection) (n : UInt32) (ms : UInt64) : IO ByteArray
@[extern "mochid_send"] opaque Connection.send (c : Connection) (data : @& ByteArray) : IO Unit
@[extern "mochid_shutdown"] opaque Connection.shutdown (c : Connection) : IO Unit
@[extern "mochid_close"] opaque Connection.close (c : Connection) : IO Unit

/-- Receive up to n bytes, or none on EOF or at the monotonic deadline. -/
def recvBy (c : Connection) (n deadline : Nat) : IO (Option ByteArray) := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return none
  let b ← c.recv n.toUInt32 (deadline - now).toUInt64
  return if b.isEmpty then none else some b

def sendClose (c : Connection) (b : Bytes) : IO Unit := do
  try c.send b.toByteArray; c.shutdown catch _ => pure ()

/-- Read a body of `len` bytes, allowing `idleMs` between chunks and `hard` for
the whole thing. The pause, not a rate, is what decides it has stopped coming,
so a client that keeps making progress is never refused for being slow; `hard`
is only a backstop against a trickle holding a slot. Says which of the two
failures happened, because they are not the same answer
(`Remote.bodyRefusal`, C27-R-resolve-read-400). -/
partial def readBodyIdle (c : Connection) (len idleMs hard : Nat) (acc : ByteArray) :
    IO (Except Mochi.Remote.BodyFail ByteArray) := do
  if acc.size ≥ len then return .ok (acc.extract 0 len)
  let now ← IO.monoMsNow
  let dl := min hard (now + idleMs)
  let some chunk ← recvBy c (min (len - acc.size) 1048576) dl
    | do
      -- `recvBy` answers `none` both at its deadline and at end of stream, which
      -- is why these two shared one message before: tell them apart by whether
      -- the deadline has in fact passed. A peer that closed before sending what
      -- its head declared gives a short body, not a stall.
      let t ← IO.monoMsNow
      return .error (if t < dl then .short acc.size len else .stalled acc.size len idleMs)
  if chunk.isEmpty then return .error (.short acc.size len)
  readBodyIdle c len idleMs hard (acc ++ chunk)


/-- `sendClose` of bytes already in an array: a reply from `renderB` (`renderB_eq`: the
bytes `Http.render` renders), with no list of them (C27-R). -/
def sendCloseB (c : Connection) (b : ByteArray) : IO Unit := do
  try c.send b; c.shutdown catch _ => pure ()

/-- Send a finished answer and name the socket write (C31-R-wsnew-span). For a
checkout reply of several megabytes this write is the largest part of the
request that no phase covered: a production `workspace new` left about 1.8 s of
its 4.8 s under no name at all, and there was no way to tell it from daemon
work. `endJob` reads the phase after this returns, so the name is on the line. -/
def sendAnswer (c : Connection) (job : Job) (body : ByteArray) : IO Unit := do
  let from_ ← IO.monoMsNow
  sendCloseB c body
  let to_ ← IO.monoMsNow
  job.phase.modify fun t => t ++ s!" send_ms={to_ - from_}"


/-- Send a checkpoint stream frame by frame: the head with the total the frames come to,
then each frame built, sent and dropped. Neither the daemon nor the client holds the whole
reply -- `streamOn` folds it into one array and cost the daemon about a gigabyte a request.
The bytes are `streamOn`'s (`CkptClone.streamOn_toList`, `payloadsOn_texts`,
`responseB_split`, `streamOn_size`, `frame_size`); the header is built without the text
table (`CkptClone.hdrCount_eq`). -/
def sendCkptStream (c : Connection) (st : Mochi.Impl.Fast.FState)
    (p : CkptClone.Parts) : IO Unit := do
  let e := ByteArray.emptyWithCapacity 0
  let n := CkptClone.textChunk
  let hs := CkptClone.toOpt p.hashes
  let frame (b : ByteArray) : ByteArray := Mochi.Impl.BCodec.barr.enc b e
  -- B1: the texts are main's only (`CkptClone.ckptTextIds`), built ONCE here -- it is a
  -- flatten of every head key -- and read both for the header's frame count and for the
  -- frames themselves (`CkptClone.hdrCount_eq`)
  let keys := CkptClone.chunk n (CkptClone.ckptTextIds st)
  let head := frame (CkptClone.hdrB.enc (CkptClone.hdrCount st hs keys.length) e)
  let tree := frame (CkptClone.treeB.enc (st.head.get Mochi.Impl.treePath).treeOps.toList e)
  let docs := frame (CkptClone.docsB.enc p.docs e)
  -- the live files' paths, last, so the client writes files without decoding the tree
  -- (`CkptClone.filesFromPaths_eq`); the tree frame is still sent, and kept on disk
  let files := frame (CkptClone.filesB.enc (CkptClone.filesOf st) e)
  -- the total, so the head can carry Content-Length: each text frame is built, measured
  -- and dropped, which costs the encoding twice and one frame of memory
  let mut total := head.size + tree.size + docs.size + files.size
  for ks in keys do
    total := total + (frame (CkptClone.chunkB.enc (CkptClone.textsFrame st ks) e)).size
  try
    c.send (CkptClone.responseHeadB 200 "application/octet-stream" total)
    c.send head
    c.send tree
    c.send docs
    for ks in keys do
      c.send (frame (CkptClone.chunkB.enc (CkptClone.textsFrame st ks) e))
    c.send files
    c.shutdown
  catch _ => pure ()

def busy (m : String) : Bytes :=
  Http.response 503 "text/plain" m.toUTF8.toList

def readFailureBytes (d : Daemon) (rid : Nat) (why : String) : IO ByteArray := do
  -- A reason may carry a detail after a colon (`basis-size:1892`). The tally and the
  -- journal's `reason=` keep the bare reason, so the detail cannot fragment them.
  let reason := (why.splitOn ":").headD why
  let detail := String.intercalate ":" ((why.splitOn ":").drop 1)
  noteReadFailure d rid reason
  if reason == "pool-full" then return (busy "optional status basis busy\n").toByteArray
  if reason == "basis-size" then
    return responseB 409 "text/plain"
      (s!"no status basis for change {detail}: this daemon could not keep one, so reading \
this workspace's status would not finish inside its read cap. The base may be conflicted \
on main, or its basis may be larger than --status-basis-mb. Run `mochi refresh` on this \
workspace to move it onto main; an operator can also raise --status-basis-mb.\n").toUTF8
  if reason == "basis-read" then
    return responseB 409 "text/plain"
      (s!"no status basis for change {detail}, and reading this workspace's status without \
one did not fit the read cap when it was tried. The base is conflicted on main, so it has \
no single-side basis, and its whole view has to be read key by key. Run `mochi refresh` on \
this workspace to move it onto main; an operator can also raise --read-soft-ms.\n").toUTF8
  if reason == "read-limit" then return responseB 413 "text/plain" "diff base exceeds the read limit\n".toUTF8
  if reason == "time" || reason == "memory" then
    return (busy s!"the read exceeded its {reason} cap\n").toByteArray
  return (busy s!"read failed ({reason}); retry\n").toByteArray

/-- Journal a refused request in the same shape as an answered one, with its
status and reason, and answer it (`headReason`, C27-R-refusal-journal). -/
def journalRefusal (d : Daemon) (kind target reason : String) (code : Nat)
    (since : Option Nat := none) (ws : String := "") (trace : String := "") : IO Unit := do
  let id ← beginReq d kind false ws since trace
  endReq d id target "refused" s!" status={code} reason={reason}"

def refuse (d : Daemon) (c : Connection) (kind target reason : String) (code : Nat)
    (msg : String) (since : Option Nat := none) (ws : String := "") (trace : String := "") : IO Unit := do
  journalRefusal d kind target reason code since ws trace
  sendClose c (Http.response code "text/plain" msg.toUTF8.toList)

/-- `refuse` for the 503s: the daemon is up but cannot take this request. -/
def refuseBusy (d : Daemon) (c : Connection) (kind target reason msg : String)
    (since : Option Nat := none) (ws : String := "") (trace : String := "") : IO Unit := do
  let id ← beginReq d kind false ws since trace
  endReq d id target "refused" s!" status=503 reason={reason}"
  sendClose c (busy msg)

/-- Only serve advertises MZ1. The project id body stays byte-identical. -/
def projectResponse (pid : String) : ByteArray :=
  let body := (pid ++ "\n").toUTF8
  ("HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n" ++
    s!"Content-Length: {body.size}\r\nMochi-Upload: mz1\r\n" ++
    "Cache-Control: no-store\r\nConnection: close\r\n\r\n").toUTF8 ++ body

/-- Both serve modes have checked the head and acquired the slot. Bound the
wire read by its own deadline and the expansion by the original class cap. -/
def readBodyOr (d : Daemon) (c : Connection) (h : Http.Head)
    (acc : ByteArray) (since : Nat) (trace : String := "") : IO (Option ByteArray) := do
  let now ← IO.monoMsNow
  let hard := now + d.L.bodyGraceMs + h.contentLength * 1000 / d.L.bodyRate
  match ← readBodyIdle c h.contentLength d.L.bodyIdleMs hard acc with
  | .ok b =>
    let received ← IO.monoMsNow
    logD s!"foot: pre {h.target} body bytes={b.size} ms={received-now}"
    if classOf h != .land || !Mochi.Shell.Upload.framed b then return some b
    match ← Mochi.Shell.Upload.decode b (bodyCap d.L .land) with
    | .ok raw =>
      logD s!"upload: wire_bytes={b.size} input_bytes={raw.size} unpack_ms={(← IO.monoMsNow)-received}"
      return some raw
    | .error code =>
      refuse d c "http" h.target "bad-upload" code
        (if code == 413 then "request too large\n" else "invalid upload frame\n") (since := since) (trace := trace)
      return none
  | .error bad =>
    let (code, msg) := Mochi.Remote.bodyRefusal bad
    refuse d c "http" h.target (match bad with | .stalled .. => "body-stalled" | .short .. => "short-body")
      code msg (since := since) (trace := trace)
    return none

/-- Read a head (up to the head limit, by its deadline): the head's length and the bytes read. -/
partial def readHeadBy (L : Limits) (c : Connection) (deadline : Nat) (acc : ByteArray) :
    IO (Option (Nat × ByteArray)) := do
  if let some n := Http.headEnd acc.toList then return some (n, acc)
  if acc.size > L.headBytes then return none
  let some chunk ← recvBy c 16384 deadline | return none
  if chunk.isEmpty then return none
  readHeadBy L c deadline (acc ++ chunk)

partial def readBodyBy (c : Connection) (len deadline : Nat) (acc : ByteArray) : IO (Option ByteArray) := do
  if acc.size ≥ len then return some (acc.extract 0 len)
  let some chunk ← recvBy c (min (len - acc.size) 1048576) deadline | return none
  if chunk.isEmpty then return none
  readBodyBy c len deadline (acc ++ chunk)


/-- Compute a read's reply on its own task; answer `503` at the soft deadline
(the slot is held until the computation ends). -/
def serveRead (d : Daemon) (rid : Nat) (c : Connection) (rt : Http.Route) (req : Req) : IO Unit := do
  let some S ← d.snap.get | sendClose c (busy "the store is not loaded yet\n"); return
  let now ← wallMs
  if let some r := (← d.active.get)[rid]? then
    d.reading.modify (·.insert rid r)
  let rT ← IO.asTask (prio := .dedicated) (readReply d now rt req S)
  let t := rT.map (prio := .dedicated) fun r => match r with
    | .ok b => b
    | .error e => renderB rt (.fail s!"{e}\n")
  -- A sleeping IO task occupies a shared worker for 30 seconds even after
  -- the read wins. A burst can fill every worker and delay a tiny reply until
  -- an old timer wakes. The UV timer has the same deadline without a worker.
  let tmo ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  let r ← IO.waitAny [t.map some (sync := true), Task.map (x := tmo) (sync := true) (fun _ => none)]
  match r with
  | some b => sendCloseB c b
  | none =>
    noteReadFailure d rid "soft-time"
    sendClose c (busy "the read took too long\n")
  -- the slot and the hard cap last until the computation ends
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase rid)) t
  discard <| IO.wait t

/-- The additive CLI replies use the same read slots, deadlines and snapshot
pinning as other forge reads. Only the output representation differs. -/
abbrev CliPaths := IO.Ref (Option (Nat × Option (List (Nat × List String))))

/-- Versioned complete CLI log routes; the forge's folded list is not a fallback. -/
def cliLogTarget (h : Http.Head) : Option (Bool × Nat) :=
  if h.method != "GET" then none else
  match Mochi.Impl.Cli.splitPath ((h.target.splitOn "?").headD "") with
  | ["api", "cli", "log-json"] => some (true, 0)
  -- `log-json/N` is `log-json` with the limit `-n N` gave, which the JSON reply
  -- used to discard (`LogAll.logRows`). Additive: `log-json` keeps meaning the
  -- whole log, so a client that does not know the limited route is unaffected.
  | ["api", "cli", "log-json", n] => n.toNat?.map (true, ·)
  | ["api", "cli", "log-all", n] => n.toNat?.map (false, ·)
  | _ => none

/-- Socket activation recognizes exactly the same complete-log routes. -/
theorem cliLogTarget_eq : @cliLogTarget = @CliGet.logTarget := rfl

def serveCliRead (d : Daemon) (rid : Nat) (paths : CliPaths) (c : Connection) (target : CliRead.Target)
    (logJson : Bool := false) : IO Unit := do
  let some P ← d.pub.get | sendClose c (busy "the store is not loaded yet\n"); return
  if let some r := (← d.active.get)[rid]? then
    d.reading.modify (·.insert rid r)
  let rT ← IO.asTask (prio := .dedicated) do
    if let .log n := target then return Mochi.Foot.LogAll.reply logJson n P.S.st
    match P.S.st with
    | .error _ => return CliRead.reply P.S.st target
    | .ok st =>
      -- A generation identifies this exact immutable published snapshot. The
      -- cache is private to the loaded accept loop and starts empty; entries
      -- are made only from that generation's live files (`replyPaths_eq`).
      let fs ← match ← paths.get with
        | some (gen, fs) =>
          if gen == P.gen then pure fs else do
            let fs := Mochi.Forge.Repo.files (Mochi.Forge.LogF.srcH st)
            paths.set (some (P.gen, fs)); pure fs
        | none => do
          let fs := Mochi.Forge.Repo.files (Mochi.Forge.LogF.srcH st)
          paths.set (some (P.gen, fs)); pure fs
      return CliRead.replyPaths P.S.st target fs
  let t := rT.map (prio := .dedicated) fun r => match r with
    | .ok b => b
    | .error e => responseB 500 "text/plain" s!"{e}\n".toUTF8
  -- A sleeping IO task occupies a shared worker for 30 seconds even after
  -- the read wins. A burst can fill every worker and delay a tiny reply until
  -- an old timer wakes. The UV timer has the same deadline without a worker.
  let tmo ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  let r ← IO.waitAny [t.map some (sync := true), Task.map (x := tmo) (sync := true) (fun _ => none)]
  match r with
  | some b => sendCloseB c b
  | none =>
    noteReadFailure d rid "soft-time"
    sendClose c (busy "the read took too long\n")
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase rid)) t
  discard <| IO.wait t

/-- Only values computed from this pinned generation enter the bounded cache.
No client-supplied file, timestamp or digest is a canonical baseline. -/
def statusBasisFor (P : Pub) (n : Nat) : IO (Option Mochi.Impl.Fast.WorkspaceB) := do
  let .ok st := P.S.st | return none
  unless st.mainSet.contains n do return none
  if let some (_, fs) := (← P.statusBases.get).find? (·.1 == n) then return some fs
  let some fs := Mochi.Impl.Agent.viewFilesBA (st.changeView n) | return none
  let size (w : Mochi.Impl.Fast.WorkspaceB) : Nat := w.foldl (fun z (p,b) =>
    z + b.size + p.foldl (fun z s => z + s.utf8ByteSize + 32) 64) 0
  let cap := 128 * 1024 * 1024
  if size fs > cap then return none
  P.statusBases.modify fun old =>
    let xs := (n, fs) :: (old.filter (·.1 != n)).take 3
    if xs.foldl (fun z x => z + size x.2) 0 ≤ cap then xs else [(n, fs)]
  return some fs

/-- An additive loaded-mode transport. The old status response body is kept
verbatim inside an envelope; exact references replace only unchanged bytes.
`StatusBasis.full_plan_eq`, `StatusRefs.unpack_pack` and `hint_roundtrip`
give the plan, request and persistent dictionary agreement respectively. -/
def statusRefsReply (P : Pub) (body : ByteArray) : IO ByteArray := do
  let some (ws, j, n, k, rs) := StatusRefs.requestB.decode body
    | return responseB 400 "text/plain" "invalid compact status\n".toUTF8
  let some canonical ← statusBasisFor P n
    | return responseB 409 "text/plain" "status needs the original planner\n".toUTF8
  let old ← if rs.any (·.2.isNone) then statusBasisFor P k else pure (some [])
  let some old := old | return responseB 409 "text/plain" "reference base unavailable\n".toUTF8
  let some files := StatusRefs.unpack old rs
    | return responseB 409 "text/plain" "reference path unavailable\n".toUTF8
  let p := StatusBasis.plan n canonical j ws files
  let hint := (n, StatusRefs.pack files canonical)
  let hint := if (StatusRefs.encode StatusRefs.hintB hint).size ≤ 1048576 then some hint else none
  return responseB 200 "application/octet-stream"
    (StatusRefs.encode StatusRefs.envelopeB (respForB version p.reply, hint))

/-- Uses the existing read admission, memory watchdog and both deadlines. A
soft refusal holds its slot until computation finishes, as other CLI reads do. -/
def serveStatusRefs (d : Daemon) (rid : Nat) (c : Connection) (body : ByteArray)
    (basis : Option Nat := none) (diffBasis : Bool := false) : IO Unit := do
  let some P ← d.pub.get | sendClose c (busy "the store is not loaded yet\n"); return
  if let some r := (← d.active.get)[rid]? then
    d.reading.modify (·.insert rid r)
  let rT ← IO.asTask (prio := .dedicated) do
    match basis with
    | none => statusRefsReply P body
    | some n =>
      let source : IO (Option Mochi.Impl.Fast.WorkspaceB) := do
        if !diffBasis then return ← statusBasisFor P n
        let .ok st := P.S.st | return none
        unless st.mainSet.contains n do return none
        return some (Mochi.Foot.RefreshRd.viewFilesAnyB (Mochi.Foot.Rd.ofState st) (some n))
      match ← source with
      | none => return responseB 409 "text/plain" "canonical status base unavailable\n".toUTF8
      | some fs =>
        if diffBasis && fs.foldl (fun z x => z + x.2.size) 0 > 128 * 1024 * 1024 then
          return responseB 413 "text/plain" "diff base exceeds the read limit\n".toUTF8
        return responseB 200 "application/octet-stream" (StatusRefs.encode StatusRefs.basisB (n, fs))
  let t := rT.map (prio := .dedicated) fun r => match r with
    | .ok b => b
    | .error e => responseB 500 "text/plain" s!"{e}\n".toUTF8
  let tmo ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  match ← IO.waitAny [t.map some (sync := true), Task.map (x := tmo) (sync := true) (fun _ => none)] with
  | some b => sendCloseB c b
  | none =>
    noteReadFailure d rid "soft-time"
    sendClose c (busy "the read took too long\n")
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase rid)) t
  discard <| IO.wait t

def withSlot (d : Daemon) (cls : Class) (act : IO Unit) : IO Bool := do
  let ok ← d.load.atomically (m := IO) (β := Bool) do
    match admit d.L (← get) cls with
    | some ld => set ld; pure true
    | none => pure false
  if !ok then return false
  try act finally d.load.atomically (m := IO) (β := Unit) (modify fun ld => release ld cls)
  return true

/-! ### Requests that need no place in the commit order (C27-R-readlane)

`Mochi.Remote.ReadLane` proves that a request whose answer leaves the generation
where it found it **commutes** with the commit order: taking it out changes no other
request's answer and no generation, and its own answer is the one the serial order
gives it on the generation it read (`readOnly_outside_commit`). So such a request can
be answered from the bundle it pinned without taking a ticket. -/

/-- `?mochi-auto=1` on the target: one of our own automation jobs (board SPEED).

The marker is a QUERY PARAMETER and not a header on purpose. `Http.Head` carries only
method, target, contentLength, chunked and auth, and it appears in `checkHead_cap` and
`checkHead_auth`, so a new header field would change proved statements. `classOf` already
reads `(h.target.splitOn "?").headD ""`, so `/api/v1?mochi-auto=1` is class `.land`
exactly as `/api/v1` is, and nothing about admission, the token check or the body caps
moves. -/
def autoOf (h : Http.Head) : Bool :=
  match (h.target.splitOn "?").drop 1 with
  | [] => false
  | q :: _ => (q.splitOn "&").contains "mochi-auto=1"

#guard autoOf { method := "POST", target := "/api/v1", contentLength := 0, chunked := false } == false
#guard autoOf { method := "POST", target := "/api/v1?mochi-auto=1", contentLength := 0, chunked := false } == true
#guard autoOf { method := "POST", target := "/api/v1?x=2&mochi-auto=1", contentLength := 0, chunked := false } == true
#guard autoOf { method := "POST", target := "/api/v1?mochi-auto=0", contentLength := 0, chunked := false } == false
#guard autoOf { method := "POST", target := "/api/v1?mochi-autos=1", contentLength := 0, chunked := false } == false
-- and the marker does not change the class, which is what keeps checkHead untouched
#guard classOf { method := "POST", target := "/api/v1?mochi-auto=1", contentLength := 0, chunked := false } == Class.land

/-- A server action that is only the audit event log: an `appendAfter` of
`.mochi/events.jsonl`. `wsNewPrefix` emits exactly one action, that event
(`wsNewPrefix_server_audit`), and it is the ONLY reason `workspace new` is not already in
`readOnlyCmd`. Anything else -- an append to the log, a write, an rmtree -- is not this,
so the test fails closed. -/
def isAuditEvent : ActionB → Bool
  | .appendAfter f _ => f == Mochi.Impl.Agent.eventsFile
  | _ => false

/-- The same test for the loaded path, whose `Plan.server` is `List Action` where the
mapped path's is `List ActionB` (`Remote/Server.lean` against `Remote/PlanReplyB.lean`).
Two one-line functions rather than a conversion, so neither path pays for the other. -/
def isAuditEventA : Mochi.Impl.Cli.Action → Bool
  | .appendAfter f _ => f == Mochi.Impl.Agent.eventsFile
  | _ => false

/-- A checkout asked for by our own automation: `workspace new`/`--view`, marked `auto`.
Its tree is what the automation reads; `headws` then removes the base marker, so it is
read-only by construction rather than by a flag. -/
def autoCheckout : Req → Bool
  | .agent (.wsNew ..) _ | .agent (.wsView ..) _ => true
  | _ => false

/-- Answer a read-only request off the commit lane, from the bundle published when it
was admitted. Returns false when it could not be answered that way, and the caller
then gives it a ticket as before: no bundle yet, no child to plan in, or — the check
worth having — a plan that writes after all. The kind says it writes nothing and
`ReadLane.ReadOnly` is what licenses skipping the order, so the plan is tested before
it is acted on rather than trusted; a misclassification costs a slow request its
place in the queue, never a lost write. It takes a pool slot and a row in
`d.attempts`, so the caps apply to it exactly as to a ticketed plan. -/
def readOnly (d : Daemon) (c : Connection) (job : Job) : IO Bool := do
  let some P ← d.pub.get | return false
  let (cv, ms) ← attemptIn d P job true
  match cv with
  | .plan _ _ p =>
    -- An agent's request must write nothing at all. One of OUR OWN automation checkouts
    -- may also leave the audit event behind: `wsNewPrefix` emits exactly that one action
    -- and nothing else, and it is the only reason `workspace new` is not already in
    -- `readOnlyCmd`. The event is then NOT performed -- an automation checkout is absent
    -- from `.mochi/events.jsonl` rather than recorded out of order, which is the honest
    -- of the two: the log's value is that an agent's workspace has an observable place
    -- in the order, and a scratch checkout by the statement checker has no business
    -- claiming one.
    --
    -- This is still a TEST on the plan that is about to be acted on, not a licence: a
    -- plan with a batch, or with any action that is not the audit event, takes the
    -- commit lane exactly as before.
    let onlyAudit := job.auto && autoCheckout job.req && p.server.all isAuditEventA
    if p.batch.isNone && (p.server.isEmpty || onlyAudit) then
      job.phase.set s!" read_ms={ms} lane=read{if onlyAudit && !p.server.isEmpty then " auto=1 event=dropped" else ""}"
      sendCloseB c (renderB job.rt p.reply)
      return true
    else
      logD s!"a request ({reqKind job.req}) was taken for read-only but its plan writes; it takes the commit lane instead"
      return false
  | .capped what =>
    logD (plannedEndLine (reqKind job.req) what)
    job.noteRefusal what
    job.phase.set s!" read_ms={ms} lane=read"
    sendCloseB c (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)\n")))
    return true
  | _ => return false

/-- One connection. -/
def handle (d : Daemon) (paths : CliPaths) (c : Connection) : IO Unit := do
  let L := d.L
  let t0 ← IO.monoMsNow
  let some (n, acc) ← readHeadBy L c (t0 + L.headMs) ByteArray.empty
    | refuse d c "http" "-" "slow-head" 400 "bad or slow request head\n" (since := t0)
  let some h := Http.parseHead (acc.extract 0 n).toList
    | refuse d c "http" "-" "bad-head" 400 "bad request\n" (since := t0)
  let trace := requestTrace (acc.extract 0 n)
  -- Compact status retains the original agent authentication and body cap,
  -- then takes a read slot: its proved plan has no batch or server actions.
  let compact := h.method == "POST" && h.target == "/api/cli/status"
  match checkHeadP L d.tok d.priv (if compact then { h with target := "/api/v1" } else h) with
  | .error (code, m) => refuse d c "http" h.target (headReason code) code m (since := t0) (trace := trace)
  | .ok cls =>
    let cls := if compact then Class.read else cls
    let slotFrom ← IO.monoMsNow
    let ran ← withSlot d cls do
      let slotMs := (← IO.monoMsNow) - slotFrom
      let t1 ← IO.monoMsNow
      let some body ← readBodyOr d c h (acc.extract n acc.size) t0 trace
        | pure ()                       -- readBodyOr has answered and journalled it
      let bodyMs := (← IO.monoMsNow) - slotFrom - slotMs
      let startReq (kind : String) (capped : Bool) (ws : String := "") :=
        beginReq d kind capped ws none trace slotMs (some t0) bodyMs
      let sendNow (bytes : ByteArray) (outcome : String) (phase : String := "") := do
        let rid ← startReq "http" false
        let sendFrom ← IO.monoMsNow
        sendCloseB c bytes
        endReq d rid h.target outcome (phase ++ s!" send_ms={(← IO.monoMsNow)-sendFrom}")
      let receivedAt ← IO.monoMsNow
      if h.method == "GET" && h.target == "/api/publication" then
        let rid ← startReq "publication" false
        sendClose c (Http.render (Http.text 200 d.policy.response) (.fail ""))
        endReq d rid h.target "answered"
        return
      if h.method == "GET" && h.target == "/api/checked-merge" then
        let rid ← startReq "checked-merge" false
        sendClose c (Http.render (Http.text 200 "mochi checked merge 2\n") (.fail ""))
        endReq d rid h.target "answered"
        return
      let basis := if h.method == "GET" then
          match Mochi.Impl.Cli.splitPath h.target with
          | ["api", "cli", "basis", n] => n.toNat?
          | ["api", "cli", "diff-basis", n] => n.toNat?
          | _ => none
        else none
      -- C27-R-project-id: the project's own identity, answered on the `serve` paths too.
      -- The inetd path has the same hook; `serve` dispatches here instead of through
      -- `Http.route`, which is why the first version answered 404 under `serve` and only
      -- worked under socket activation. Both serve paths need it (loaded and footprint).
      if h.method == "GET" && (h.target.splitOn "?").headD "" == "/api/project" then
        let rid ← startReq "project" true
        let lb ← try IO.FS.readBinFile logFile catch _ => pure ByteArray.empty
        match Mochi.Impl.Agent.ProjectGuard.projectId lb.toList with
        | some pid => sendCloseB c (projectResponse pid)
        | none =>
          sendClose c (Http.render
            (Http.text 404 "this store has no landed change to identify it by\n") (.fail ""))
        endReq d rid "/api/project" "answered"
        return
      if compact || basis.isSome then
        -- Attribution reads only the name prefix, not the complete file payload.
        let ws := (Mochi.Impl.BCodec.string.dec (body.extract 0 (min body.size 4096)) 0).map (·.1) |>.getD ""
        let kind := if compact then "status" else if (WorkspaceDiff.target h.method h.target).isSome then "diff-basis" else "status-basis"
        let rid ← startReq kind true ws
        serveStatusRefs d rid c body basis (WorkspaceDiff.target h.method h.target).isSome
        endReq d rid h.target "answered"
        return
      let logRequest := cliLogTarget h
      let logJson := (logRequest.map (·.1)).getD false
      if let some target := (logRequest.map (fun p => CliRead.Target.log p.2)).or (CliRead.parse h) then
        let rid ← startReq "cli" true
        serveCliRead d rid paths c target logJson
        endReq d rid "cli-read" "answered"
        return
      if HeadCk.isCkStream h then
        -- a head clone, as a stream of files (`HeadCk.streamFiles_eq`)
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "headck" true
        let fl ← flatFor d S
        sendCloseB c (HeadCk.ckStreamReplyB S.hollow fl)
        endReq d rid "/api/headck?stream" "answered"
        return
      if HistoriesPR.isGet h then
        -- every live path's full history (`HistoriesPR.text_eq`: `Views.historiesP`), from the index
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "historiesP" true
        sendCloseB c (HistoriesPR.reply S.st (← rixFor d S))
        endReq d rid "/api/forge/histories-path" "answered"
        return
      if let some (cid, f, fr, to) := FileAtR.parse h then
        -- a file's lines at a change, for the viewer's expand context (`FileAtR.reply_ok`:
        -- `Forge.Site.fileAtJ`, from the grouped writers of that one file)
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "fileat" true
        sendCloseB c (FileAtR.reply S.st (← bixgFor d S) cid f fr to)
        endReq d rid "/api/forge/file-at" "answered"
        return
      if HeadCk.isCkGet h then
        -- a head clone: main's checkpoint, from the flattened lines (`HeadCk.ckBody_ok`)
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "headck" true
        let fl ← flatFor d S
        sendCloseB c (HeadCk.ckReplyB S.hollow fl)
        endReq d rid "/api/headck" "answered"
        return
      if CkptClone.isCkptStream h then
        -- a checkpoint clone as frames: the client holds one frame rather than the whole
        -- body (`CkptClone.ckptBOfParts_observes`: what it rebuilds is this state's
        -- checkpoint; `hdr_commits`: the commitment is checkable from the first frame).
        -- Checked before the single-body route, whose target match also accepts `?stream`.
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "ckptstream" true
        let parts ← ckptFor d S
        match S.st with
        | .ok st => sendCkptStream c st parts
        | .error _ => sendCloseB c (CkptClone.streamReplyB S.st parts)
        endReq d rid "/api/ckpt?stream" "answered"
        return
      if CkptClone.isCkptGet h then
        -- a checkpoint clone: the commitment the server claims, then the checkpoint
        -- (`CkptClone.ckptBody_ok`; `ckptBody_accepted`: what the client accepts from it
        -- IS `checkpointOf` of this state). Loaded mode only -- the footprint path below
        -- does not route it, so in mapped mode it is an unknown route rather than a wrong
        -- answer (C27-R-rix is mochid2's).
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "ckpt" true
        sendCloseB c (CkptClone.ckptReplyB S.st (← ckptFor d S))
        endReq d rid "/api/ckpt" "answered"
        return
      if CkptClone.isCkptLog h then
        -- the store's log, for `mochi fetch-history` (`CkptClone.logReplyB_body`): with the
        -- objects it fetched by id, that is the two files a store is.
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "ckptlog" true
        sendCloseB c (CkptClone.logReplyB S.l)
        endReq d rid "/api/ckpt/log" "answered"
        return
      if let some i := CkptClone.parseObj h then
        -- one change's object by id: a checkpoint client's fetch oracle, serving exactly
        -- the bytes the checkpoint commits to (`CkptClone.objBody_bytes`), so a fetch over
        -- this route satisfies `FetchAgrees` (`served_fetch_agrees`) and hence answers every
        -- query as this daemon does (`ckpt_observes`).
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
        let rid ← startReq "ckptobj" true
        sendCloseB c (CkptClone.objReplyB S.st i)
        endReq d rid "/api/ckpt/obj" "answered"
        return
      -- the body is decoded in place (`IntakeB.reqOfB_eq`: `Http.reqOf (Http.route h body)`'s
      -- request); the route keeps the body's version byte, all a reply reads (`renderB_take`)
      let rt := routeB h body
      match reqOfB h body with
      | none =>
        let bytes := (Http.render rt (.fail "")).toByteArray
        match rt with
        | .now code _ _ =>
          if code ≥ 300 then sendNow bytes "refused" s!" status={code} reason=unknown-route"
          else sendNow bytes "answered"
        | _ => sendNow bytes "answered"
      | some (.error m) => sendNow (Http.render rt (.fail m)).toByteArray "refused:protocol"
      | some (.ok reqB) =>
        let checkedHead ← match Mochi.Remote.CheckedMerge.parseTarget h.target with
          | .ok h => pure h
          | .error msg => sendNow (Http.render rt (.fail msg)).toByteArray "refused:checked-head"; return
        let decodedAt ← IO.monoMsNow
        if let .agent (.status ..) inp := reqB then
          logD s!"status ingress bytes={body.size} files={inp.files.length} body_ms={receivedAt-t1} decode_ms={decodedAt-receivedAt}"
        -- Inspect the supplied bytes before queueing land or resolve. In particular,
        -- this also applies with absent/stale elaborated facts and to dead tactics.
        if let some reply := Mochi.Remote.TextGate.refusalB reqB then
          sendNow (Http.render rt reply).toByteArray "refused:source-text"
          return
        let req := reqB.light
        match cls, reqB with
        | .land, .agent .. =>
          let rid ← startReq (reqKind req) false (reqWs req)
          let p ← IO.Promise.new
          let pathRef ← IO.mkRef (reqPath req)
          let cand : IO.Promise Cand ← IO.Promise.new
          let planMs ← IO.mkRef (0 : Nat)
          let phase ← IO.mkRef ""
          let memo ← IO.mkRef Mochi.Remote.ReplanViews.empty
          let job : Job := ⟨autoOf h, ← wallMs, req, reqB, rt, ← IO.monoMsNow, p, pathRef, cand, planMs, phase, memo,
            Mochi.Impl.Agent.WsNewGuard.adoptsTarget h.target, ← IO.mkRef none, checkedHead,
            ← IO.mkRef none, Mochi.Coord.targetToken h.target, (0,rid), ← IO.mkRef false, none, none, none, none, none,
            -- offLanePrior: not yet re-planned off the lane (SPEED/writer-dispatch)
            none, none, none⟩
          -- C27-R-readlane: a request that writes nothing commutes with the commit
          -- order (`ReadLane.readOnly_outside_commit`), so it is answered from the
          -- bundle it pinned and never takes a ticket. This is what stops a
          -- ten-minute `conflicts` holding up the landings behind it, which is what
          -- production did between 04:05 and 04:16 on 2026-12-13.
          -- Our own automation's checkouts are offered the read lane too; `readOnly`
          -- tests the plan and hands it back to the commit lane if it writes anything
          -- beyond the audit event.
          let answered ← if readOnlyCmd req || (job.auto && autoCheckout req) then
              readOnly d c job
            else pure false
          unless answered do
            if hotRefresh d job then scheduleHotRefresh d job
            else
              -- C27-R-planlane: admission fixes the ticket (the channel's order) and the
              -- request's `now`; the plan is computed here and now, on the bundle
              -- published at this moment, while the tickets before it are committing.
              discard <| IO.asTask (prio := .dedicated) do
                -- the lane waits on `cand`, so it must be resolved on every path: an
                -- attempt that throws leaves the request to the lane's own serial path
                try
                  if let .agent (.resolve (tag :: _) ..) _ := job.reqB then
                    if tag == Mochi.Coord.marker then
                      cand.resolve .unplanned
                      return
                  match ← d.pub.get with
                  | some P =>
                    let (cv, ms) ← attemptIn d P job true
                    planMs.set ms
                    cand.resolve cv
                  | none => cand.resolve .unplanned
                catch e =>
                  logD s!"a planning attempt ({reqKind job.req}) failed ({e}); it is planned on the commit lane instead"
                  cand.resolve .unplanned
              let _ ← d.jobs.send (← journalQueued d job)
            sendAnswer c job (← IO.wait p.result!)
          endJob d rid (← pathRef.get) job
        | _, _ =>
          let rid ← startReq (reqKind req) true (reqWs req)
          serveRead d rid c rt reqB.toReq
          endReq d rid (reqPath req) "answered"
    if !ran then
      refuseBusy d c "http" h.target (if cls == .land then "land-queue-full" else "read-slots-full")
        (if cls == .land then "too many landings queued; retry\n" else "busy; retry\n")
        (since := t0) (trace := trace)

/-- Sample live attempts independently of the commit lane. A mapped child
can spend its whole budget planning before the job has a writer ticket.
Prefer the oldest slow child over a slow parent. Keep only counts and one
attempt id during the scan. The journal never formats the request itself. -/
def pollPlans (attempts : Std.HashMap Nat (Nat × Option Nat × Job × Bool × Nat × Option String))
    (now next : Nat) : Nat × Option String := Id.run do
  if now < next then return (next, none)
  let mut slow := 0
  let mut children := 0
  let mut selected : Option Nat := none
  let mut oldest := now
  for (aid, (start, _, _, child, _, _)) in attempts do
    if now - start >= 30000 then
      slow := slow + 1
      if (child && children == 0) || (child == (children != 0) && start < oldest) then
        selected := some aid
        oldest := start
      if child then children := children + 1
  let some aid := selected | return (now + 1000, none)
  let some (start, _, job, child, deadline, _) := attempts[aid]? | return (now + 1000, none)
  let line := s!"plan-stall attempt={aid} request_id={job.journalTicket.2} kind={reqKind job.req} in_child={child} elapsed_ms={now-start} budget_ms={deadline-start} slow_plans={slow} slow_children={children}"
  return (now + 60000, some line)

/-- Refuse expired parent plans without stopping the daemon. Retirement gates
all late results before effects. The separate raw-read watchdog remains unchanged. -/
partial def watchdog (d : Daemon) (nextSample nextPlan : Nat := 0) : IO Unit := do
  IO.sleep 100
  let now ← IO.monoMsNow
  -- C27-R-planlane: every planning attempt running now, not just one. An attempt in
  -- a child has its own caps (`planIn`); parent refusal is request-local too.
  for (aid, (start, rss0, job, inChild, deadline, why)) in ← d.attempts.get do
    unless inChild || why.isSome do
      let rss ← residentBytes
      let over := match rss0, rss with
        | some a, some b => b > a + d.L.landMemBytes
        | _, _ => false
      if now >= deadline || over then
        let reason := if over then "memory" else "time"
        let claimed ← d.attempts.modifyGet fun m => match m[aid]? with
          | some (t,r,j,false,deadline,none) =>
            (true,m.insert aid (t,r,j,false,deadline,some reason))
          | _ => (false,m)
        if claimed then
          job.noteRefusal reason
          job.answer.resolve (renderB job.rt (.fail (capRefusal job.req reason)))
          logD s!"a request ({reqKind job.req}) exceeded the {reason} cap while being planned; refused (nothing of it was written); attempt={aid} ws={reqWs job.req} elapsed_ms={now-start} budget_ms={deadline-start}"
  -- C27: each request's peak, and the memory cap over a whole read
  if let some rss ← residentBytes then
    d.active.modify fun m => m.fold (fun acc k r => acc.insert k { r with peak := max r.peak rss }) m
    -- a landing past its plan may be writing its batch: never exit then
    -- An off-lane attempt can coexist with a serialized batch in the WAL.
    let turn ← d.writerWatch.get
    let writing := turn.current.isSome || (← d.attempts.get).isEmpty && (← d.active.get).fold (fun b _ r => b || !r.capped) false
    for (id, r) in ← d.active.get do
      if r.capped && !writing && rss > r.rss0 + d.L.landMemBytes then
        logD s!"request id={id} kind={r.kind} ws={r.ws} grew resident memory by {mb (rss - r.rss0)} MB, past the {mb d.L.landMemBytes} MB cap; exiting (a read writes nothing)"
        IO.sleep 300
        requestRestart d
  let pending ← d.restartPending.atomically (m := IO) (β := Bool) get
  for (id, r) in ← d.reading.get do
    if !pending && now - r.t0 > d.L.readHardMs then
      logD s!"a read exceeded the hard time cap; exiting request id={id} kind={r.kind} ws={r.ws} elapsed_ms={now-r.t0} budget_ms={d.L.readHardMs}"
      requestRestart d
  let (next, line) := (← d.writerWatch.get).poll now nextSample d.L.landHardMs
  if let some msg := line then
    try logD msg catch _ => pure ()
  let (planNext, planLine) := pollPlans (← d.attempts.get) now nextPlan
  if let some msg := planLine then
    try logD msg catch _ => pure ()
  watchdog d next planNext

def parsePort (args : List String) : Nat :=
  match args.dropWhile (· != "--port") with
  | _ :: v :: _ => v.toNat?.getD 7878
  | _ => 7878

def flagNat (args : List String) (f : String) : Option Nat :=
  match args.dropWhile (· != f) with
  | _ :: v :: _ => v.toNat?
  | _ => none

/-- `Limits.default`, with overrides from the command line (for tests and tuning). -/
def limitsOf (args : List String) : Limits :=
  let L : Limits := {}
  { L with
    conns := (flagNat args "--conns").getD L.conns
    reads := (flagNat args "--reads").getD L.reads
    lands := (flagNat args "--lands").getD L.lands
    headMs := (flagNat args "--head-ms").getD L.headMs
    bodyIdleMs := (flagNat args "--body-idle-ms").getD L.bodyIdleMs
    readSoftMs := (flagNat args "--read-soft-ms").getD L.readSoftMs
    readHardMs := (flagNat args "--read-hard-ms").getD L.readHardMs
    landHardMs := (flagNat args "--land-hard-ms").getD L.landHardMs
    -- K8i/M8c: `--plan-child-mb` is the clearer name for the per-child memory cap
    -- (the RLIMIT every planning child -- land, refresh, status, workspace rm --
    -- forks under), so an operator can raise it per project. It takes precedence
    -- over the older `--land-mem-mb`; unset, both fall back to the current default,
    -- so nothing changes unless one is passed.
    landMemBytes := (((flagNat args "--plan-child-mb").orElse (fun _ => flagNat args "--land-mem-mb")).map
      (· * 1024 * 1024)).getD L.landMemBytes }
/-- Admission may queue four rounds of planning, with the old nine-slot floor.
Explicit `--lands` remains an override, including zero. -/
def limitsForPool (args : List String) (pool : Nat) : Mochi.Remote.Limits :=
  { limitsOf args with lands := (flagNat args "--lands").getD (max 9 (4 * pool)) }

/-- The original admission function is still used with the selected limit. -/
theorem limitsForPool_admit (args : List String) (pool : Nat) (ld : Mochi.Remote.Load) :
    Mochi.Remote.admit (limitsForPool args pool) ld .land =
      if ld.lands < (flagNat args "--lands").getD (max 9 (4 * pool)) then
        some { ld with lands := ld.lands + 1 } else none := by
  rfl

theorem limitsForPool_explicit {args : List String} {pool n : Nat}
    (h : flagNat args "--lands" = some n) :
    limitsForPool args pool = limitsOf args := by
  simp only [limitsForPool, limitsOf, h, Option.getD_some]

theorem limitsForPool_default {args : List String} {pool : Nat}
    (h : flagNat args "--lands" = none) :
    (limitsForPool args pool).lands = max 9 (4 * pool) := by
  simp [limitsForPool, h]

#guard (limitsForPool [] 1).lands == 9
#guard (limitsForPool [] 2).lands == 9
#guard (limitsForPool [] 8).lands == 32
#guard (limitsForPool [] 32).lands == 128
#guard (limitsForPool ["--lands", "2"] 8).lands == 2
#guard (limitsForPool ["--lands", "0"] 8).lands == 0
#guard (limitsForPool ["--conns", "99", "--lands", "2"] 8).conns == 99

theorem limitsForPool_read (args : List String) (pool : Nat) (ld : Load) :
    admit (limitsForPool args pool) ld .read = admit (limitsOf args) ld .read := by
  rfl

theorem limitsForPool_head (args : List String) (pool : Nat)
    (tok : Option String) (h : Http.Head) :
    checkHead (limitsForPool args pool) tok h = checkHead (limitsOf args) tok h := by
  rfl

def tokenFile (args : List String) : Option String :=
  match args.dropWhile (· != "--token-file") with
  | _ :: v :: _ => some v
  | _ => none

/-- Read the clean-boot files as arrays while the store lock is held. The
pure continuation is the old one (`fastBootArrays_follows`); all failures and
recovery cases resume the unchanged protocol machine. -/
def bootArraysFromFiles : IO (Option DStateT) := do
  try
    let ob ← IO.FS.readBinFile objFile
    let lb ← IO.FS.readBinFile logFile
    let dirty ← sys (.read Mochi.Crash.dirtyF)
    let start ← IO.monoMsNow
    let rss0 := (← residentBytes).getD 0
    let initial := Mochi.Remote.LoadedReplay.fast ob lb dirty
    logD (if initial.isSome then "boot: clean arrays, shared state replay" else "boot: protocol recovery")
    logD s!"boot state: wall_ms={(← IO.monoMsNow)-start} rss_start_kB={rss0 / 1024} rss_kB={(← residentBytes).getD 0 / 1024}"
    return initial
  catch _ =>
    logD "boot: protocol recovery"
    return none

/-- How many landings a boot will certify flag rows for. Above this the boot
takes the plain loader and derives its flags from that loaded state before
listening. Requests therefore do not pay a second full replay on a cold cache. The two loaders reach the SAME state --
`fastBootArraysRows_eq` -- so this chooses only whether the seed is produced,
never what is loaded. Certifying costs about 8 ms a landing at a thousand
landings and about 52 ms at seventeen thousand (C27-R-loadedboot-998), so an
unbounded boot is ten minutes on a Cove-sized store. -/
def bootRowsMax (args : List String) : Nat := (flagNat args "--boot-rows-max").getD 2000

def landingCount (lb : ByteArray) : Nat :=
  match Mochi.Impl.readRecords Mochi.Impl.Codec.bytes lb.toList with
  | (some rs, true) => rs.countP fun r => match r with | .land _ => true | _ => false
  | _ => 0

/-- The clean boot uses one certified replay for state and rows when hot
planning needs rows. Every protocol recovery still runs on the worker. -/
def bootRowsFromFiles (hot : Bool) (maxLandings : Nat) : IO (Option DStateT × Option Mochi.Remote.BootRowSeed) := do
  if !hot then return ((← bootArraysFromFiles), none)
  try
    let ob ← IO.FS.readBinFile objFile
    let lb ← IO.FS.readBinFile logFile
    let n := landingCount lb
    if n > maxLandings then
      let t0 ← IO.monoMsNow
      let initial ← bootArraysFromFiles
      logD s!"boot rows: not certified at boot: {n} landings above --boot-rows-max {maxLandings}; flags are warmed before serving; wall_ms={(← IO.monoMsNow)-t0}"
      return (initial, none)
    let dirty ← sys (.read Mochi.Crash.dirtyF)
    let t0 ← IO.monoMsNow
    let both := Mochi.Remote.fastBootArraysRows ob lb dirty
    logD (if both.isSome then "boot: clean arrays, shared rows" else "boot: protocol recovery")
    logD s!"boot rows: certified at boot for {n} landings (at or below --boot-rows-max {maxLandings}); wall_ms={(← IO.monoMsNow)-t0}"
    return match both with
      | some (initial, rows) => (some initial, rows)
      | none => (none, none)
  catch _ =>
    logD "boot: protocol recovery"
    return (none, none)

-- C31-R-one-serve: the loaded `serve` lived here, 121 lines of a second server that
-- announced "boot cache locator/index: disabled (loaded mode)" on every boot. Nothing
-- calls it now that `mochid serve` routes to `serveFoot`, so it is deleted rather than
-- left to rot as the path a flagless invocation used to fall into.

/-- `mochid projects check|list|caddy|route FILE [PATH]`: the registry, checked
(`Projects.parse`, `parse_valid`), for the box's scripts (install.sh, the per-project
units, the mirror, the forge site). `route` prints where a request path goes
(`Projects.route`), for tools/remote/projects_test.sh. -/
def projects (args : List String) : IO UInt32 := do
  let err ← IO.getStderr
  let usage := "usage: mochid projects check|list|caddy FILE | projects route FILE PATH\n"
  let file := match args with | _ :: f :: _ => some f | _ => none
  let some f := file | err.putStr usage; return 2
  -- `parseP`, so the registry's fifth field is read (board H12). `parseP_valid` gives the
  -- same `Valid` the old `parse_valid` did, so routing is unchanged.
  let qs ← match Projects.parseP (← IO.FS.readFile f) with
    | .ok qs => pure qs
    | .error e => do err.putStr s!"mochid projects: {f}: {e}\n"; return 2
  let ps := qs.map Projects.dropPriv
  let out ← IO.getStdout
  match args with
  | ["check", _] =>
    let pub := Projects.publicNames qs
    let prv := (qs.filter (·.priv)).map (fun q => (Projects.dropPriv q).name)
    out.putStr s!"ok: {qs.length} projects ({", ".intercalate pub}\
{if prv.isEmpty then "" else "; private: " ++ ", ".intercalate prv})\n"
  | ["list", _] =>
    -- the seventh field is the flag. The box's scripts read the first six positionally
    -- (tools/health/registry.py reads three), so appending is safe.
    for q in qs do
      let p := Projects.dropPriv q
      out.putStr s!"{p.name} {p.port} {Projects.storeOf p.name} {Projects.mirrorOf p.name} {p.github} {p.branch} {if q.priv then "private" else "public"}\n"
  -- `caddyP`: a private project gets NO route under the public host, so it is not
  -- reachable there at all (`caddyP_public`: with nothing private the bytes are the old ones)
  | ["caddy", _] => out.putStr (Projects.caddyP qs)
  | ["route", _, path] =>
    let segs := ((path.splitOn "?").headD "").splitOn "/" |>.drop 1
    match Projects.route ps segs with
    | some (port, segs') => out.putStr s!"{port} /{"/".intercalate segs'}\n"
    | none => out.putStr "none\n"
  | _ => err.putStr usage; return 2
  return 0

/-- `mochid flags-table`: write `.mochi-flags` for the store here, made while
loading it (`loadRows_eq`), outside the daemon and its memory cap, so the daemon
reads it instead of making it. Run it while the daemon is stopped (it takes the
store lock). -/
def flagsTable : IO UInt32 := do
  unless ← (mochiDir : System.FilePath).isDir do logD "no .mochi here"; return 1
  let some lock ← lockStore | logD "the store is locked by another process (stop mochid first)"; return 1
  let o ← readArr objFile
  let lb ← readArr logFile
  let t0 ← IO.monoMsNow
  match Mochi.Impl.Agent.loadRowsHashB o lb with
  | .error e => logD s!"the store does not load: {e}"; unlockStore lock; return 1
  | .ok (st, rows) =>
    let M := mainOf st
    saveKept ⟨lb.size, logHash lb, M.length, rows⟩
    -- C31-R-flags-peak: report the kernel's high-water mark, not the resident set at the end.
    -- `residentBytes` here read AFTER the rebuild freed its working set, so this line said
    -- rss_mb=1064 for a run whose externally sampled peak was 8,055 MB -- an eightfold
    -- understatement, and the same wrong-moment error as `endJob`'s `peak_mb` measuring the
    -- parent while the child spends the memory. A rebuild that reports 1 GB and needs 8 GB is
    -- how a box is OOM-killed by a tool that looked safe. `peakBytes` is VmHWM, which the
    -- kernel maintains for the process's whole life, and `flagsTable` is a short-lived command,
    -- so for this run it IS the rebuild's peak. The final figure is kept beside it, named for
    -- what it is, because the gap between the two is the thing worth seeing.
    logD s!"flags table: loaded {M.length} landings ({rows.length} flagged) into {flagsFile} ms={(← IO.monoMsNow) - t0} peak_mb={mb ((← peakBytes).getD 0)} rss_end_mb={mb ((← residentBytes).getD 0)}"
    unlockStore lock
    return 0


def footprintPhase (label : String) : IO Unit := do
  try
    let mut peak := 0
    for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
      if line.startsWith "VmHWM:" then peak := ((line.drop 6).trimAscii.toString.takeWhile Char.isDigit).toNat!
    -- the daemon's own clock: timing these from outside the process measures
    -- when the log was flushed, not when the phase ended (C31-G7-ready)
    logD s!"footprint phase {label}: at_ms={← IO.monoMsNow} rss_kB={(← residentBytes).getD 0 / 1024} peak_kB={peak}"
  catch _ => pure ()

/-- Writer metadata from raw edits, avoiding a transient expanded change. -/
def footprintWriterStep (get : Nat → Option Mochi.Impl.Fast.CObj) (i : Nat)
    (m : Std.HashMap (List String) (List Nat)) : Std.HashMap (List String) (List Nat) :=
  match get i with
  | none => m
  | some o => (o.edits.map (·.key)).eraseDups.foldl (fun m p => m.insert p (i :: m.getD p [])) m

theorem footprintWriterStep_eq (get : Nat → Option Mochi.Impl.Fast.CObj) (i : Nat)
    (m : Std.HashMap (List String) (List Nat)) :
    footprintWriterStep get i m = Mochi.Disk.stepG get i m := by
  cases ho : get i with
  | none => simp only [footprintWriterStep, Mochi.Disk.stepG, ho]
  | some o =>
    have hw : (Mochi.Forge.Thin.expandT o).writes = o.edits.map Mochi.Impl.Fast.CEdit.key := by
      simp only [Mochi.Forge.Thin.expandT, Mochi.Change.writes, List.map_map]
      congr 1
      funext e
      cases e <;> rfl
    simp only [footprintWriterStep, Mochi.Disk.stepG, ho, hw]

/-- Recover the store protocol without constructing a loaded snapshot. -/
partial def recoverFootprint (c : Mochi.Crash.Ctl) : IO Bool := do
  match Mochi.Crash.walNext c with
  | .call x k => recoverFootprint (k (← sys x))
  | .emit (.recovered ..) _ => return true
  | .emit _ k => recoverFootprint k
  | _ => return false

/-- The same clean-boot condition as fastOKB, using arrays for the large files.
A pending or torn batch takes the unchanged recovery program. -/
def bootFootprintArrays : IO (ByteArray × ByteArray) := do
  let canRead ← try
    let ob ← IO.FS.readBinFile objFile
    let lb ← IO.FS.readBinFile logFile
    match ← sys (.read Mochi.Crash.dirtyF) with
    | .enoent =>
      if Mochi.Impl.Fast.validB ob && Mochi.Impl.Fast.validB lb then pure (some (ob,lb))
      else pure none
    | _ => pure none
   catch _ => pure none
  if let some bytes := canRead then return bytes
  unless ← recoverFootprint .bootO do throw (IO.userError "the store protocol stopped during recovery")
  return (← IO.FS.readBinFile objFile, ← IO.FS.readBinFile logFile)

/-- Cache proposals are compared with the mandatory scan's canonical locator
and index, sharing its object hashes. bootScanLocated_eq and locatedIndex_eq
preserve the old builders on all inputs. Stamps are rejection hints only. -/
def footprintIndex (ob lb : ByteArray) (scanLocs : List (Mochi.Impl.Cli.Hash × Nat × Nat)) : IO
    (List (Mochi.Impl.Cli.Hash × Nat × Nat) × List (Nat × Nat × Nat)) := do
  let t0 ← IO.monoMsNow
  let miss ← IO.mkRef "cache unavailable"
  let reject := fun (why : String) => do miss.set why; pure none
  let dir := ".mochi/footprint"
  IO.FS.createDirAll dir
  let save := fun data => do
    let raw := Mochi.Disk.bootIndexDataB.enc data ByteArray.empty
    if ← Mochi.Disk.replaceTable s!"{dir}/boot-index-v1" raw then
      let stamp : Mochi.Disk.BootIndexStamp :=
        ⟨ob.size,(logHash ob).toNat,lb.size,(logHash lb).toNat,(logHash raw).toNat⟩
      discard <| Mochi.Disk.replaceTable s!"{dir}/boot-index-stamp-v1"
        (Mochi.Impl.Fast.frameB (Mochi.Disk.bootIndexStampB.enc stamp ByteArray.empty))
  let kept ← try
    let sr ← IO.FS.readBinFile s!"{dir}/boot-index-stamp-v1"
    let some (payload,endPos) := Mochi.Impl.Fast.unframeB sr 0 | reject "invalid stamp frame"
    if endPos != sr.size then reject "trailing stamp bytes" else
    let some stamp := Mochi.Disk.bootIndexStampB.decode payload | reject "invalid stamp encoding"
    if stamp.objLen > ob.size || stamp.logLen > lb.size then reject "cache prefix beyond store end" else
    if (logHashPrefix ob stamp.objLen).toNat != stamp.objH ||
        (logHashPrefix lb stamp.logLen).toNat != stamp.logH then reject "store prefix hash mismatch" else
    let raw ← IO.FS.readBinFile s!"{dir}/boot-index-v1"
    if (logHash raw).toNat != stamp.dataH then reject "cache payload hash mismatch" else
    let some data := Mochi.Disk.bootIndexDataB.decode raw | reject "invalid cache encoding"
    -- These guards only construct a proposal; exact canonical validation below
    -- does not assume this prefix was healthy or its cached rows were genuine.
    let newRs := Mochi.Impl.readRecords Mochi.Impl.Codec.bytes (lb.extract stamp.logLen lb.size).toList
    if !newRs.2 || newRs.1.isNone then reject "invalid appended log records" else
    let result := Mochi.Disk.locsIxMemo ob lb stamp.objLen stamp.logLen data.1 data.2
    let extended := stamp.objLen != ob.size || stamp.logLen != lb.size
    pure (some (result,extended))
   catch e => reject s!"cache read failed: {e}"
  let (data,accepted) := Mochi.Disk.checkedMemo (Mochi.Disk.locatedIndex ob lb scanLocs) (kept.map (·.1))
  let reason ← if accepted then
      let extended := kept.any (·.2)
      if extended then try save data catch _ => pure ()
      pure s!"reused: {if extended then "extended" else "saved"} proposal checked against mandatory scan (exact canonical validation passed)"
    else
      try save data catch _ => pure ()
      if kept.isSome then pure "rejected noncanonical cache proposal"
      else miss.get
  logD s!"boot cache locator/index: {if accepted then reason else "rebuilt: " ++ reason}; objects={data.1.length} changes={data.2.length} wall_ms={(← IO.monoMsNow)-t0}"
  return data

/-- The auxiliary files are canonical mapped tables. They may be rebuilt at
startup; all durable store changes still go through the WAL machine. -/
def prepareFootprint (ob lb : ByteArray) (scanLocs : List (Mochi.Impl.Cli.Hash × Nat × Nat)) : IO Mochi.Disk.RdTables := do
  footprintPhase "before scan"
  let small ← match Mochi.Disk.bootScanLocated ob lb scanLocs with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  footprintPhase "after scan"
  let dir := ".mochi/footprint"
  IO.FS.createDirAll dir
  let (locsP, ix) ← footprintIndex ob lb scanLocs
  footprintPhase "after index"
  unless ← Mochi.Disk.replaceTable s!"{dir}/index" (Mochi.Disk.encIx ix) do
    throw (IO.userError "could not write footprint index")
  let om ← Mochi.Disk.Mmap.open objFile
  let xm ← Mochi.Disk.Mmap.open s!"{dir}/index"
  let get := Mochi.Disk.changeAtMS om xm
  let order := small.storeOrder.toList
  let W := order.foldr (Mochi.Foot.writerStepGrouped get) {}
  footprintPhase "after writer map"
  let (kc,kb,wi,wc) := Mochi.Foot.writersTabsShared W 4096
  footprintPhase "after writer cells"
  for (name,bytes) in [("kc",Mochi.Disk.encTM Mochi.Disk.tabMagic kc),
      ("kb",kb.toByteArray),("wi",Mochi.Disk.encIx wi),
      ("wc",Mochi.Disk.encTM Mochi.Disk.tabMagic wc)] do
    unless ← Mochi.Disk.replaceTable s!"{dir}/{name}" bytes do
      throw (IO.userError s!"could not write footprint table {name}")
  let ownersP := Mochi.Disk.ownRowsScan get order
  let monoSt := Mochi.Disk.monoState get order (true,none)
  let base := small.storeOrder.size
  -- the stamp beside the tables: which files they were written from, so the
  -- next boot opens them instead of folding every change again (`FootStamp`)
  let st : Mochi.Disk.FootStamp :=
    { objLen := ob.size, objH := (logHash ob).toNat
      logLen := lb.size, logH := (logHash lb).toNat
      ixH := (logHash (Mochi.Disk.encIx (ix.take base))).toNat
      base := base, buckets := 4096
      monoB := monoSt.1, monoPrev := monoSt.2, owners := ownersP.toList }
  unless ← Mochi.Disk.replaceTable s!"{dir}/stamp" (Mochi.Disk.stampB.enc st ByteArray.empty) do
    throw (IO.userError "could not write the footprint stamp")
  footprintPhase "stamped tables"
  return {
    objects := om, index := xm
    keyCells := ← Mochi.Disk.Mmap.open s!"{dir}/kc"
    keyBytes := ← Mochi.Disk.Mmap.open s!"{dir}/kb"
    writerIndex := ← Mochi.Disk.Mmap.open s!"{dir}/wi"
    writerCells := ← Mochi.Disk.Mmap.open s!"{dir}/wc"
    buckets := 4096, base := small.storeOrder.size, small
    locs := locsP
    owners := ownersP
    mono := monoSt.1 }

/-- How many changes past the base a boot will read as the delta before it
rebuilds instead: the reads of those changes go through the mapped index one
change at a time, so the base is rewritten once the tail is this long. -/
def footDeltaMax : Nat := 4096

/-- How many changes past the stamped base a reuse may carry before the tables
are written again (C31-R-foot-tail). `footDeltaMax` is the bound the reuse is
*correct* under; this is the bound it is *worth* using under, and they are four
orders of magnitude apart.

Measured on a copy of production (2,100 changes, production's flags, the same
binary and machine): a forked plan costs about 1.15 s for every change in the
delta -- 246.5 s with a 267-change delta, 18.1 s with none -- while writing the
tables again costs 5.8 s once, at boot, off every request path. Break-even is
therefore about five changes, and production was carrying 267: its tables were
last written on 2026-12-17 and the daemon had accepted their tail at all 17
boots since, because 267 is far below 4096. Each boot logged exactly that --
"kept the stamped base of 1836 change(s), 248 in the delta" -- while the delta
grew 248, 251, 255, 260, 264, 267.

The accept path is what let them go stale: it rewrites only `index` and
re-opens `kb`/`kc`/`wi`/`wc`, extending the owners rows and the text order over
the tail in memory. Only `prepareFootprint` writes those four and the stamp. -/
def footTailMax : Nat := 5

/-- **Keep the tables a previous boot wrote** (C31-G7). The stamp beside them
says which files they were written from; the store files only grow, so when its
lengths and hashes are still a prefix of these ones, and the index's first
`base` entries hash as they did and point inside that objects prefix, the
tables are the writers of the first `base` changes of *this* store
(`Disk.reuse_written`), and the changes after them are the delta the reads
already handle (`KeyLsm.writers_split`). The owners rows and the text-order
state come from the stamp and are extended over the tail only
(`ownRowsScan_split`, `monoState_split`). Anything that does not match, or a
tail longer than `footDeltaMax`, answers `none`: the caller rebuilds. -/
def reuseFootprint (ob lb : ByteArray) (scanLocs : List (Mochi.Impl.Cli.Hash × Nat × Nat)) : IO (Option Mochi.Disk.RdTables) := do
  let dir := ".mochi/footprint"
  try
    let raw ← IO.FS.readBinFile s!"{dir}/stamp"
    let some st := Mochi.Disk.stampB.decode raw | return none
    unless st.covers (fun b => (logHash b).toNat) ob lb do return none
    footprintPhase "stamp checked"
    let small ← match Mochi.Disk.bootScanLocated ob lb scanLocs with
      | .ok s => pure s
      | .error e => throw (IO.userError e)
    footprintPhase "after scan"
    let order := small.storeOrder.toList
    if order.length < st.base then return none
    if order.length - st.base > footDeltaMax then
      logD s!"footprint tables: {order.length - st.base} changes past their base, over {footDeltaMax}; rebuilding"
      return none
    if order.length - st.base > footTailMax then
      -- C31-R-foot-tail: worth writing again rather than carrying. Every forked
      -- plan on this boot would otherwise fold this tail itself, at about 1.15 s
      -- a change; writing the tables costs 5.8 s once, here, before serving.
      logD s!"footprint tables: {order.length - st.base} changes past their base, over {footTailMax}; writing them again"
      return none
    let (locs, ix) ← footprintIndex ob lb scanLocs
    unless (logHash (Mochi.Disk.encIx (ix.take st.base))).toNat == st.ixH do
      logD "footprint tables: the index's covered entries are not the stamped ones; rebuilding"
      return none
    unless (ix.take st.base).all (fun x => x.2.1 + x.2.2 ≤ st.objLen) do
      logD "footprint tables: a covered entry points past the stamped objects; rebuilding"
      return none
    unless ← Mochi.Disk.replaceTable s!"{dir}/index" (Mochi.Disk.encIx ix) do return none
    let om ← Mochi.Disk.Mmap.open objFile
    let xm ← Mochi.Disk.Mmap.open s!"{dir}/index"
    let get := Mochi.Disk.changeAtMS om xm
    let tail := order.drop st.base
    let owners := (st.owners ++ (Mochi.Disk.ownRowsScan get tail).toList).toArray
    let monoSt := Mochi.Disk.monoState get tail (st.monoB, st.monoPrev)
    footprintPhase "extended over the tail"
    return some {
      objects := om, index := xm
      keyCells := ← Mochi.Disk.Mmap.open s!"{dir}/kc"
      keyBytes := ← Mochi.Disk.Mmap.open s!"{dir}/kb"
      writerIndex := ← Mochi.Disk.Mmap.open s!"{dir}/wi"
      writerCells := ← Mochi.Disk.Mmap.open s!"{dir}/wc"
      buckets := st.buckets, base := st.base, small
      locs := locs
      owners := owners
      mono := monoSt.1 }
  catch _ => return none

/-- The tables for this boot: the stamped ones when they still describe these
files, else written again. -/
def footprintTables (ob lb : ByteArray) : IO Mochi.Disk.RdTables := do
  let scanLocs := Mochi.Disk.locatedFrames ob
  -- the mandatory frame walk, which hashes every object: the largest phase of a
  -- kept mapped boot until `LocatedDense`'s digest (C27-R-bootcreep-dense), so
  -- it says how many frames it walked
  footprintPhase s!"located frames {scanLocs.length}"
  match ← reuseFootprint ob lb scanLocs with
  | some D =>
    logD s!"footprint tables: kept the stamped base of {D.base} change(s), {D.small.storeOrder.size - D.base} in the delta"
    return D
  | none => prepareFootprint ob lb scanLocs

/-- The text index contains checked spans of the immutable object prefix.
Only one decoded object and its numeric rows are live while it is written. -/
def prepareFootTexts (D : Mochi.Disk.RdTables) (ob lb : ByteArray) : IO (Option Mochi.Disk.Mmap) := do
  let t0 ← IO.monoMsNow
  let miss ← IO.mkRef "cache unavailable"
  let reject : String → IO (Option (ByteArray × Bool)) := fun why => do miss.set why; pure none
  let path := ".mochi/footprint/text-index"
  let stampPath := ".mochi/footprint/boot-text-stamp-v1"
  -- Cache data is auxiliary. Publish the checksum-framed stamp last; an
  -- interrupted write is a cache miss on the next boot.
  let save := fun raw count (scan : Bool × Option Nat) => do
    try
      let stamp : Mochi.Disk.BootTextStamp :=
        ⟨ob.size,(logHash ob).toNat,lb.size,(logHash lb).toNat,(logHash raw).toNat,
          D.small.storeOrder.size,count,scan.1,scan.2⟩
      discard <| Mochi.Disk.replaceTable stampPath
        (Mochi.Impl.Fast.frameB (Mochi.Disk.bootTextStampB.enc stamp ByteArray.empty))
    catch _ => pure ()
  let kept ← try
    let sr ← IO.FS.readBinFile stampPath
    let some (payload,endPos) := Mochi.Impl.Fast.unframeB sr 0 | reject "invalid stamp frame"
    if endPos != sr.size then reject "trailing stamp bytes" else
    let some stamp := Mochi.Disk.bootTextStampB.decode payload | reject "invalid stamp encoding"
    if stamp.objLen > ob.size || stamp.logLen > lb.size ||
        stamp.changes > D.small.storeOrder.size ||
        D.small.storeOrder.size-stamp.changes > 4096 then reject "cache prefix bounds or delta limit" else
    if (logHashPrefix ob stamp.objLen).toNat != stamp.objH ||
        (logHashPrefix lb stamp.logLen).toNat != stamp.logH then reject "store prefix hash mismatch" else
    let raw ← IO.FS.readBinFile path
    if (logHash raw).toNat != stamp.dataH || stamp.count >= 256^8 ||
        stamp.count % 3 != 0 || raw.size != 16+8*stamp.count then reject "cache payload hash or size mismatch" else
    let tm ← Mochi.Disk.Mmap.open path
    let magic := if stamp.sorted then Mochi.Disk.tabMagicS else Mochi.Disk.tabMagic
    if tm.u64 0 != magic || tm.u64 8 != stamp.count then reject "cache header mismatch" else
    -- Bound the tail allocation. Old rows remain numeric bytes throughout.
    let mut chunks : List (List (Nat × Nat × Nat)) := []
    let mut added := 0
    for i in [stamp.changes:D.small.storeOrder.size] do
      let rows := Mochi.Disk.checkedTextSpans D D.small.storeOrder[i]!
      added := added+rows.length
      if added > 100000 then
        miss.set "appended row limit"
        return none
      chunks := rows::chunks
    let rows := chunks.reverse.flatten
    let cells := Mochi.Disk.ixCells rows
    if !(cells.all (· < 256^8)) || stamp.count+cells.length >= 256^8 then reject "appended cell bounds" else
    let extended := stamp.objLen != ob.size || stamp.logLen != lb.size
    let out := if extended then
      Mochi.Disk.appendTextRows raw stamp.count (stamp.sorted,stamp.prev) rows else raw
    pure (some (out,extended))
   catch e => reject s!"cache read failed: {e}"
  -- Exact streaming verification checks one object's numeric chunk at a time.
  -- verifyTextBytes_sound certifies the whole original encIx and recomputes
  -- count/sorted/prev without constructing or writing a replacement table.
  if let some (raw,extended) := kept then
    if let some (count,scan) := Mochi.Disk.verifyTextBytes raw
        (Mochi.Disk.checkedTextSpans D) D.small.storeOrder.toList then
      if extended then
        unless ← Mochi.Disk.replaceTable path raw do
          logD s!"boot cache text index: rebuilt: verified extension write failed; unavailable wall_ms={(← IO.monoMsNow)-t0}"
          return none
      save raw count scan
      logD s!"boot cache text index: reused: {if extended then "extended" else "saved"} proposal checked in place (exact canonical validation passed); texts={count/3} wall_ms={(← IO.monoMsNow)-t0}"
      return some (← Mochi.Disk.Mmap.open path)
  -- Hashes do not establish canonicality. Run the unchanged streaming builder
  -- once and compare exact bytes before accepting any proposal. One object's
  -- decoded rows are live at a time; do not materialize textSpanRows here.
  let failed := fun (why : String) => do
    logD s!"boot cache text index: rebuilt: {why}; unavailable wall_ms={(← IO.monoMsNow)-t0}"
    pure none
  unless ← Mochi.Disk.replaceTable path (Mochi.Disk.encIx []) do return ← failed "initial write failed"
  let mut count := 0
  let mut scan : Bool × Option Nat := (true,none)
  let mut changes := 0
  for c in D.small.storeOrder do
    let rows := Mochi.Disk.checkedTextSpans D c
    let cells := Mochi.Disk.ixCells rows
    if !(cells.all (· < 256^8)) || count+cells.length >= 256^8 then return ← failed "canonical cell bounds"
    unless cells.isEmpty do
      if (← writePath path (Mochi.Disk.cellsBA cells.toArray) 1) != 0 then return ← failed "row write failed"
    count := count+cells.length
    scan := rows.foldl Mochi.Disk.textOrderStep scan
    changes := changes+1
    if changes % 4000 == 0 then logD s!"footprint text index {changes}/{D.small.storeOrder.size} changes; {count/3} texts"
  let magic := if scan.1 then Mochi.Disk.tabMagicS else Mochi.Disk.tabMagic
  if (← writePath path (Mochi.Disk.hdrB magic count) 0) != 0 then return ← failed "header write failed"
  unless ← fsyncPath path do return ← failed "fsync failed"
  let canonical ← IO.FS.readBinFile path
  let (verified,accepted) := Mochi.Disk.checkedMemo canonical (kept.map (·.1))
  save verified count scan
  let reason ← if accepted then
      pure s!"full canonical validation required; {if kept.any (·.2) then "extended" else "saved"} proposal matched (exact canonical validation passed)"
    else if kept.isSome then pure "rejected noncanonical cache proposal"
    else miss.get
  logD s!"boot cache text index: rebuilt: {reason}; texts={count/3} wall_ms={(← IO.monoMsNow)-t0}"
  return some (← Mochi.Disk.Mmap.open path)

#print axioms footprintWriterStep_eq



abbrev FootSnapshot := Mochi.Remote.RdMachine.SnapF
abbrev FootState := Mochi.Remote.DaemonReplyB.State
abbrev FootOps := Mochi.Remote.RdMachine.FOps

/-- One atomic publication: readers pin matching reads and flag rows. -/
structure FootPublication where
  gen : Nat
  snapshot : FootSnapshot
  rows : Option (List (Mochi.ChangeId × List Mochi.Flag))
  /-- Pinned with its reader. Built by buildFlatPrefix; extension preserves
  TabIFor, and advanceFlatRd_eq/ok moves it by the canonical loaded step. -/
  flat : Option Mochi.Impl.Fast.TabI
  saved : Option Mochi.Foot.FlatBootReuse.SavedRows
  rendered : Mochi.Remote.Publication.Rendered

/-- Once publication is pinned, the bootstrap fallback cannot affect the table
selected by any request or subsequent publication. -/
theorem publishedFlat_ignores_bootstrap (P : FootPublication)
    (bootstrap : Option Mochi.Impl.Fast.TabI) :
    ((some P).map (·.flat)).getD bootstrap = ((some P).map (·.flat)).getD none := rfl

#print axioms publishedFlat_ignores_bootstrap

/-- A completed warmup can fill only the publication it pinned. -/
def rowsAtFoot (gen : Nat) (rows : List (ChangeId × List Flag)) :
    Option FootPublication → Option FootPublication :=
  Option.map fun P => if P.gen == gen then {P with rows := some rows} else P

theorem rowsAtFoot_same (P : FootPublication) (rows : List (ChangeId × List Flag)) :
    rowsAtFoot P.gen rows (some P) = some {P with rows := some rows} := by
  simp [rowsAtFoot]

theorem rowsAtFoot_other (P : FootPublication) (gen : Nat)
    (rows : List (ChangeId × List Flag)) (h : P.gen ≠ gen) :
    rowsAtFoot gen rows (some P) = some P := by
  simp [rowsAtFoot,h]

theorem rowsAtFoot_snapshot (gen : Nat) (rows : List (ChangeId × List Flag))
    (P : Option FootPublication) :
    (rowsAtFoot gen rows P).map (·.snapshot) = P.map (·.snapshot) := by
  cases P with
  | none => rfl
  | some P => simp only [rowsAtFoot,Option.map_some]; split <;> rfl

#print axioms rowsAtFoot_same
#print axioms rowsAtFoot_other
#print axioms rowsAtFoot_snapshot

structure FootRuntime where
  pub : IO.Ref (Option FootPublication)
  /-- Immutable prefix metadata; positive entries remain valid across successful
  extensions (`KeyCache.valid_extend`). Appended IDs use the pinned reader. -/
  keys : Thunk Mochi.Foot.KeyCache
  packed : Mochi.Foot.PackedKeys.Cells
  keys_eq : keys.get = Mochi.Foot.PackedKeys.cache packed
  flat : Option Mochi.Impl.Fast.TabI
  /-- The compact status route's canonical bases, read from the mapped tables
  (`Mochi.Foot.basisRd_eq`). Bounded exactly as the loaded route bounds its own. -/
  bases : IO.Ref (List (Nat × Mochi.Impl.Fast.WorkspaceB))
  saved : IO.Ref (Option Mochi.Foot.FlatBootReuse.SavedRows)
  objectPrefix : Mochi.Shell.FlatBootStamp.Prefix
  raw : Mochi.Disk.Mmap
  bootHead : Option Nat
  paths : Option Mochi.Foot.FlatBootReuse.SavedRows
  /-- Change numbers the producer could build no basis for: the negative dual of
  `bases`. `bases` is consulted with no generation check at all, so the daemon ALREADY
  relies on a numbered change's basis being immutable; this relies on exactly that and
  nothing more. Bounded to 64 numbers. Only the producer's own `none` is remembered --
  never "not on main", which a later join can change, and never the snapshot or size
  causes. -/
  noBasis : IO.Ref (List Nat)
  /-- Base changes whose whole-view status read did NOT fit the read budget: the fall-back
  that `.ok none` takes when there is no basis, read key by key over every live file.
  C31-R-status-nonhead-base (c), bounded. Refusing the fall-back outright was measured to
  be wrong -- on this store it answers correctly in 12-20 s, so refusing at once would turn
  a slow-but-working read into a refusal for every join-based workspace. What cannot work
  is a read that does not fit: past `readSoftMs` the client already has its 503, nothing
  computed after it can be delivered, and the read goes on holding a reading slot until
  `readHardMs`, where the watchdog EXITS the daemon. So the first such read is bounded by
  the budget that can still be delivered, and a base that did not fit is refused at once
  thereafter -- on the same immutability `noBasis` rests on: a numbered change's view does
  not change, so a read of it that did not fit will not fit next time. Bounded to 64. -/
  noReadFit : IO.Ref (List Nat)
  /-- This generation's live file paths, for `mochi show PATH`. The loaded route has had
  this since `serveCliRead`; the footprint route is the one production runs and did not, so
  it flattened all of main per request. A generation is immutable, so an entry made from it
  stays right (`CliReadRd.replyPaths_eq`); only the generation it was made for is kept, and
  it is paths rather than the tree record -- a few hundred kilobytes, not the thing
  SPEED-tree-record-past warns against keeping resident. -/
  cliPaths : IO.Ref (Option (Nat × Option (List (Nat × List String))))
  /-- **The COMPLETE log's reply, for as long as this generation lasts.**
  `SPEED-log-json-ignores-n` gave the JSON log the limit it had been discarding, and
  `log-json/N` now reads only what it prints. The CALLER never changed: in 24 hours of
  production this daemon answered 2,897 requests for the UNLIMITED `/api/cli/log-json`
  at a median of 2,212 ms each -- 100 minutes of a daemon that was busy 335 minutes
  all day, so the one route is 30% of its entire work -- while `/api/cli/log-all/20`
  answered the same store in 14 ms. That item's last paragraph asked who was calling it;
  the answer is that the calls arrive through the tunnel, about two a minute, and they
  are not ours to change.
  A generation is an immutable published snapshot, so a reply made from one stays right,
  exactly as `cliPaths` above argues, and only the generation it was made for is kept.
  ONLY THE UNLIMITED ROUTES are kept, for two reasons: a limited one already reads just
  what it prints, and its `N` comes from the client, so keying on `N` would let a client
  grow this without bound. And ONLY THE JSON ONE: `log-all/0` is not the whole text log,
  it answers `no changes` -- `n = 0` meaning `all` was the JSON branch's own bug, the one
  `SPEED-log-json-ignores-n` fixed by giving that branch the limit, and neither route
  table has an unlimited text form to keep. -/
  cliLogJson : IO.Ref (Option (Nat × ByteArray))

/-- The same flat-cache producer and writer. Its temporary graphs live in the
existing bounded child; a failed transport takes the original producer. -/
def publishFlatIn (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (R : Mochi.Foot.Rd) :
    IO (Option Mochi.Impl.Fast.TabI) := do
  let old ← f.saved.get
  if (old.map (·.1)) == R.main.back? then return Mochi.Shell.FlatBoot.table old
  let t0 ← IO.monoMsNow
  let compute := fun (_ : Unit) => Mochi.Foot.PublicationRows.advance f.keys.get R old
  let result ← if d.child then do
      let (code,bytes) ← planChildRaw (fun _ => Mochi.Foot.PublicationRows.produce f.keys.get R old ())
        d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
      pure (if code == 0 then Mochi.Foot.FlatPacketRefs.decode old bytes else none)
    else pure none
  let next ← match result with
    | some next => pure next
    | none => pure (compute ())
  let wrote ← match next with
    | none => pure true
    | some r => Mochi.Shell.FlatBootStamp.write (Mochi.Shell.FlatBootStamp.append f.objectPrefix S.ot) S.l R r
  f.saved.set next
  logD s!"flat prefix publication: base={repr (next.map (·.1))} saved={wrote} wall_ms={(← IO.monoMsNow)-t0}"
  return Mochi.Shell.FlatBoot.table next

/-- The request transformation is the existing withFlagReads, via its new
read-side equality. It is performed on the snapshot used for planning. -/
def prepareFootReq (S : FootSnapshot) (req : ReqB) : ReqB :=
  match S.rd, req with
  | .ok D, .agent cmd inp => .agent (Mochi.Foot.withFlagReadsRd D.reads inp.meta cmd) inp
  | _, _ => req

/-- The same request transform, skipping its tree read when the named
landings have no read keys. No publication cache is forced here. -/
def prepareFootReqCompact (S : FootSnapshot) (req : ReqB) : ReqB :=
  match S.rd,req with
  | .ok D,.agent cmd inp => .agent (Mochi.Foot.PrepareResolve.command D.reads inp.meta cmd) inp
  | _,_ => req

theorem prepareFootReqCompact_eq (S : FootSnapshot) (T : SnapT)
    (h : Mochi.Remote.RdMachine.RelF2 S T) (I : InvSnap T) (req : ReqB) :
    prepareFootReqCompact S req = prepareFootReq S req := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [prepareFootReqCompact,prepareFootReq,hr]
  | ok D =>
    have hd := h.2.2.2.1
    cases hs : T.st with
    | error e => rw [hr,hs] at hd; exact hd.elim
    | ok st =>
      rw [hr,hs] at hd
      cases req with
      | other q => simp only [prepareFootReqCompact,prepareFootReq,hr]
      | agent cmd inp =>
        simp only [prepareFootReqCompact,prepareFootReq,hr,
          Mochi.Foot.PrepareResolve.command_eq (h.2.2.2.2 st hs) (I st hs) hd.reads]

#print axioms prepareFootReqCompact_eq

/-- Recover flags inside the planning caps. Ordered writers are built once
from the existing compact key metadata. A certified prefix needs only its missing
rows. The cold checker remains the fallback, and only serialized flags cross
back into the parent. ColdWriterCache.prepare_eq and RecoverRows.extend_sound
retain the existing reader and complete TabOK contract. -/
def rebuildRowsFoot (d : Daemon) (cache : Thunk Mochi.Foot.KeyCache) (S : FootSnapshot)
    (before : Option FlagsKept := none) (writer : Bool := false) :
    IO (Option FlagsKept) := do
  let .ok D := S.rd | return none
  let count := D.reads.main.size
  let compute := fun (_ : Unit) =>
    match Mochi.Foot.RecoverRows.recover cache.get D.reads
        (before.map fun k => (k.m,k.rows)) with
    | none => ByteArray.empty
    | some rows => (renderKept ⟨S.l.size,logHash S.l,count,rows⟩).toUTF8
  let raw ← if d.child then do
      -- Publication already owns the reserved writer slot. Warmup shares the read pool.
      unless writer do poolTake d
      try
        let (code,bytes) ← planChildRaw compute d.L.landMemBytes.toUInt64
          (min d.L.landHardMs 4000000000).toUInt32
        if code == 0 then pure (some bytes)
        else
          logD s!"flags table: compact recovery ended with status={code}"
          pure none
      finally unless writer do poolDrop d
    else do
      pure (some (← IO.wait (Task.spawn (prio := .dedicated) compute)))
  let some bytes := raw | return none
  let some text := String.fromUTF8? bytes | return none
  let some kept := parseKept text | return none
  unless kept.ll == S.l.size && kept.lh == logHash S.l && kept.m == count do return none
  return some kept

/-- Extend a kept one-row table directly and recover any other cache miss with
compact reads. Every successful recovery carries the existing TabOK contract. -/
def rowsFoot (d : Daemon) (S : FootSnapshot) (cache : Thunk Mochi.Foot.KeyCache := Thunk.mk fun _ => ⟨{}⟩)
    (recover : Bool := true) :
    IO (Option (List (Mochi.ChangeId × List Mochi.Flag))) :=
  d.rowsM.atomically (m := IO) (β := Option (List (ChangeId × List Flag))) do
    unless d.prov do return none
    let .ok D := S.rd | return none
    let kept ← match ← d.flags.get with
      | some k => pure (some k)
      | none => loadKept S.l
    let count := D.reads.main.size
    if let some k := kept then
      if k.m == count then
        d.flags.set (some k)
        return some k.rows
      if count == k.m + 1 then
        if let some cid := D.reads.main.back? then
          if let .ok report := Mochi.Foot.ReportFlagsThin.withIndex (Mochi.Foot.ReportRd.staleKeys cache.get) D.reads cid then
            let rows := k.rows ++ Mochi.Impl.Agent.rowOf cid report.flags
            let next : FlagsKept := ⟨S.l.size,logHash S.l,count,rows⟩
            d.flags.set (some next)
            saveKept next
            return some rows
    unless recover do return none
    let t0 ← IO.monoMsNow
    let some next ← rebuildRowsFoot d cache S kept (writer := true) | return none
    d.flags.set (some next)
    saveKept next
    logD s!"flags table: recovered {next.m} landings ({next.rows.length} flagged) from compact reads in {(← IO.monoMsNow)-t0} ms"
    return some next.rows

-- C31-R-conflicts-gen: build and keep one generation's conflicts items. Under the
-- rows mutex, so a warmup and a request that races it pay for the list once. The
-- list is forced inside the lock: a memo holding a thunk is not a memo.
open Mochi Mochi.Impl.Agent Mochi.Foot in
def warmConfItems (d : Daemon) (P : FootPublication) (keys : Mochi.Foot.KeyCache)
    (R : Mochi.Foot.Rd) (rows : List (Mochi.ChangeId × List Mochi.Flag)) :
    IO (Except String (List Item)) := do
  if let some (g,its) := ← d.confAt.get then
    if g == P.gen then return its
  d.confM.atomically (m := IO) (β := Except String (List Item)) do
    if let some (g,its) := ← d.confAt.get then
      if g == P.gen then return its
    let t0 ← IO.monoMsNow
    let its := Mochi.Foot.ConflictsDrops.itemsOf keys R rows
    let n ← match its with
      | .ok l => if l.length > 0 then pure l.length else pure 0
      | .error _ => pure 0
    -- A background build of an older generation must not replace a newer entry.
    d.confAt.modify fun cur => match cur with
      | some (g,_) => if P.gen < g then cur else some (P.gen,its)
      | none => some (P.gen,its)
    logD s!"conflicts items: built gen={P.gen} rows={rows.length} items={n} ms={(← IO.monoMsNow)-t0} rss_mb={(((← residentBytes).getD 0) / 1048576)}"
    return its

-- Build a generation's conflicts items off the request path. Called at every
-- publication: a landing moves the generation, and without this the next
-- `mochi conflicts` paid the whole rebuild (13 s on production's store) while an
-- agent waited for it. Background, so a landing's reply does not wait either.
-- Ask for this publication's head basis. Non-blocking, and deliberately only a WANT: the
-- loop that can build it starts later, and a want replaced before the loop reaches it is
-- simply dropped, because the newer head is the one a reader will ask for.
def wantStatusBasis (d : Daemon) (P : FootPublication) : IO Unit := do
  unless d.prov do return
  let .ok D := P.snapshot.rd | return
  let some n := D.reads.main.back? | return
  d.basisWant.set (some n)
  discard <| d.basisWake.send ()

def startConfItems (d : Daemon) (f : FootRuntime) (P : FootPublication) : IO Unit := do
  unless d.prov do return
  let some rows := P.rows | return
  let .ok D := P.snapshot.rd | return
  discard <| IO.asTask (prio := .dedicated) do
    try
      -- A burst of landings queues one of these per publication, each waiting on the
      -- same mutex for the one before it. Nobody will ever ask for a generation that
      -- has already been replaced, so do not spend thirteen seconds building it: check
      -- again after the wait, not only before it.
      match ← f.pub.get with
      | some Q =>
        if Q.gen == P.gen then discard <| warmConfItems d P f.keys.get D.reads rows
        else logD s!"conflicts items: gen={P.gen} superseded by gen={Q.gen} before its build; skipped"
      | none => pure ()
    catch e => logD s!"conflicts items: gen={P.gen} build failed: {e}"
    -- ONLY NOW ask for the status basis. The two warms starve each other if they run
    -- together: the basis warm's bounded child was still unfinished at 30 s beside the
    -- items build, where the same warm on a quiet daemon takes 3.6 s. Asking here, at the
    -- end of the items task, orders them for every publication without a lock.
    wantStatusBasis d P

/-- Run after readiness. The worker and warmup serialize flags-file writes;
only a matching publication generation receives the computed rows. A newer
certified prefix in the worker always wins over an older warmup result. -/
def warmRowsFoot (d : Daemon) (f : FootRuntime) : IO Unit := do
  unless d.prov do return
  let some P ← f.pub.get | return
  if let some rows := P.rows then
    -- Rows came with the publication (the kept flags table read back), so there is
    -- nothing to warm here -- but the conflicts items still cost seconds cold, and
    -- this is the one task that runs after readiness with nothing else to do.
    if let .ok D := P.snapshot.rd then
      try discard <| warmConfItems d P f.keys.get D.reads rows
      catch e => logD s!"conflicts items: warmup failed: {e}"
    wantStatusBasis d P
    return
  let before ← loadKept P.snapshot.l
  let t0 ← IO.monoMsNow
  logD s!"flags table: warming publication gen={P.gen} after ready"
  let some next ← rebuildRowsFoot d f.keys P.snapshot before | return
  let installed ← d.rowsM.atomically (m := IO) (β := Bool) do
    let installed ← f.pub.modifyGet fun current =>
      (((current.map fun Q => Q.gen == P.gen).getD false),rowsAtFoot P.gen next.rows current)
    if installed then
      let existing ← d.flags.get
      if (existing.map (fun k => decide (k.ll ≤ next.ll))).getD true then
        d.flags.set (some next)
        saveKept next
    pure installed
  logD s!"flags table: warmup gen={P.gen} installed={installed} landings={next.m} wall_ms={(← IO.monoMsNow)-t0}"
  -- C31-R-conflicts-gen: build this generation's conflicts items here rather than
  -- on the first request that asks for them. They are a function of the publication
  -- and the rows just installed, so the work is the same; doing it here is what
  -- keeps a `mochi conflicts` off the seventeen seconds the tables cost cold.
  if installed then
    if let .ok D := P.snapshot.rd then
      try discard <| warmConfItems d P f.keys.get D.reads next.rows
      catch e => logD s!"conflicts items: warmup failed: {e}"
  -- Last, so the basis warm's bounded child does not run beside the items build.
  wantStatusBasis d P


inductive FootCandidate where
  | ws (server : List Action) (bytes : ByteArray)
  | plan (req : ReqB) (p : Mochi.Remote.PlanReplyB.Packed)

/-- Wait, bounded, for the post-boot warmup to install the publication's rows.

`warmRowsFoot` fills `P.rows` after readiness; measured on a clone of production's store
with 2,110 landings it installs at 14.7 s (`flags table: warmup gen=0 installed=true
landings=2110 wall_ms=14698`), and a clone boots in 34 s. A rows-using read that arrives
inside that window has only bad options without this: falling through to the land planner
cost over 570 s in a child at 3.2 GB on the same store and never answered, which is the 503
production returns for `mochi conflicts`. Waiting is bounded so a daemon whose warmup failed
refuses promptly instead of hanging; `installed=` in the journal says which happened. -/
partial def awaitFootRows (f : FootRuntime) (deadline : Nat) : IO (Option FootPublication) := do
  let some P ← f.pub.get | return none
  if P.rows.isSome then return (some P)
  if (← IO.monoMsNow) >= deadline then return (some P)
  IO.sleep 250
  awaitFootRows f deadline

/-- The existing bounded transport, with a proved native checkout envelope. -/
def wsFootAttempt (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (job : Job) (onChildEnd : IO Unit := pure ()) :
    IO (Except String (Option (List Action × ByteArray))) := do
  let saved ← f.saved.get
  let compute := fun (_ : Unit) => match S.rd with
    | .ok D =>
      -- C31-R-wsnew-delta: a checkout that sent a manifest is answered with only
      -- the files whose text ids differ from the ones it already holds. The rows
      -- compared against must be THIS base's: `items` uses the published rows
      -- when their change is the planned one, and ids from any other change must
      -- never decide that a file is unchanged. Without a manifest, or with rows
      -- for another change, the plan is exactly the one that was there before.
      let plain := fun (_ : Unit) =>
        -- `MergedCached.ws_sound`: the same no-batch loaded plan, from per-key
        -- reads. Keep it inside this existing bounded attempt and retirement.
        match Mochi.Foot.MergedCached.ws f.keys.get job.now job.rt job.reqB.toReq D.reads with
        | some answer => some answer
        | none => Mochi.Foot.PlainCheckout.ws saved f.flat f.keys.get job.now job.rt job.reqB.toReq D.reads
      match job.clientRows, saved, job.req with
      | some mine, some (cn, rs), .agent (.wsNew name _ _) _ =>
        if some cn == D.reads.main.back? then
          Mochi.Foot.PlainCheckout.wsDelta
            (Mochi.Foot.PlainCheckout.keepHeld
              (Mochi.Foot.PlainCheckout.heldPaths (Mochi.Impl.Agent.wsDir name) mine rs))
            (Mochi.Foot.PlainCheckout.goneItems (Mochi.Impl.Agent.wsDir name) mine rs)
            saved f.flat f.keys.get job.now job.rt (Mochi.Foot.PlainCheckout.headForm
              (Mochi.Foot.readFrontier D.reads) (Mochi.Foot.readMainHas D.reads) job.reqB).toReq D.reads
        else plain ()
      | _, _, _ => plain ()
    | .error _ => none
  if d.child then
    let (code,bytes) ← planChildRaw (fun _ => Mochi.Foot.wsEncode (compute ()))
      d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
    onChildEnd
    match code with
    | 0 => match Mochi.Foot.wsDecode bytes with
      | some result => return .ok result
      -- not the cap: exited 0, bytes did not decode (`planEnded`)
      | none => return .error "plan"
    | 1 => return .error "time"
    | 3 => return .ok none
    | 5 => return .error "memory"
    -- a crash, a non-zero exit or a short write: status 2, not the cap
    | _ => return .error "plan"
  return .ok (compute ())

-- C27-R-mapped-refresh: where a mapped refresh's time goes, against the
-- planner's own reader -- the one `RefreshRetreat.plan` hands to `tryPlanTab`, with
-- the text cache, the framed snapshot reader and `refreshReadStore`'s memos on
-- it, and the daemon's published table in hand. Each term is forced inside its
-- own window (`IO.mkRef`, as footcheck's `timed` does), so the numbers are not
-- shifted by a sunk `let`. Behind `MOCHID_REFRESH_PHASES`; not on any path.
-- C31-G7-mapped-child-peak: WHICH STRUCTURES the planning child holds. Each term
-- is forced on the planner's own reader and its value dropped; what stays is what
-- the reader's memos retained, which is the child's peak. Behind
-- MOCHID_REFRESH_MEM; not on any request's path.
def memN (label : String) (f : Unit → Nat) : IO Unit := do
  let b0 := ((← residentBytes).getD 0) / 1048576
  let t0 ← IO.monoMsNow
  let r ← IO.mkRef (f ())
  let v ← r.get
  let b1 := ((← residentBytes).getD 0) / 1048576
  let pk := ((← peakBytes).getD 0) / 1048576
  logD s!"refresh mem: {label} {t0 - t0 + ((← IO.monoMsNow) - t0)} ms ({v}) rss {b0} -> {b1} MB (+{b1 - b0}) peak {pk} MB"

open Mochi Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot in
def refreshMem (keys : Mochi.Foot.KeyCache) (tab : Option Mochi.Impl.Fast.TabI)
    (rows : Option (List (Mochi.ChangeId × List Mochi.Flag))) (now : Nat)
    (S : FootSnapshot) (req : ReqB) : IO Unit := do
  let .ok D := S.rd | logD "refresh mem: the reads are an error"
  let .agent (.refresh ws j) inp := req | logD "refresh mem: not a refresh"
  let some rs := rows | logD "refresh mem: no flag rows"
  let some (.change n) := Base.parse inp.base.toList | logD "refresh mem: base is not numbered"
  let [h] := frontierRd D.reads | logD "refresh mem: main has more than one head"
  -- the same wrapper RefreshTree.plan installs, so this measures the planner's reader
  let R0 := if n == h then D.reads else
    match retreat keys D.reads n with
    | some fr => if fr.last == h then treeAdvanceRd D.reads n fr.chain h else D.reads
    | none => D.reads
  memN "WRAPPER: the base record through R0.snap n" fun _ =>
    (R0.snap n Mochi.Impl.treePath).treeOps.size
  memN "WRAPPER: the head record through R0.snap h (advanced)" fun _ =>
    (R0.snap h Mochi.Impl.treePath).treeOps.size
  memN "WRAPPER: unwrapped D.reads.snap h for contrast" fun _ =>
    (D.reads.snap h Mochi.Impl.treePath).treeOps.size
  let R := (refreshReadStore
    {D with reads := framedSnapshotReader keys (memoHeads (LandTextCache.reader tab R0))}
    inp).reads
  logD s!"refresh mem: start n={n} h={h} tab={repr (tab.map (·.c))} rss {((← residentBytes).getD 0) / 1048576} MB peak {((← peakBytes).getD 0) / 1048576} MB"
  memN "the base view's TREE record, first read" fun _ =>
    (baseGetRd R (some n) Mochi.Impl.treePath).treeOps.size
  memN "the base view's TREE record, second read (cached now)" fun _ =>
    (baseGetRd R (some n) Mochi.Impl.treePath).treeOps.size
  memN "the HEAD view's TREE record, first read" fun _ =>
    (baseGetRd R (some h) Mochi.Impl.treePath).treeOps.size
  memN "the HEAD view's TREE record, second read" fun _ =>
    (baseGetRd R (some h) Mochi.Impl.treePath).treeOps.size
  memN "R.head's TREE record (the framed reader's)" fun _ => (R.head Mochi.Impl.treePath).treeOps.size
  memN "that tree record's total tids (the quadratic part)" fun _ =>
    ((baseGetRd R (some n) Mochi.Impl.treePath).treeOps.toList.map (fun o => o.past.length)).foldl (· + ·) 0
  memN "the texts memo forced" fun _ => (LandTextCache.make tab R).get.size
  memN s!"the base table" fun _ => (RefreshRetreat.baseTabOf tab keys R n).m.size
  let tn := RefreshRetreat.baseTabOf tab keys R n
  memN "undecided from the table" fun _ => (undecidedTab (some tn) R (some n) []).length
  memN "the view's bytes FROM THE TABLE (UFlatRetry.view)" fun _ =>
    (UFlatRetry.view (some tn) R (some n)).length
  memN "the view's bytes PER FILE (viewFilesAnyB)" fun _ =>
    (RefreshRd.viewFilesAnyB R (some n)).length
  memN "the whole decoded store (readStore)" fun _ => (readStore R).length
  memN "the head view's files (Repo.files)" fun _ =>
    (Mochi.Forge.Repo.files (readSource R (readStore R))).elim 0 List.length
  memN "conflict files" fun _ => (RefreshRd.conflictFilesRead R).length
  memN "the snapshot object from the base table" fun _ =>
    (SnapshotArrays.snapshot (some tn) R {} (mkWorkspaceB inp.files) (some n) (wsId ws) "refresh" []).edits.length
  memN "the whole flat tryPlanTab" fun _ =>
    if (RefreshRetreat.tryPlanTab tab keys R rs now ws j inp).isSome then 1 else 0

-- `mochi conflicts` phase breakdown, behind `MOCHID_CONFLICTS_PHASES`. The row
-- loop is only part of the cost: every table under `ConflictsDrops.items` is
-- rebuilt per request, so this times each one on its own. Not on any path.
open Mochi Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot in
def conflictsPhases (keys : Mochi.Foot.KeyCache) (R0 : Rd)
    (rows : List (Mochi.ChangeId × List Mochi.Flag)) : IO Unit := do
  let tN : String → (Unit → Nat) → IO Unit := fun label f => do
    let t0 ← IO.monoMsNow
    let r ← IO.mkRef (f ())
    let v ← r.get
    logD s!"conflicts phase: {label} {(← IO.monoMsNow) - t0} ms ({v}) rss_mb={(((← residentBytes).getD 0) / 1048576)}"
  tN "memoRoot" fun _ => (ResolveRoots.memoRoot {} R0).main.size
  let R := ResolveRoots.memoRoot {} R0
  tN "src (ReplyRd.src R [])" fun _ => (ReplyRd.src R []).main.length
  let src := ReplyRd.src R []
  tN "Repo.files src" fun _ => (Mochi.Forge.Repo.files src).elim 0 List.length
  let fo := Mochi.Forge.Repo.files src
  tN "labelsKeys" fun _ => (ConflictsMeta.labelsKeys keys R).length
  let L := ConflictsMeta.labelsKeys keys R
  tN "conflictFiles" fun _ => (ConflictsBound.conflictFiles R).length
  tN "dropped" fun _ => (ConflictsDrops.dropped keys R).length
  tN "treeConflicts" fun _ => (treeConflicts src.tree).length
  tN "edgesKeys" fun _ => (ConflictsMeta.edgesKeys keys R).length
  let es := ConflictsMeta.edgesKeys keys R
  tN "adjOf" fun _ => (adjOf es).size
  tN "writesKeys" fun _ => (ConflictsMeta.writesKeys keys R).length
  tN "ConflictReadPaths.reads" fun _ => (ConflictReadPaths.reads R src fo).length
  tN "items (whole, with rows)" fun _ =>
    (ConflictsDrops.items keys R rows).toOption.elim 0 List.length
  tN "items (common only, rows = [])" fun _ =>
    (ConflictsDrops.items keys R []).toOption.elim 0 List.length
  logD s!"conflicts phase: labels={L.length} edges={es.length} rows={rows.length}"

def timedN (label : String) (f : Unit → Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r ← IO.mkRef (f ())
  let v ← r.get
  logD s!"refresh phase: {label} {(← IO.monoMsNow) - t0} ms ({v}) rss_mb={(((← residentBytes).getD 0) / 1048576)}"

open Mochi Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot in
def refreshPhases (keys : Mochi.Foot.KeyCache) (tab : Option Mochi.Impl.Fast.TabI)
    (rows : Option (List (Mochi.ChangeId × List Mochi.Flag))) (now : Nat)
    (S : FootSnapshot) (req : ReqB) : IO Unit := do
  let .ok D := S.rd | logD "refresh phase: the reads are an error"
  let .agent (.refresh ws j) inp := req | logD "refresh phase: not a refresh"
  let some rs := rows | logD "refresh phase: no flag rows, the request reloads the store"
  -- exactly the reader the planner plans on
  let R := (refreshReadStore
    {D with reads := framedSnapshotReader keys (memoHeads (LandTextCache.reader tab D.reads))}
    inp).reads
  let some (.change n) := Base.parse inp.base.toList
    | logD "refresh phase: the base is not a numbered change"
  let [h] := frontierRd R | logD "refresh phase: main has more than one head"
  logD s!"refresh phase: base n={n} head h={h} published tab={repr (tab.map (·.c))}"
  timedN s!"base table for {n}" fun _ => (RefreshRetreat.baseTabOf tab keys R n).m.size
  let tn := RefreshRetreat.baseTabOf tab keys R n
  let th := RefreshRetreat.baseTabOf tab keys R h
  timedN s!"head table for {h}" fun _ => th.m.size
  timedN "base undecided from the table" fun _ => (undecidedTab (some tn) R (some n) []).length
  timedN "head undecided from the table" fun _ => (undecidedTab (some th) R (some h) []).length
  let W := mkWorkspaceB inp.files
  let o := SnapshotArrays.snapshot (some tn) R {} W (some n) (wsId ws) "refresh" []
  timedN "snapshot object from the base table" fun _ => o.edits.length
  timedN "encode and hash that object" fun _ => (cobjC.enc o).length
  let A := PreviewRd.result R o
  timedN "the thin report" fun _ => (ReportFlagsThin.report A o.id).toOption.elim 0 (fun r => r.conflicts.length + 1)
  timedN "the new view's bytes (viewFilesAnyB A none)" fun _ => (RefreshRd.viewFilesAnyB A none).length
  timedN "the same bytes from the head table" fun _ => (UFlatRetry.view (some th) A (some h)).length
  let nc := RefreshByteViews.cache (Thunk.mk fun _ => LocalRefreshViews.view tn R n)
  let hc := RefreshByteViews.cache (Thunk.mk fun _ => LocalRefreshViews.view th R h)
  timedN "the base cache over every workspace path" fun _ =>
    (inp.files.filterMap fun x => RefreshByteViews.lookupList nc x.1).length
  timedN "the head cache over every workspace path" fun _ =>
    (inp.files.filterMap fun x => RefreshByteViews.lookupList hc x.1).length
  timedN "conflict files" fun _ => (RefreshRd.conflictFilesRead A).length
  timedN "lenient conflict files" fun _ => (RefreshRd.conflictFilesLenientRead A).length
  timedN "tree conflicts" fun _ => (treeConflicts (ReplyRd.src A []).tree).length
  let lost := recreated (baseGetRd R (some n) Mochi.Impl.treePath).treeOps.toList
    (baseGetRd A none Mochi.Impl.treePath).treeOps.toList
  let W1 := RefreshRd.dropViewB (RefreshRd.viewFilesAnyB A none) W
    (fun q => (RefreshByteViews.lookupList nc q).map joinLines) lost
  timedN "drop through the base cache" fun _ => W1.length
  let kept := RefreshRd.keptEditsB W (fun q => (RefreshByteViews.lookupList nc q).map joinLines) W1
  timedN "kept edits" fun _ => kept.length
  timedN "sync actions" fun _ => (RefreshRd.syncActsB (wsDir ws) W (W1 ++ kept)).length
  timedN "refresh mark" fun _ =>
    (refreshMark (wsDir ws) (baseGetRd R (some h) Mochi.Impl.treePath).treeOps.toList (Base.change h)).length
  timedN "based" fun _ => (RefreshRd.based R n ws).length
  timedN "open hints (openItems, through readItems)" fun _ => (RefreshRd.openItems R rs ws).length
  timedN "the whole store read (readStore)" fun _ => (readStore R).length
  let St := readStore R
  let src := readSource R St
  timedN "the head view's files (Repo.files src)" fun _ =>
    (Mochi.Forge.Repo.files src).elim 0 List.length
  -- the same files from the published table, for contrast: `Repo.files` is not
  -- where `readItems` spends, so serving the head doc from the table buys nothing
  timedN "the head view's files from the published table" fun _ =>
    (Mochi.Forge.Repo.files {src with doc := HeadDocs.doc tab R}).elim 0 List.length
  timedN "readDropped" fun _ => (readDropped src).length
  timedN "conflictFilesFast" fun _ => (RefreshRd.conflictFilesFast src).length
  timedN "conflictFilesLenientFast" fun _ => (RefreshRd.conflictFilesLenientFast src).length
  timedN "readItems" fun _ => (readItems R rs).toOption.elim 0 List.length
  timedN "the whole result (report and readResult)" fun _ =>
    (LocalRefreshViews.resultWith tn th rs {PreviewRd.replyInput inp with now} inp.files j ws R A n h o.id o (keys.add o)).length
  timedN "the whole singleClean" fun _ =>
    ((LocalRefreshViews.singleCleanWith tn th R rs {PreviewRd.replyInput inp with now}
      inp.files j ws n h keys).map List.length).getD 0
  timedN "the whole flat tryPlanTab" fun _ =>
    if (RefreshRetreat.tryPlanTab tab keys R rs now ws j inp).isSome then 1 else 0

/-- A single bounded attempt, using the existing child process transport.
No request is committed here. -/
def planFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (rows : Option (List (Mochi.ChangeId × List Mochi.Flag)))
    (job : Job) : IO (Except String FootCandidate) := do
  let aid ← d.nextAttempt.modifyGet fun n => (n,n+1)
  let t0 ← IO.monoMsNow
  let d := if MappedWriter.offLane job.reqB then
      {d with L := {d.L with landHardMs := HotRefresh.remaining d.L.landHardMs job.adm t0}}
    else d
  if d.L.landHardMs == 0 then return .error "time"
  d.attempts.modify (·.insert aid (t0, ← residentBytes, job, false, t0 + d.L.landHardMs, none))
  try
    let compactHead (i : Nat) : Bool := job.clientRows.isSome &&
      (match S.rd with | .ok D => D.reads.main.back? == some i | .error _ => false)
    if (match job.reqB with
        | .agent (.wsNew _ none _) _ | .agent (.wsView ..) _ => true
        | .agent (.wsNew _ (some i) _) _ => compactHead i
        | _ => false) then
      let left := Mochi.Remote.ReplanDeadline.remaining t0 d.L.landHardMs (← IO.monoMsNow)
      if left == 0 then return .error "time"
      let short := { d with L := { d.L with landHardMs := left } }
      let checkout ← if d.child then inPlanningChild d aid (wsFootAttempt short f S job (planningParent d aid))
        else wsFootAttempt short f S job
      match checkout with
      | .error e => return .error e
      | .ok (some (server,bytes)) =>
        job.planMs.set ((← IO.monoMsNow)-t0)
        -- C27-S4-P0-reads: the mapped request line carries no phases, so a slow read
        -- cannot be attributed from the journal. Say which path answered and how long.
        logD s!"foot: {reqKind job.req} answered by wsFootAttempt in {(← IO.monoMsNow)-t0} ms"
        if (← IO.monoMsNow)-t0 >= d.L.landHardMs then return .error "time"
        return .ok (.ws server bytes)
      | .ok none => pure ()
    let req := prepareFootReqCompact S job.reqB
    -- C31-G7: which inputs the read planner has. Without the flags rows the
    -- refresh and resolve planners decline (`rrPlan`, `rrActions` both match
    -- `some rs`) and the request falls back to `reloadPlan`, which loads the
    -- whole store inside the request; that is worth one line in the journal.
    logD s!"foot: plan inputs kind={reqKind job.req} rows={rows.isSome} prov={d.prov}"
    -- C31-G7-mapped-child-peak: did the tree advance apply, and if not, why?
    match S.rd, job.reqB with
    | .ok D, .agent (.refresh _ _) inp =>
      let R := D.reads
      match Mochi.Impl.Agent.Base.parse inp.base.toList with
      | some (Mochi.Impl.Agent.Base.change n) =>
        match Mochi.Foot.frontierRd R with
        | [h] =>
          if n == h then logD s!"foot: tree advance: base is the head ({n}), one record"
          else
            match Mochi.Foot.retreat f.keys.get R n with
            | some fr =>
              logD s!"foot: tree advance: n={n} h={h} chain={fr.chain.length} last={fr.last} headIs={repr R.headIs} applies={fr.last == h}"
            | none => logD s!"foot: tree advance: no chain from {n} to {h} (a merge or an out-of-order landing in the window)"
        | fs => logD s!"foot: tree advance: frontier has {fs.length} heads"
      | _ => logD "foot: tree advance: base is not a numbered change"
    | _, _ => pure ()
    -- The publication's valid flat prefix serves land's line reads. Other
    -- commands keep the framed planner. Resolve shares the compact historical
    -- key reader through tree admission; planResolveSharedAdmission_sound identifies the result
    -- with the same guarded machine under the existing cache invariants.
    -- C27-R-mapped-refresh: `RefreshRetreat.plan_eq` proves the two planners equal for
    -- every argument, so this switch cannot change an answer; it is how the two are
    -- measured against each other on one box and one store.
    -- C31-R-one-serve: the refresh planner is the queries one, full stop. These were two
    -- environment OFF-switches: unset they both read true and chose "queries", so the only
    -- thing they could do was select "tree" or "indexed" instead -- a slower planner, on a
    -- production daemon, by an environment variable. `RefreshRetreat.plan_eq` proves the
    -- planners equal for every argument, so nothing is lost by fixing the choice.
    let flatRefresh := true
    let compactRefresh := true
    match req with
    | .agent (.refresh ..) _ => logD s!"foot: refresh planner=queries flat={repr (f.flat.map (·.c))}"
    | _ => pure ()
    -- Complete compact metadata only for land attempts. For merge
    -- checkout the bounded child encodes packed file payloads directly.
    let plan := fun (_ : Unit) => Mochi.Foot.CheckoutMergePacked.current
      flatRefresh compactRefresh f.flat f.keys.get d.prov rows job.now req S
    -- C31-R-child-phases: the plan runs in a FORKED CHILD whose closure is pure
    -- (`planChildRaw` takes `Unit -> ByteArray`), so it cannot call `logD`, cannot
    -- read `/proc`, and -- when the cap kills it -- returns no bytes and no
    -- measurement at all: `mochid_fork.c` takes the child's own `used` figure only
    -- AFTER the closure returns, which a killed child never does. So a resolve
    -- refused at 14,000 MB reported which request died and nothing about where.
    -- `dbg_trace` is legal in pure code and writes to the stderr the child inherits,
    -- which is the daemon's journal, and journald timestamps every line. That is the
    -- one instrument this closure can carry, and it is enough: THE LAST MARKER
    -- BEFORE THE KILL NAMES THE PHASE THAT REACHED THE CAP.
    --
    -- Each marker forces the phase before it through its own interpolation
    -- (`ok=`, `acts=`, `bytes=`), so the order is fixed by data dependency rather
    -- than by `let` being strict -- the mistake that made an earlier split of this
    -- same function report a phase cost that was really the next phase's.
    --
    -- Only the non-wsNew shapes are decomposed. By `CheckoutMergePacked.packet`'s
    -- own definition every other request already evaluates to its `fallback`,
    -- `planEnc (current ...)`, so splitting it here changes nothing -- and wsNew
    -- keeps the `multi` branch it exists for, which `packet_eq` proves equal but
    -- which is there to be cheaper, not to be equal.
    let kind := reqKind job.req
    let packet := fun (_ : Unit) =>
      match req with
      | .agent (.wsNew ..) _ =>
        Mochi.Foot.CheckoutMergePacked.packet
          flatRefresh compactRefresh f.flat f.keys.get d.prov rows job.now req S
      | _ =>
        dbg_trace s!"mochid: child phase: begin kind={kind}"
        -- The store read itself. `S.rd` is the whole store as the child sees it;
        -- forcing the `Except` forces the read that produces it.
        let okRd := match S.rd with | .ok _ => true | .error _ => false
        dbg_trace s!"mochid: child phase: store read ok={okRd} kind={kind}"
        let p := Mochi.Foot.CheckoutMergePacked.current
          flatRefresh compactRefresh f.flat f.keys.get d.prov rows job.now req S
        -- Forces the action list's spine, which is the plan proper: for a resolve
        -- this is where the conflict sides are materialised.
        dbg_trace s!"mochid: child phase: planned acts={p.server.length} kind={kind}"
        let b := Mochi.Remote.ReplanPacketB.planEnc p ByteArray.empty
        dbg_trace s!"mochid: child phase: encoded bytes={b.size} kind={kind}"
        b
    if (← IO.getEnv "MOCHID_REFRESH_PHASES").isSome then
      refreshPhases f.keys.get f.flat rows job.now (Mochi.Foot.AttemptMemo.snapshot S) req
    if (← IO.getEnv "MOCHID_REFRESH_MEM").isSome then
      refreshMem f.keys.get f.flat rows job.now (Mochi.Foot.AttemptMemo.snapshot S) req
    -- C31-G7: a mapped request's planning is one number in the journal, so a slow
    -- one cannot be attributed. With MOCHID_PLAN_PHASES set, walk the same request
    -- through the read planner's gates against the same request-local reader and
    -- say which one answers, and what the two halves of a refresh's workspace
    -- snapshot cost: `planRRF` tries `early`, then `rrPlan`, then `rrActions`, and
    -- falls back to `reloadPlan`, which loads the whole store inside the request.
    if (← IO.getEnv "MOCHID_PLAN_PHASES").isSome then
      let U := Mochi.Foot.AttemptMemo.snapshot S
      match U.rd with
      | .error e => logD s!"foot plan phase: the reads are an error: {e}"
      | .ok D =>
        let R := D.reads
        -- SPEED-land-uploads-everything: a `let x := e` whose value is first used
        -- in the logD AFTER the second clock read is sunk to that use by the
        -- compiler, so the pair of clock reads around it timed the phase BEFORE
        -- it. Every number this instrument printed was attributed one phase late.
        -- `phase` closes that: the value is consumed by an IO action inside the
        -- interval, so the clock reads bracket the work that produced it.
        let phase := fun (label : String) (f : Unit → String) => do
          let a ← IO.monoMsNow
          logD s!"foot plan phase: {label} = {f ()}"
          logD s!"foot plan phase: {label} {(← IO.monoMsNow)-a} ms rss_mb={mb ((← residentBytes).getD 0)}"
        phase "readGate" fun _ => s!"{Mochi.Foot.readGate R}"
        phase "early" fun _ => match req with
          | .agent cmd inp => s!"{(Mochi.Foot.RefreshRd.early R cmd inp.base.toList).isSome}"
          | _ => "false"
        -- the two halves of the workspace snapshot a refresh builds: the base
        -- view's tree (one key, every landing writes it) and its live files
        let Rp := Mochi.Foot.LandTextCache.reader f.flat R
        let n := Rp.main.back!
        phase "base tree" fun _ =>
          s!"{(Mochi.Foot.landSnapRd Rp n Mochi.Impl.treePath).treeOps.size} tree ops"
        -- Everything from here reads the whole live view, or every live file's
        -- line ids, through a COLD request-local footprint reader, and once each
        -- interval brackets its own work the price is visible: `base view`
        -- 504,573 ms and `base flat tab` 496,887 ms on a 4,498-file store, where
        -- the daemon's own boot builds the same flat prefix in 20,580 ms ("boot
        -- cache flat prefix: ... files=4498 wall_ms=20580"). So these probes
        -- measure the probe's reader rather than any phase of a plan, and they
        -- belong beside `rrPlan`/`rrActions` behind the DEEP flag -- an
        -- instrument that costs seventeen minutes a request is one nobody runs.
        -- They only ever printed in seconds because each interval timed the phase
        -- before it.
        if (← IO.getEnv "MOCHID_PLAN_PHASES_DEEP").isSome then
          phase "base view" fun _ =>
            s!"{(Mochi.Foot.RefreshRd.viewFilesAnyB Rp (some n)).length} files"
          -- one pass over the base view's line ids: the index a refresh would
          -- build once, against the per-file graph reads its snapshot does now
          phase "base flat tab" fun _ => s!"{(Mochi.Foot.buildFlatTab Rp n).m.size} files"
          phase "snapshot object" fun _ =>
            s!"{(Mochi.Foot.snapshotObjRd Rp [] (some n) "phase" "probe" []).edits.length} edits"
          phase "snapshot object from a base tab" fun _ =>
            s!"{(Mochi.Foot.snapshotTab (some (Mochi.Foot.buildFlatTab Rp n)) Rp [] (some n) "phase" "probe" []).edits.length} edits"
          -- SPEED-land-uploads-everything: the probes above snapshot an EMPTY
          -- workspace, so they never said what a LANDING's own phases cost. These
          -- run the land's phases on the request's own files, one at a time, with
          -- the published tab the planner itself uses.
          match req with
          | .agent (.land ..) inp =>
            let W := inp.files
            phase "land: supplied workspace" fun _ =>
              s!"{W.length} files {W.foldl (fun a f => a+f.2.size) 0} bytes"
            let a4 ← IO.monoMsNow
            let pr := Mochi.Foot.p4OnRd Rp W (some n)
            logD s!"foot plan phase: land: p4OnRd = out={pr.1.length} dropped={pr.2.length}"
            logD s!"foot plan phase: land: p4OnRd {(← IO.monoMsNow)-a4} ms rss_mb={mb ((← residentBytes).getD 0)}"
            phase "land: snapshot of the SUPPLIED workspace" fun _ =>
              s!"{(Mochi.Foot.snapshotTab f.flat Rp pr.1 (some n) "phase" "probe" []).edits.length} edits"
            phase "land: buildReadsRd" fun _ =>
              s!"{(Mochi.Foot.buildReadsRd Rp inp.meta pr.1 (some n) []).length} graph reads"
            phase "land: fieldStatusRd" fun _ =>
              let fs := Mochi.Foot.fieldStatusRd Rp (some n) pr.1
              s!"{fs.1.length}/{fs.2.1.length}/{fs.2.2.length}"
            phase "land: priorLandingRd" fun _ =>
              s!"{(Mochi.Foot.priorLandingRd Rp (fun _ => none) "phase" "probe" (Mochi.Impl.Agent.Base.change n) pr.1).isSome}"
          | _ => pure ()
          phase "rrPlan" fun _ => s!"{(Mochi.Foot.rrPlan d.prov rows job.now R req).isSome}"
          phase "rrActions" fun _ => s!"{(Mochi.Foot.rrActions d.prov rows job.now R req).isSome}"
    let left := Mochi.Remote.ReplanDeadline.remaining t0 d.L.landHardMs (← IO.monoMsNow)
    if left == 0 then return .error "time"
    let short := { d with L := { d.L with landHardMs := left } }
    -- C31-R-plan-phases: `plan_ms` was one opaque total spanning parent-side
    -- preparation, the fork, and the child's whole plan, so a 153-157 s cold plan
    -- or a 288-312 s resolve refusal named no phase. Split it at the fork, which
    -- costs nothing: everything before it is the parent's, everything after is the
    -- child's. Measured on a clone the moment this went in: parent prep 11 ms,
    -- fork+child 22,760 ms -- so there is nothing to win in parent preparation.
    -- `rrPlan`/`rrActions` are deliberately NOT probed here. They sit behind
    -- MOCHID_PLAN_PHASES_DEEP because evaluating them in the PARENT would grow the
    -- long-lived process that `poolFor` subtracts, and a resolve that needs over
    -- 14 GB inside a capped child must never be run in the uncapped parent.
    let tFork ← IO.monoMsNow
    logD s!"foot plan phase: parent prep {tFork-t0} ms kind={reqKind job.req} ws={reqWs job.req} rows={rows.isSome} prov={d.prov} child={d.child} rss_mb={mb ((← residentBytes).getD 0)}"
    let found ← if d.child then
        inPlanningChild d aid (planPacketInWith short packet (planningParent d aid))
      else pure none
    logD s!"foot plan phase: fork+child {(← IO.monoMsNow)-tFork} ms kind={reqKind job.req} answered={found.isSome} rss_mb={mb ((← residentBytes).getD 0)}"
    let result ← match found with
      | some r => pure r
      | none => do
        if d.child then return .error "worker unavailable"
        planningParent d aid
        pure (.ok (Mochi.Remote.PlanReplyB.ofPlan (← IO.wait (Task.spawn (prio := .dedicated) plan))))
    job.planMs.set ((← IO.monoMsNow)-t0)
    -- C27-S4-P0-reads: as above. `planSharedLand` is the land-shaped planner that a
    -- read goes through too, so this says what a status actually spends.
    logD s!"foot: {reqKind job.req} planned by planSharedLand in {(← IO.monoMsNow)-t0} ms (child={d.child})"
    if (← IO.monoMsNow)-t0 >= d.L.landHardMs then return .error "time"
    return result.map (FootCandidate.plan req ·)
  finally
    let elapsed := (← IO.monoMsNow) - t0
    job.phase.modify fun s => s ++ s!" plan_work_ms={elapsed}"
    finishAttempt d aid job

/-- The channel wakes the sole consumer. Only the queue's proved head
transition selects a job. Neither planning nor socket work holds the mutex. -/
def enqueueFoot (d : Daemon) (job : Job) (start : Option Nat) : IO Bool :=
  d.mappedQ.atomically (m := IO) (β := Bool) do
    let q ← get
    let ticket := (← IO.monoMsNow,job.journalTicket.2)
    let some r := MappedWriter.join d.L.lands (start.getD q.issued) q
        { job with journalTicket := ticket } | return false
    set r
    d.writerWatch.modify (·.enqueue ticket (reqKind job.req))
    discard <| d.mappedWake.send ()
    return true

def receiveFoot (d : Daemon) : IO (Option Job) := do
  d.mappedQ.atomically (m := IO) (β := Unit) (modify MappedWriter.finish)
  let some _ ← IO.wait (← d.mappedWake.recv) | return none
  d.mappedQ.atomically (m := IO) (β := Option Job) do
    let some (job,q) := MappedWriter.take (← get) |
      throw (IO.userError "mapped wake without a pending ticket")
    set q
    return some job

def stopFootJob (job : Job) (why msg : String) : IO Unit := do
  job.noteRefusal why
  job.answer.resolve (renderB job.rt (.fail msg))

/-- A landing plans for minutes and commits in milliseconds, so it plans before it joins the
writer's queue: planned by the writer it held every other write for as long (2229: 392 s and
506 s, with removals and checkouts behind it). -/
def planAhead (d : Daemon) (reqB : ReqB) : Bool :=
  if d.policy.checked then
    match writer reqB with
    | .unknown => false
    | _ => !MappedWriter.offLane reqB
  else d.child && match reqB with
    | .agent (.land ..) _ | .agent (.resolve ..) _ => true
    | _ => false

/-- One landing at a time, in arrival order, from its plan to its answer. So a landing is
never planned on a main that the landing before it is about to move, and there is one such
planning child, as there was when the writer planned. -/
def withPlanTurn (d : Daemon) (act : IO Unit) : IO Unit := do
  let mine ← d.planTurn.atomically (m := IO) (β := Nat) do
    let (issued, served) ← get
    set (issued + 1, served)
    return issued
  try
    while (← d.planTurn.atomically (m := IO) (β := Nat) do return (← get).2) != mine do IO.sleep 5
    act
  finally d.planTurn.atomically (m := IO) (β := Unit) (modify fun (i, n) => (i, n + 1))

private def finishPacked (policy : Admission) (S : FootSnapshot) (f : FootRuntime)
    (job : Job) (req : ReqB) (p : Mochi.Remote.PlanReplyB.Packed) :=
  let p := Mochi.Remote.ResolveRefusalGuard.packedB req p
  let p := policy.packed (writer job.reqB) S.rd p {cells := f.packed}
  let p := Mochi.Remote.ResolveReplyEffect.packedB req p
  Mochi.Remote.LandBase.packedB req p

/-- One pool reservation per preparation. Expiry and lack of capacity
are terminal. A moved generation is handled at writer dispatch. -/
def submitFoot (d : Daemon) (f : FootRuntime) (P : FootPublication) (job : Job) : IO Unit := do
  -- C31-R-cheap-lane-journal: record the pool ceiling on THIS path too. `attemptOn` logs
  -- `attempt kind=... pool=...` for the loaded path, and that line is the only place the
  -- daemon ever states which ceiling a request was given -- `cheap_lane.sh` reads it rather
  -- than timing anything, because nothing on a test store is expensive enough for a timing
  -- differential to show. Since a plain `mochid serve` stopped taking the loaded reader the
  -- line disappeared for every request, so the gate saw `pool=''` and no `attempt kind=`
  -- lines at all. Reserved requests make it worse: `attemptOn` logs before deciding, but on
  -- this path a reserved one skips `poolTake` entirely (`usePool && !reserved`), so the
  -- cheap requests the lane exists for were exactly the ones recording nothing. Logged here,
  -- at the one reservation per preparation, so it covers both branches below.
  logD s!"attempt kind={reqKind job.req} ws={reqWs job.req} pool={(poolUseOf job).name} gen={P.gen} where=foot"
  -- The mapped path, which is what production runs. Same rule as the loaded one: an
  -- agent's read-only command, or one of our own automation checkouts whose only server
  -- action is the audit event (board SPEED).
  let mut ready := job
  if readOnlyCmd job.req || (job.auto && autoCheckout job.req) then
    let start ← IO.monoMsNow
    poolTake d (poolUseOf job)
    let waited := (← IO.monoMsNow) - start
    job.phase.modify fun s => s ++ s!" pool_wait_ms={waited}"
    let attempt ← try
        planFoot d {f with flat := P.flat} P.snapshot P.rows job
      finally poolDrop d (poolUseOf job)
    let result := match ← job.refused.get with
      | some why => Except.error why
      | none => attempt
    match result with
    | .ok (.ws server bytes) =>
      ready := {job with checkout := some (P.gen,server,bytes)}
    | .ok (.plan _ plan) =>
      let onlyAudit := job.auto && autoCheckout job.req && plan.server.all isAuditEvent
      if plan.batch.isNone && (plan.server.isEmpty || onlyAudit) then
        -- the same phase the loaded path writes, so one journal line says what happened
        -- on either path and a gate can check it
        job.phase.modify fun s => s ++ s!" lane=read{if onlyAudit && !plan.server.isEmpty then " auto=1 event=dropped" else ""}"
        return ← job.answer.resolve (Mochi.Remote.PlanReplyB.render job.rt plan.reply)
    | .error what =>
      return ← stopFootJob job what (capRefusal job.req what ++ "(the server kept running)\n")
  let mut ticket := none
  if MappedWriter.offLane job.reqB then
    let start ← d.mappedQ.atomically (m := IO) (β := Nat) do return (← get).issued
    let reserve ← IO.monoMsNow
    unless ← reservePlanner d do
      return ← stopFootJob job "pool-full" "refresh planning pool busy. Nothing written. Retry later.\n"
    let t ← IO.monoMsNow
    job.phase.modify fun s => s ++ s!" pool_wait_ms={t-reserve}"
    let attempt ← try
        logD s!"mapped-refresh attempt={if job.hotPrior.isSome then 2 else 1} gen={P.gen} budget_ms={HotRefresh.remaining d.L.landHardMs job.adm t} request_id={job.journalTicket.2} pool_wait_ms={t-reserve}"
        planFoot d {f with flat := P.flat} P.snapshot P.rows job
      finally poolDrop d
    let elapsed := (← IO.monoMsNow) - t
    job.planMs.set elapsed
    let first := (job.hotPrior.map Prod.fst).getD elapsed
    job.phase.modify fun s => s ++ s!" plan_ms={first} replan_ms={if job.hotPrior.isSome then elapsed else 0} off_lane=true"
    let result := match ← job.refused.get with
      | some why => Except.error why
      | none => attempt
    match result with
    | .error what =>
      logD (plannedEndLine (reqKind job.req) what)
      return ← stopFootJob job what (capRefusal job.req what ++ "(the server kept running)\n")
    | .ok (.ws ..) => return ← stopFootJob job "invalid-plan" "Unexpected refresh plan. Nothing written.\n"
    | .ok (.plan req p) =>
      ticket := some start
      ready := {job with mappedPlan := some (P.gen,req,p)}
  if planAhead d job.reqB && ready.checkout.isNone then
    let rows := if usesRows job.req then P.rows else none
    let attempt ← planFoot d {f with flat := P.flat} P.snapshot rows job
    let result := match ← job.refused.get with
      | some why => Except.error why
      | none => attempt
    match result with
    | .error what =>
      logD (plannedEndLine (reqKind job.req) what)
      return ← stopFootJob job what (capRefusal job.req what ++ "(the server kept running)\n")
    | .ok (.ws server bytes) => ready := {job with checkout := some (P.gen,server,bytes)}
    | .ok (.plan req p) =>
      let ms ← job.planMs.get
      job.phase.modify fun s => s ++ s!" plan_ms={(job.hotPrior.map Prod.fst).getD ms} replan_ms={if job.hotPrior.isSome then ms else 0} off_lane=true"
      ready := {job with mappedPlan := some (P.gen,req,p)}
  -- Pin planning, the external check and every recovery cut to the same
  -- immutable generation. A replacement preparation starts with no permit.
  if d.policy.checked then
    if let some (gen,req,raw) := ready.mappedPlan then
      let p := finishPacked d.policy P.snapshot f job req raw
      ready := {ready with mappedPlan := some (gen,req,p)}
      if let some b := p.batch then
        let key := (job.journalTicket.2,P.gen)
        let ix : Mochi.Remote.Publication.Index := ⟨P.flat,f.packed,P.rendered⟩
        let w := writer job.reqB
        let state := P.snapshot.rd.map fun D =>
          {D with reads := Admission.rootReader f.keys.get D.reads}
        let start ← IO.monoMsNow
        let receipt ← preflight key w state ix
        let audit ← IO.monoMsNow
        logD s!"publication id={key.1} preflight_ms={audit-start}"
        job.phase.modify fun s => s ++ s!" check_ms={audit-start}"
        let verdict := d.policy.prepare w (Thunk.mk fun _ => state) b key receipt ix
        -- Branch before reading the clock. A pure let can be delayed until
        -- its first use, charging the audit to neither measured phase.
        match verdict with
        | .error why =>
          job.noteRefusal "publication"
          return ← job.answer.resolve (renderB job.rt why)
        | .ok permit =>
          let elapsed := (← IO.monoMsNow) - audit
          job.phase.modify fun s => s ++ s!" audit_ms={elapsed}"
          ready := {ready with permit := some permit}
  unless ← enqueueFoot d ready ticket do
    stopFootJob job "queue-full" "Writer busy or preparation overtaken. Nothing written. Retry later.\n"

/-- The handler retains admission until this task retires, even when the
watchdog replies first. The first preparation has returned and released
its slot before the replacement begins. Reuse the original request only. -/
def prepareFoot (d : Daemon) (f : FootRuntime) (P : FootPublication) (job : Job) : IO Unit := do
  let twice (P : FootPublication) : IO Unit := do
    let wake ← IO.Promise.new
    submitFoot d f P {job with mappedRetry := some wake}
    let some queue ← IO.waitAny [wake.result?, job.answer.result?.map (fun _ => none) (sync := true)]
      | return
    let some latest ← f.pub.get
      | return ← stopFootJob job "unavailable" s!"No snapshot for {reqKind job.req}. Nothing written. Retry later.\n"
    submitFoot d f latest {job with hotPrior := some (← job.planMs.get, queue)}
  if MappedWriter.offLane job.reqB then twice P
  else if planAhead d job.reqB then
    let start ← IO.monoMsNow
    withPlanTurn d do
      let waited := (← IO.monoMsNow) - start
      job.phase.modify fun s => s ++ s!" turn_wait_ms={waited}"
      twice ((← f.pub.get).getD P)
      discard <| IO.wait job.answer.result?
  else submitFoot d f P job

/-- The new snapshot machine uses exactly the old WAL calls and durability
boundaries. A child plan enters via the proved constant-planner step. -/
partial def workerFoot (d : Daemon) (f : FootRuntime) (F : FootOps)
    (s : FootState) (cur : Option Job) (walMs : Nat := 0) (commitFrom : Nat := 0) : IO Unit := do
  match Mochi.Remote.DaemonReplyB.next F (fun n r S => Mochi.Remote.LandBase.packedB r (Mochi.Remote.ResolveReplyEffect.packedB r (Mochi.Remote.ResolveRefusalGuard.packedB r (Mochi.Remote.PlanReplyB.ofPlan (F.plan n r S))))) s with
  | .call x k =>
    let start ← IO.monoMsNow
    let ret ← sys x
    let elapsed := (← IO.monoMsNow) - start
    workerFoot d f F (k ret) cur (walMs + elapsed) commitFrom
  | .emit _ k => workerFoot d f F k cur walMs commitFrom
  | .recv b k =>
    let (.wal ctl (some S) _ _) := s | throw (IO.userError "missing commit snapshot")
    let some job := cur | throw (IO.userError "missing commit request")
    let some pub ← f.pub.get | throw (IO.userError "missing writer publication")
    let admit ← IO.monoMsNow
    d.policy.resume b (job.journalTicket.2,pub.gen) job.permit
      (fun r => do
        job.noteRefusal "publication"
        job.answer.resolve (renderB job.rt r)
        workerFoot d f F (.wal ctl (some S) none false) none)
      (fun _ => do
        let elapsed := (← IO.monoMsNow) - admit
        job.phase.modify fun s => s ++ s!" admission_ms={elapsed}"
        workerFoot d f F k cur walMs commitFrom)
  | .wait _ =>
    let planHere current S rows (job : Job) (turn start : Nat) : IO (Except String FootCandidate) := do
      journalStage d "plan"
      let r ← planFoot d current S rows job
      let stop ← IO.monoMsNow
      job.phase.modify fun s => s ++ s!" dispatch_ms={start - turn} plan_ms={stop - start}"
      pure r
    finishTurn d
    let some job ← receiveFoot d | return
    let turn ← IO.monoMsNow
    journalTurn d job turn
    let queue := turn - job.journalTicket.1 + (job.hotPrior.map Prod.snd).getD 0
    job.phase.modify fun s => s ++ s!" writer_wait_ms={turn - job.journalTicket.1}"
    -- C31-R-join-gates: same ordering as `worker` -- the merge refusal first, so a
    -- resolve that would publish an unchecked merge is told that, rather than being
    -- answered by the coordination verdict.
    if let .agent cmd inp := job.reqB then
      if Mochi.Foot.RequiredMerge.mayPublish cmd then
        if let some S := Mochi.Remote.DaemonReplyB.planSnap s then
          if let .ok D := S.rd then
            -- admission_eq with f.keys_eq keeps the expanded keys out of the
            -- parent on numbered lands and single-head publishing requests.
            if let some r := Mochi.Foot.LandAdmission.admission f.packed f.keys D.reads cmd
                inp.base.toList inp.wsFacts then
              job.noteRefusal "admission"
              job.answer.resolve (renderB job.rt r)
              return ← workerFoot d f F s none
    if let .agent (.resolve ..) _ := job.reqB then
      let tCoord ← IO.monoMsNow
      let rows := (← f.pub.get).bind (·.rows)
      -- C31-R-dispatch-phases: THIS GATE RUNS FOR RESOLVE ALONE, which is the first
      -- thing to suspect in a `dispatch_ms` of 158,151 ms for a resolve against
      -- almost none for a land on the same store (box, 2095). Two costs sit in it,
      -- both in the PARENT, which is why the parent's peak stays under 1 GB while
      -- the request takes twelve minutes: it forces `f.keys.get`, which the
      -- admission gate above is written specifically to keep out of the parent, and
      -- with no certified rows it falls back to `ConflictsCold.cold` over the whole
      -- reads -- the same cold conflicts scan that cost 119-123 s on a 1,933-change
      -- clone. `rows=` says which of the two ran, so one journal line decides it.
      logD s!"foot dispatch phase: resolve coordination entry rows={rows.isSome} ws={reqWs job.req} prov={d.prov} rss_mb={mb ((← residentBytes).getD 0)}"
      if ← coordinationCheck d job (fun q intent inp state now events => Id.run do
          let some S := Mochi.Remote.DaemonReplyB.planSnap s |
            return some (Mochi.Coord.failure q "no coordination snapshot")
          let .ok D := S.rd | return some (Mochi.Coord.failure q "unreadable snapshot")
          let keys := f.keys.get
          let some rs := rows.orElse (fun _ => Mochi.Foot.ConflictsCold.cold keys D.reads) |
            return some (Mochi.Coord.failure q "uncertified conflict rows")
          return Mochi.Coord.decideOn q intent inp D.reads keys rs state now events) then
        logD s!"foot dispatch phase: resolve coordination {(← IO.monoMsNow)-tCoord} ms rows={rows.isSome} decided=true rss_mb={mb ((← residentBytes).getD 0)}"
        return ← workerFoot d f F s none
      logD s!"foot dispatch phase: resolve coordination {(← IO.monoMsNow)-tCoord} ms rows={rows.isSome} decided=false rss_mb={mb ((← residentBytes).getD 0)}"
    let tHead ← IO.monoMsNow
    if job.checkedHead.isSome then
      let actual := (Mochi.Remote.DaemonReplyB.planSnap s).bind fun S => match S.rd with
        | .ok D => some (Mochi.Foot.LandAdmission.frontier f.packed D.reads)
        | .error _ => none
      if let some r := Mochi.Remote.CheckedMerge.refusal job.checkedHead actual then
        job.noteRefusal "head"
        job.answer.resolve (renderB job.rt r)
        return ← workerFoot d f F s none
    if let .agent cmd _ := job.req then
      if let some acts ← Mochi.Shell.WsNewGuard.check job.adoptWorkspace cmd then
        job.noteRefusal "workspace"
        job.answer.resolve (renderB job.rt (.acts acts))
        return ← workerFoot d f F s none
    let some S := Mochi.Remote.DaemonReplyB.planSnap s | throw (IO.userError "footprint wait has no snapshot")
    let pub ← f.pub.get
    let rows := if usesRows job.req then pub.bind (·.rows) else none
    let current := {f with flat := (pub.map (·.flat)).getD f.flat}
    let start ← IO.monoMsNow
    -- C31-R-dispatch-phases: `dispatch_ms` is `start - turn`, this whole span, and
    -- it was one number. Everything in it is parent-side; a resolve that is refused
    -- for memory in its child still spent 158 s here first. This closes the span, so
    -- the gates above account for it and nothing is left unattributed.
    logD s!"foot dispatch phase: head+guard {start-tHead} ms; dispatch total {start-turn} ms kind={reqKind job.req} ws={reqWs job.req} rss_mb={mb ((← residentBytes).getD 0)}"
    let decision := MappedRetry.route job.reqB (pub.map (·.gen)) job.mappedPlan
      job.hotPrior.isSome d.L.landHardMs job.adm start
    let result : Except String FootCandidate ←
      match decision with
      | .replace =>
        journalStage d "stale"
        match job.mappedRetry with
        | some wake => wake.resolve queue
        | none => stopFootJob job "stale" "Main changed during refresh. Nothing written. Retry refresh.\n"
        return ← workerFoot d f F s none
      | .stale => pure (.error "stale")
      | .expired => pure (.error "time")
      | .invalid =>
        stopFootJob job "invalid-plan" "Missing refresh plan or publication. Nothing written.\n"
        return ← workerFoot d f F s none
      | .accept (req,plan) =>
        job.phase.modify fun s => s ++ s!" dispatch_ms={start - turn}"
        pure (.ok (.plan req plan))
      | .ordinary =>
        -- A landing's plan made ahead (`planAhead`) is what planning here would give while
        -- main is still the generation it was planned on. When main has moved it is planned
        -- ahead once more. A second move invalidates a checked preparation.
        match job.mappedPlan with
        | some (gen,req,plan) =>
          if pub.map (·.gen) == some gen then
            job.phase.modify fun s => s ++ s!" dispatch_ms={start - turn}"
            pure (.ok (.plan req plan))
          else if let some wake := job.mappedRetry then
            journalStage d "stale"
            wake.resolve queue
            return ← workerFoot d f F s none
          else if d.policy.checked then pure (.error "stale")
          else planHere current S rows job turn start
        | none =>
          -- The ownership and checked-head gates have already run in this
          -- turn. A moved publication invalidates the entire checkout.
          if let some (gen,server,bytes) := job.checkout then
            if pub.map (·.gen) == some gen then
              let ms ← job.planMs.get
              job.phase.modify fun s => s ++ s!" dispatch_ms={start-turn} plan_ms={ms} checkout=reused"
              pure (.ok (.ws server bytes))
            else planHere current S rows job turn start
          else planHere current S rows job turn start
    let result : Except String FootCandidate := match ← job.refused.get with | some why => .error why | none => result
    match result with
    | .error "stale" =>
      stopFootJob job "stale" "Main changed during refresh. Nothing written. Retry refresh against the new head.\n"
      workerFoot d f F s none
    | .error what =>
      logD (plannedEndLine (reqKind job.req) what)
      job.noteRefusal what
      job.answer.resolve (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)
")))
      workerFoot d f F s none
    | .ok (.ws server bytes) =>
      -- C31-R-wsnew-span: a `workspace new` left about 1.8 s of its request line
      -- under no phase at all, so there was no way to tell the daemon's own
      -- post-plan work from the socket write of a multi-megabyte reply. Name both:
      -- `acts_ms` here, `send_ms` where the bytes go out.
      let actsFrom ← IO.monoMsNow
      discard <| performAll server
      let actsTo ← IO.monoMsNow
      job.phase.modify fun s => s ++ s!" commit_ms={actsTo - actsFrom} acts_ms={actsTo - actsFrom} reply_kb={bytes.size / 1024}"
      job.answer.resolve bytes
      workerFoot d f F s none
    | .ok (.plan req p) =>
      let p := if d.policy.checked && job.mappedPlan.isSome then p
        else finishPacked d.policy S f job req p
      journalStage d "commit"
      match Mochi.Remote.DaemonReplyB.next F (fun _ _ _ => p) s with
      | .wait k => workerFoot d f F (k (job.now,req)) (some job) 0 (← IO.monoMsNow)
      | _ => throw (IO.userError "footprint machine stopped waiting before its plan")
  | .publish S k =>
    let initial := (← f.pub.get).isNone
    let rows ← rowsFoot d S f.keys (!initial)
    let previous := ((← f.pub.get).map (·.flat)).getD f.flat
    let flat ← match S.rd with
      | .ok D => publishFlatIn d f S D.reads
      | .error _ => pure previous
    let saved ← f.saved.get
    let gen ← d.nextGen.modifyGet fun n => (n,n+1)
    let P : FootPublication := ⟨gen,S,rows,flat,saved,Mochi.Remote.Publication.renderIndex S.rd flat⟩
    f.pub.set (some P)
    startConfItems d f P
    workerFoot d f F k cur
  | .deliver p S k =>
    journalStage d "deliver"
    let deliver ← IO.monoMsNow
    discard <| performAll (p.server.map Mochi.Remote.ActionB.toAction)
    let actions ← IO.monoMsNow
    -- DaemonReplyB.next sends a batchless reply with the unchanged S0.
    -- Preserve its generation, including rows installed by warmup.
    let flags ← if p.batch.isSome then do
        let rows ← rowsFoot d S f.keys
        let flags ← IO.monoMsNow
        let previous := ((← f.pub.get).map (·.flat)).getD f.flat
        let flat ← match S.rd with
          | .ok D => publishFlatIn d f S D.reads
          | .error _ => pure previous
        let saved ← f.saved.get
        let gen ← d.nextGen.modifyGet fun n => (n,n+1)
        let P : FootPublication := ⟨gen,S,rows,flat,saved,Mochi.Remote.Publication.renderIndex S.rd flat⟩
        f.pub.set (some P)
        startConfItems d f P
        pure flags
      else pure actions
    if let some job := cur then
      job.durable.set (p.batch.any fun b => !b.objs.isEmpty)
      -- wal_ms counts just sys calls, excluding snapshot extension and publication.
      let published ← IO.monoMsNow
      job.phase.modify fun s => s ++ s!" wal_ms={walMs} actions_ms={actions - deliver} rows_ms={flags - actions} publish_ms={published - flags}"
      -- The old repair hook reads only batch presence and moved-refusal text.
      -- The proved shadow keeps those while leaving large payloads packed.
      let note ← repairReply d job ⟨p.batch,[],Mochi.Remote.PlanReplyB.shadow p.reply⟩
      let answer := Mochi.Remote.PlanReplyB.render job.rt (Mochi.Remote.PlanReplyB.restore p.reply note)
      let commitMs := (← IO.monoMsNow) - commitFrom
      job.phase.modify fun s => s ++ s!" commit_ms={commitMs}"
      job.answer.resolve answer
    workerFoot d f F k none
  | .refuse r k =>
    if let some job := cur then
      job.noteRefusal "wal"
      job.answer.resolve (renderB job.rt r)
    workerFoot d f F k none
  | .done r =>
    if let some job := cur then
      job.noteRefusal "wal"
      job.answer.resolve (renderB job.rt (r.getD stopResp))
    logD "the footprint store protocol stopped; exiting for recovery"
    IO.Process.exit 1


/-- Compatibility for the existing specialized GET routes. Loaded states
exist only in the bounded child that computes this reply. -/
def specialFootReply (h : Http.Head) (S : FootSnapshot) : ByteArray :=
  let st := Mochi.Impl.Fast.FState.loadB S.bytes S.l
  let H : Snap := ⟨[],[],st⟩
  if HeadCk.isCkStream h then
    let fl := match st with | .ok s => Flat.Flat.of s | .error _ => Flat.Flat.none
    HeadCk.ckStreamReplyB H fl
  else if HistoriesPR.isGet h then
    let ix := match st with | .ok s => Rix.Rix.of s | .error _ => Rix.Rix.none
    HistoriesPR.reply st ix
  else match FileAtR.parse h with
    | some (cid,f,fr,to) =>
      let bg := match st with | .ok s => Flat.BixG.of s | .error _ => Flat.BixG.none
      FileAtR.reply st bg cid f fr to
    | none =>
      let fl := match st with | .ok s => Flat.Flat.of s | .error _ => Flat.Flat.none
      HeadCk.ckReplyB H fl

def specialFootReplyMapped (h : Http.Head) (S : FootSnapshot) : ByteArray :=
  match S.rd with
  | .ok D => Mochi.Foot.SpecialRead.reply h (Mochi.Foot.memoHeads D.reads)
  | .error _ => specialFootReply h S

def specialFootReplyBounded (h : Http.Head) (S : FootSnapshot) : ByteArray :=
  match S.rd with
  | .ok D => Mochi.Foot.SpecialRead.reply h D.reads
  | .error _ => specialFootReply h S

theorem specialFootReplyBounded_eq (h : Http.Head) (S : FootSnapshot) :
    specialFootReplyBounded h S = specialFootReplyMapped h S := by
  cases hr : S.rd <;>
    simp only [specialFootReplyBounded,specialFootReplyMapped,hr,Mochi.Foot.memoHeads_eq]

#print axioms specialFootReplyBounded_eq

theorem specialFootReplyMapped_eq (head : Http.Head) (S : FootSnapshot) (T : SnapT)
    (h : Mochi.Remote.RdMachine.RelF2 S T) : specialFootReplyMapped head S = specialFootReply head S := by
  cases hr : S.rd with
  | error e => simp only [specialFootReplyMapped,hr]
  | ok D =>
    have hd := h.2.2.2.1
    cases hs : T.st with
    | error e => rw [hr,hs] at hd; exact hd.elim
    | ok st =>
      rw [hr,hs] at hd
      have hb : S.bytes = T.bytes := by simp only [Mochi.Remote.RdMachine.SnapF.bytes,SnapT.bytes,h.1,h.2.1]
      have hl : Mochi.Impl.Fast.FState.loadB S.bytes S.l = .ok st := by
        rw [hb,h.2.2.1]
        exact h.2.2.2.2 st hs
      simp only [specialFootReplyMapped,hr,Mochi.Foot.memoHeads_eq,Mochi.Foot.SpecialRead.reply_eq hd.reads]
      simp only [Mochi.Foot.SpecialRead.canonical,specialFootReply,hl]
      rfl


def specialFoot (h : Http.Head) : Bool :=
  HeadCk.isCkStream h || HistoriesPR.isGet h || (FileAtR.parse h).isSome || HeadCk.isCkGet h

/-- The existing fork's byte transport also bounds pure read replies. -/
def wireFoot (d : Daemon) (f : Unit → ByteArray) (deadline : Option Nat := none)
    (optionalBasis : Bool := false) : IO (Except String ByteArray) := do
  let deadline := deadline.getD ((← IO.monoMsNow) + min d.L.readHardMs d.L.landHardMs)
  -- Waiting behind a landing consumes this read's budget too. Do not leave
  -- an uncancellable poolTake task holding a read slot after its refusal.
  let mut got := false
  while !got do
    if (← IO.monoMsNow) ≥ deadline then return .error "time"
    let cap ← d.pool.get
    got ← poolTry d cap
    unless got do
      -- A successful checkout primes this optional cache after its writer
      -- reply. A stalled refresh must not hold the client here either.
      if optionalBasis then
        for (_, (_, _, job, _, _, _)) in ← d.attempts.get do
          if MappedWriter.offLane job.reqB then return .error "pool-full"
      IO.sleep 5
  try
    let remaining := deadline - (← IO.monoMsNow)
    if remaining == 0 then return .error "time"
    if d.child then
      let (code,bytes) ← planChildRaw f d.L.landMemBytes.toUInt64
        (min (min remaining d.L.landHardMs) 4000000000).toUInt32
      match code with
      | 0 => return .ok bytes
      | 1 => return .error "time"
      | 3 => return .error "worker availability"
      | 5 => return .error "memory"
      -- a crash, a non-zero exit or a short write: status 2, not the cap
      | _ => return .error "plan"
    return .ok (← IO.wait (Task.spawn (prio := .dedicated) f))
  finally poolDrop d

/-- The soft deadline answers early; its admission slot lasts until the
bounded computation ends, as in the existing serveRead. -/
def serveFootWire (d : Daemon) (rid : Nat) (c : Connection) (f : Unit → ByteArray)
    (deadline : Option Nat := none) (keep : ByteArray → IO Unit := fun _ => pure ()) : IO Unit := do
  unless d.child do
    if let some r := (← d.active.get)[rid]? then d.reading.modify (·.insert rid r)
  let task ← IO.asTask (prio := .dedicated) (wireFoot d f deadline)
  let timer ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  let result ← IO.waitAny [task.map some, Task.map (x := timer) (sync := true) (fun _ => none)]
  match result with
  | some (.ok (.ok bytes)) => keep bytes; sendCloseB c bytes
  | some (.ok (.error what)) => sendCloseB c (← readFailureBytes d rid what)
  | some (.error e) =>
    noteReadFailure d rid "exception"
    sendClose c (busy s!"{e}\n")
  | none =>
    noteReadFailure d rid "soft-time"
    sendClose c (busy "the read took too long\n")
  discard <| IO.wait task
  d.reading.modify (·.erase rid)


/-- PullRanges.reply_eq proves the concatenated sends are the unchanged pull
wire. Iterate only offsets here; constructing the model's whole parts list
would retain every chunk. The mapping is the ready snapshot's immutable base. -/
def sendPullRanges (c : Connection) (b : Bytes) (m : Mochi.Disk.Mmap)
    (tail records : ByteArray) (n off : Nat) : IO Unit := do
  let objectCount := m.size+tail.size-n
  let logCount := records.size-off
  try
    c.send (Mochi.Remote.PullRanges.head (replyVersion b) objectCount logCount)
    for p in Mochi.Remote.PullRanges.ranges n (m.size-n) do
      c.send (m.slice p.1 p.2)
    let start := n-m.size
    for p in Mochi.Remote.PullRanges.ranges start (tail.size-start) do
      c.send (tail.extract p.1 (p.1+p.2))
    c.send (Mochi.Remote.PullRanges.logHead logCount)
    for p in Mochi.Remote.PullRanges.ranges off (records.size-off) do
      c.send (records.extract p.1 (p.1+p.2))
    c.shutdown
  catch _ => pure ()

/-- Only the exact prefix decision crosses the bounded fork; large successful
pulls are sent from the already-open mapping in fixed-size pieces. The same
pool, soft/hard deadlines, version and prefix refusal are retained. -/
def servePullRangesFoot (d : Daemon) (rid : Nat) (f : FootRuntime) (S : FootSnapshot)
    (c : Connection) (rt : Http.Route) (n : Nat) (hash log : Bytes) : IO Unit := do
  let .proto b _ := rt | return ← (serveFootWire d rid c
    (fun _ => PullB.render rt (PullB.answer n hash log S.bytes S.l)))
  let task ← IO.asTask (prio := .dedicated) do
    match ← wireFoot d (Mochi.Remote.PullRanges.check n hash log (Thunk.mk fun _ => S.bytes) S.l) with
    | .error what => pure (Except.error what : Except String Bool)
    | .ok bytes => match Mochi.Impl.BCodec.bool.decode bytes with
      | some yes => pure (.ok yes)
      -- not the cap: the reply arrived and did not decode (`planEnded`)
      | none => pure (.error "plan")
  let timer ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  let result ← IO.waitAny [task.map some, Task.map (x := timer) (sync := true) (fun _ => none)]
  match result with
  | some (.ok (.ok true)) => sendPullRanges c b f.raw S.ot S.l n log.length
  | some (.ok (.ok false)) => sendCloseB c (PullB.render rt Mochi.Remote.PullRanges.refusal)
  | some (.ok (.error what)) => sendCloseB c (← readFailureBytes d rid what)
  | some (.error e) =>
    noteReadFailure d rid "exception"
    sendClose c (busy s!"{e}\n")
  | none =>
    noteReadFailure d rid "soft-time"
    sendClose c (busy "the read took too long\n")
  discard <| IO.wait task


def newFootJob (reqB : ReqB) (rt : Http.Route) (adoptWorkspace : Bool := false)
    (checkedHead : Option (List Nat) := none) (lease : Option Nat := none)
    (rid : Nat := 0) (auto : Bool := false)
    (clientRows : Option (List (List String × Option (List Nat))) := none) : IO Job := do
  let answer ← IO.Promise.new
  let cand ← IO.Promise.new
  cand.resolve .unplanned
  return ⟨auto, ← wallMs, reqB.light, reqB, rt, ← IO.monoMsNow, answer,
    ← IO.mkRef "footprint", cand, ← IO.mkRef 0, ← IO.mkRef "", ← IO.mkRef Mochi.Remote.ReplanViews.empty,
    adoptWorkspace, ← IO.mkRef none, checkedHead, ← IO.mkRef none, lease, (0,rid), ← IO.mkRef false, none, none, none, none, clientRows,
    -- offLanePrior: not yet re-planned off the lane (SPEED/writer-dispatch)
    none, none, none⟩


-- C31-R-merge-gate-early: a request that will be refused for want of a clean
-- joined-tree statement check refuses NOW, not after its plan.
--
-- `RequiredMerge.guard need fr evidence p` takes the plan as an argument, and a `let` in
-- compiled Lean is strict, so the plan is paid in full before the refusal replaces it.
-- Measured against production on 2026-12-25 while main had two heads: `mochi refresh`
-- answered "refused: publishing this merge needs a clean joined-tree statement check" in
-- 2 min 50 s, twice, and `mochi resolve` took 2 min 59 s. An agent that cannot refresh
-- cannot resolve anything either, so this is three minutes to be told to go away.
--
-- `queryRefusal` is the same decision over the publication's reader and key cache --
-- `queryRefusal_eq` proves it is `readRefusal`, and `readRefusal_eq` that that is the
-- `stateRefusal` the planner applies -- and it is the directory-query reader, so it does
-- not build the quadratic raw tree predecessor lists to reach a verdict. The frontier is
-- `cachedFrontier`, which `cachedFrontier_eq` proves is `readFrontier` for a valid cache.
-- Nothing is given up by refusing here: `mayPublish` is false for every command the gate
-- does not apply to, and `requiredAt` is false unless main really has several heads and
-- the tree really is pinned.
open Mochi Mochi.Impl.Agent Mochi.Foot in
def earlyMergeRefusal (f : FootRuntime) (P : FootPublication) (reqB : ReqB) :
    IO (Option Mochi.Remote.Resp) := do
  let .agent cmd inp := reqB | return none
  unless Mochi.Foot.RequiredMerge.mayPublish cmd do return none
  let .ok D := P.snapshot.rd | return none
  let keys := f.keys.get
  let fr := Mochi.Foot.cachedFrontier keys D.reads
  return Mochi.Foot.RequiredMerge.queryRefusal keys D.reads cmd inp.base.toList fr inp.wsFacts

/-- C31-R-tree-gate-early: refuse a duplicate-path landing BEFORE it is queued.

`TreeGate.guard` is the real check and is unchanged, but it is defined on the plan's
output batch, so it cannot answer until the plan exists. Measured on a copy of production:
a landing `guard` was always going to refuse for duplicate paths still paid the whole
reconciliation first -- 8,066 MB of private memory in its planning child over 272 s from a
base 13 changes behind head, and on the box the same landing from base 1893 against head
1924 ran 28.7 minutes and crossed a 14 GB cap. For scale, a landing from that base with no
content at all cost 7,936 MB, so the cost is base distance, not duplication; paying it
only to learn "refused" is pure waste.

A cached basis supplies paths directly. On a miss the bounded child checks
the same files and byte cap without assembling or retaining their contents
(LandAdmission.cold_eq). The connection runtime has no bootstrap rows or
table. A failed child still defers to the planning gate.

For a new submission, `TreeGateEarly.earlyClash_sound` explains the refusal. A path the
workspace has, its base lacks and main already holds is a second inode at a taken place,
which is `treeConflicts`' third case, so `guard` would have rejected the landing anyway.
The importer property that discharges its hypothesis -- a path absent at the base and
present in the workspace is created with a NEW inode -- is `Mochi.Impl.Agent`'s snapshot
diff, the same one `modeDiff` carries modes on; it is named in the statement rather than
assumed in `docs/TCB.md`. -/
def earlyTreeRefusal (d : Daemon) (f : FootRuntime) (P : FootPublication) (reqB : ReqB) :
    IO (Option String) := do
  let .agent (.land ws ag it _ _) inp := reqB | return none
  let .ok D := P.snapshot.rd | return none
  let some (Mochi.Impl.Agent.Base.change n) := Mochi.Impl.Agent.Base.parse inp.base.toList
    | return none
  let [h] := Mochi.Foot.LandAdmission.frontier f.packed D.reads | return none
  -- A workspace cut at head and landed straight away -- the common case -- cannot
  -- duplicate anything: a path absent from its base is absent from main, because they are
  -- the same change. `TreeGateEarly.earlyCheckP_same` is that, so skipping here gives up
  -- no refusal. It matters: with the check running on every landing, three concurrent
  -- ones from head each paid 10-19 s to be told `clean`.
  if n == h then return none
  let cached := (← f.bases.get).find? (·.1 == n)
  if cached.isNone && !D.reads.main.contains n then return none
  -- IN A BOUNDED CHILD. Main's live paths need the head tree's ops and a flatten, which
  -- measured 2,957 MB of growth when it ran here: the late gate pays the same cost, but
  -- it pays it inside the planning child, and moving it into the long-lived parent is the
  -- wrong trade -- the parent's resident size is what `poolFor` subtracts from the
  -- planning budget and what the cgroup keeps. Only the verdict crosses back.
  let compute : Unit → ByteArray := fun _ =>
    -- A path-only negative check can skip the optional hoist. A positive
    -- verdict still requires the original basis, full guard and no retry.
    let R := Mochi.Foot.LocalLand.treeReader f.keys.get D.reads
    let main := Mochi.Foot.livePathsTab R h
    let paths := match cached with
      | some (_,fs) => some (fs.map Prod.fst)
      | none =>
        match main, Mochi.Foot.livePathsTab R n with
        | some head, some base =>
          if (Mochi.Remote.TreeGateEarly.earlyClashesP head base (inp.files.map Prod.fst)).isEmpty then none
          else Mochi.Foot.LandAdmission.cold (96 * 1024 * 1024) R n
        | _,_ => none
    match paths with
    | none => ByteArray.empty
    | some basePaths =>
      match main.bind (fun mainPaths =>
        Mochi.Remote.TreeGateEarly.earlyCheckP mainPaths basePaths (inp.files.map Prod.fst)) with
      | some pl =>
        -- A retry creates no new inode. Only issue the early refusal after
        -- excluding both retry predicates (LandAdmission.no_retry).
        if Mochi.Foot.LandAdmission.possibleRetry f.packed D.reads
            (ag.getD (Mochi.Impl.Agent.wsId ws)) it (.change n) then ByteArray.empty
        else match pl.reply with | .fail m => m.toUTF8 | _ => ByteArray.empty
      | none => ByteArray.empty
  match ← wireFoot d compute with
  | .error what =>
    -- A cap, a crash or a busy pool: carry on and plan exactly as before. This check is
    -- an optimisation and must never refuse a landing because the check itself failed.
    logD s!"foot: early tree check declined ({what}); planning as before (base={n} head={h})"
    return none
  | .ok bytes =>
    if bytes.isEmpty then
      logD s!"foot: early tree check: no refusal (base={n} head={h}, {inp.files.length} files)"
      return none
    else
      logD s!"foot: early tree check REFUSED a landing before planning (base={n} head={h})"
      return String.fromUTF8? bytes

/-- A cold basis always stays in the bounded read child. A failed fork or
cap is a refusal, never a second, uncapped history walk in the parent.
EverydayBasis.produce_eq and BasisPacket.decodeRefs_encodeRefs preserve the
successful canonical value; the parent keeps the unchanged bounded cache. -/
def statusBasisInFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (n : Nat)
    (deadline : Option Nat := none) (optionalBasis : Bool := false)
    (fullStatus : Bool := false) : IO (Except String (Option Mochi.Impl.Fast.WorkspaceB)) := do
  if let some (_, fs) := (← f.bases.get).find? (·.1 == n) then return .ok (some fs)
  -- C31-R-status-nonhead-base: the same answer for the same numbered change, without
  -- rebuilding it in the bounded child to be told nothing again. On production (vibux,
  -- head 2158) each of these cost 6.5-8.2 s idle and 14-26 s under load, on EVERY status
  -- of a workspace parked at such a base, for ever: ws=hostfix93 at base 2093 paid it on
  -- every read for days. Settled before building this, by measurement and not assumption:
  -- resolving the very conflict that makes the view unbuildable does NOT make it
  -- buildable (the join keeps its own open sides), main moving does not, a cold daemon
  -- with the footprint deleted does not, and no transient producer-none exists -- 8
  -- landings x every change answered 200 throughout, so "just landed, no snapshot column
  -- yet" never takes this branch. The line above is the argument that matters: it keeps
  -- positive bases across any number of landings with no revalidation, so if a numbered
  -- change's basis could move, that cache would already be wrong.
  if (← f.noBasis.get).contains n then
    logD s!"foot: status basis unobtainable for base={n}; reason=producer-memo \
(remembered from an earlier read; a numbered change's view does not change)"
    return .ok none
  -- `.ok none` has four causes and named none of them, so
  -- "does production ever return `.ok none`?" could only be answered from the ABSENCE of
  -- the success line below -- which is how that question stayed open for a week. Each
  -- cause now says which it is. The wording is deliberately NOT `no status basis for
  -- base=`: tools/health/journal.py counts that one, and it means a request was REFUSED
  -- for want of a basis, which none of these four are.
  let .ok D := S.rd
    | do
      logD s!"foot: status basis unobtainable for base={n}; reason=snapshot \
(the mapped snapshot does not read)"
      return .ok none
  unless D.reads.main.contains n do
    logD s!"foot: status basis unobtainable for base={n}; reason=not-on-main \
(main does not carry this change)"
    return .ok none
  let base := ((← f.bases.get).head?.map Prod.snd).getD []
  let t0 ← IO.monoMsNow
  let result ← if d.child then do
      match ← wireFoot d
          (fun _ => Mochi.Foot.EverydayBasis.produce base f.paths f.flat f.bootHead f.keys.get D.reads n ()) deadline optionalBasis with
      | .error why => return .error why
      | .ok bytes =>
        let some fs := Mochi.Foot.BasisPacket.decodeRefs base bytes
          | return .error "basis packet"
        pure fs
    else pure (Mochi.Foot.SavedBasis.basis f.paths f.flat D.reads n)
  let some fs := result
    | do
      -- The costly one, and the one production hits: the whole basis is computed in the
      -- bounded child before this answer is known. Measured on vibux at head 2158, bases
      -- 2093/2094/2102: 6.5-8.2 s idle and 14-26 s under load, per read, for ever.
      logD s!"foot: status basis unobtainable for base={n}; reason=producer \
child={d.child} wall_ms={(← IO.monoMsNow)-t0} (the producer answered none, which for a base \
with a conflicted live file is what viewFiles and basisRd answer)"
      f.noBasis.modify fun ns => n :: (ns.filter (· != n)).take 63
      return .ok none
  logD s!"status basis: base={n} child={d.child} wall_ms={(← IO.monoMsNow)-t0}"
  let size (w : Mochi.Impl.Fast.WorkspaceB) : Nat := w.foldl (fun z (p,b) =>
    z + b.size + p.foldl (fun z s => z + s.utf8ByteSize + 32) 64) 0
  let cap := d.statusBasisBytes
  if size fs > cap then
    if fullStatus then
      -- C31-R-status-nonhead-base (c). The base number is carried in the reason because
      -- neither `readFailureBytes` call site has it, and the refusal is worth nothing to
      -- an agent without it: "no status basis for change" names no change to refresh.
      -- The journal line is written HERE, where `n` is in scope, in the wording
      -- tools/health/journal.py already parses (NO_BASIS) and the fixture records.
      logD s!"foot: no status basis for base={n}; refused rather than read the whole view"
      return .error s!"basis-size:{n}"
    else
      logD s!"foot: status basis unobtainable for base={n}; reason=size \
bytes={size fs} cap={cap} (built, then discarded for --status-basis-mb)"
      return .ok none
  f.bases.modify (Mochi.Foot.BasisSharing.keepN size cap n d.statusBases fs)
  return .ok (some fs)

/-- C31-R-status-basis-warm: build the published head's status basis off the request path,
and NEVER at an agent's expense.

`f.bases` holds a basis per base change, so the first `workspace status` at a new head pays
for it in a child while an agent waits and every later one is a hash lookup -- 12,456 ms then
1,624 ms on production with 2140. This does that work once per head instead.

TWO THINGS THE FIRST ATTEMPT GOT WRONG, both found by measuring and both guarded here.

It must use the PUBLICATION's tables, not the boot runtime's: `f.paths` is `none` at boot and
`EverydayBasis.produce` with it yields no basis at all, silently, as `.ok none`. The request
path substitutes exactly `{f with flat := P.flat, paths := P.saved}`.

And it must not compete for the planning pool. `statusBasisInFoot` goes through `wireFoot`,
which takes a pool slot and SPINS for one until `readHardMs`: the first attempt refused after
120 s with reason `time`, holding nothing useful and burning the want. So this looks first --
it starts only when a slot is free beyond the cheap reservation, the same ceiling an ordinary
plan is held to -- and then gives itself a short deadline instead of the read cap, so a warm
that loses the race costs nothing and the next publication asks again. A warm that can make an
agent wait is worse than no warm. -/
partial def basisWarmLoop (d : Daemon) (f : FootRuntime) : IO Unit := do
  let some _ ← IO.wait (← d.basisWake.recv) | return
  let want ← d.basisWant.modifyGet fun w => (w,none)
  if let some n := want then
    if ((← f.bases.get).find? (·.1 == n)).isNone then
      -- IDLE ONLY, and this is the condition that matters. A free planning slot is not
      -- enough: `wsnew_phase_budget.sh` measures a workspace new's dispatch against a
      -- 600 ms budget on a 12.4 MB audit log, and with the warm firing on a free slot it
      -- read 745-950 ms where the same tree without the warm reads 649 ms at worst. The
      -- warm's bounded child is a fork of a multi-gigabyte parent and it costs the
      -- requests beside it, which is the whole thing this must not do. So: nothing in
      -- flight, no planning attempt, and a slot spare beyond an ordinary plan's ceiling.
      -- One 2 s grace for a passing burst, then the want is re-armed for the next
      -- publication to wake rather than spun on.
      let idle : IO Bool := do
        let cap := poolCapFor (← d.pool.get) .agentPlan
        let busy ← d.running.atomically (m := IO) (β := Nat) do return (← get).total
        return busy + 1 < cap && (← d.active.get).isEmpty && (← d.attempts.get).isEmpty
      let mut ok ← idle
      unless ok do
        IO.sleep 2000
        ok ← idle
      unless ok do
        d.basisWant.modify fun w => w.orElse (fun _ => some n)
        logD s!"status basis: warm of base={n} deferred, the daemon is busy"
      if ok then
        if let some P ← f.pub.get then
          let t0 ← IO.monoMsNow
          try
            match ← statusBasisInFoot d {f with flat := P.flat, paths := P.saved} P.snapshot n
                (some (t0 + 30000)) (optionalBasis := true) with
            | .ok (some _) => logD s!"status basis: warmed base={n} wall_ms={(← IO.monoMsNow)-t0}"
            | .ok none => logD s!"status basis: warm of base={n} produced none"
            | .error why => logD s!"status basis: warm of base={n} gave up: {why}"
          catch e => logD s!"status basis: warm of base={n} failed: {e}"
  basisWarmLoop d f

/-- `statusRefsReply` over mapped reads: the same envelope, the same
`StatusBasis.plan`, the same persistent dictionary. -/
def statusRefsReplyFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (body : ByteArray)
    (deadline : Nat) : IO (Except String ByteArray) := do
  let some (ws, j, n, k, rs) := StatusRefs.requestB.decode body
    | return .ok (responseB 400 "text/plain" "invalid compact status\n".toUTF8)
  let canonical ← statusBasisInFoot d f S n (some deadline)
  let canonical ← match canonical with
    | .ok fs => pure fs
    | .error why => return .error why
  let some canonical := canonical
    | return .ok (responseB 409 "text/plain" "status needs the original planner\n".toUTF8)
  let old ← if rs.any (·.2.isNone) then statusBasisInFoot d f S k (some deadline) else pure (.ok (some []))
  match old with
  | .error why => return .error why
  | .ok old =>
    let some old := old | return .ok (responseB 409 "text/plain" "reference base unavailable\n".toUTF8)
    match ← wireFoot d (fun _ => Id.run do
        let some files := StatusRefs.unpack old rs
          | return responseB 409 "text/plain" "reference path unavailable\n".toUTF8
        let p := StatusBasis.plan n canonical j ws files
        let hint := (n, StatusRefs.pack files canonical)
        let hint := if (StatusRefs.encode StatusRefs.hintB hint).size ≤ 1048576 then some hint else none
        return responseB 200 "application/octet-stream"
          (StatusRefs.encode StatusRefs.envelopeB (respForB version p.reply, hint))) (some deadline) with
    | .ok bytes => return .ok bytes
    | .error why => return .error why

/-- `GET /api/cli/rows/N` (C31-R-wsnew-delta): the manifest for base N, so a
client that kept the rows of its own base can name exactly the paths whose
contents it needs. A row is (inode, path, the file's text ids), and equal id
lists mean equal bytes because `fileTextsTab` resolves a file as
`ids.mapM R.text`; nothing here reads the client's tree.

Answered only from the rows this daemon has already published and advances
(`publishFlatIn`), which is what makes it cheap -- `flat prefix publication`
is 153 ms when extended from the previous rows. Any other change is refused
rather than answered by building a tree this read would otherwise pay for, and
A conflicted file needs no refusal here, and the refusal this used to carry was
wrong in scope (C31-R-rows-per-file): `P.rows` are per-CHANGE flags, so "any
change on main is flagged conflicted" refused the manifest for every base and
every agent -- a single board-file conflict from 300 changes back disabled the
delta fleet-wide. The property that matters is per file, and the rows carry it
already: a row's ids are `flatFileRd R c f = flatOf st i f`, and `flattenOrd`
answers `none` exactly when the graph is a zombie, has no total order, or fails
its rank and chain checks, which is what a line conflict IS. So a line-conflicted
file's row carries no ids, and `heldPaths` holds a path only when the row carries
`some ids`, so such a file can never be held. A file that is tree-conflicted but
still linearises takes the ordinary arm, where skipping an item and filtering it
agree. Refusals here are 409 with the reason, so a client can fall back to the
whole checkout. -/
def serveRowsFoot (d : Daemon) (rid : Nat) (P : FootPublication)
    (c : Connection) (n : Nat) : IO Unit := do
  let refuseRows (why : String) : IO Unit := do
    noteReadFailure d rid "rows"
    sendCloseB c (responseB 409 "text/plain" (why ++ "\n").toUTF8)
  match P.snapshot.rd with
  | .error _ => refuseRows "the store is not readable"
  | .ok D =>
    if !D.reads.main.contains n then refuseRows s!"change {n} is not on main" else
    match P.saved with
    | none => refuseRows "this daemon has published no rows yet"
    | some (cn, rs) =>
      if cn != n then refuseRows s!"the published rows are at change {cn}, not change {n}" else
        sendCloseB c (responseB 200 "application/octet-stream"
          (Mochi.Remote.StatusRefs.encode Mochi.Remote.StatusRefs.rowsB (n, rs)))

/-- Cold reconstruction and reply rendering share one read deadline and the
bounded pool. Only explicitly in-process mode enters the parent watchdog. -/
def serveStatusRefsFoot (d : Daemon) (rid : Nat) (f : FootRuntime) (S : FootSnapshot)
    (c : Connection) (body : ByteArray) (basis : Option Nat := none)
    (diffBasis : Bool := false) : IO Unit := do
  unless d.child do
    if let some r := (← d.active.get)[rid]? then d.reading.modify (·.insert rid r)
  let deadline := (← IO.monoMsNow) + min d.L.readHardMs d.L.landHardMs
  let rT ← IO.asTask (prio := .dedicated) do
    match basis with
    | none => statusRefsReplyFoot d f S body deadline
    | some n =>
      let source : IO (Except String (Option Mochi.Impl.Fast.WorkspaceB)) := do
        if !diffBasis then return ← statusBasisInFoot d f S n (some deadline) true
        let .ok D := S.rd | return .ok none
        unless D.reads.main.contains n do return .ok none
        let base := ((← f.bases.get).head?.map Prod.snd).getD []
        if d.child then
          match ← wireFoot d (fun _ => Mochi.Foot.BasisPacket.produceAnyRefs base
              (Mochi.Foot.BasisPacket.basisReaderAt f.bootHead f.keys.get D.reads n) n ()) (some deadline) with
          | .error why => return .error why
          | .ok bytes =>
            let some fs := Mochi.Foot.BasisPacket.decodeRefs base bytes | return .error "basis packet"
            return .ok fs
        return .ok (some (Mochi.Foot.RefreshRd.viewFilesAnyB D.reads (some n)))
      match ← source with
      | .error why => return .error why
      | .ok none => return .ok (responseB 409 "text/plain" "canonical status base unavailable\n".toUTF8)
      | .ok (some fs) =>
        match ← wireFoot d (fun _ =>
            if diffBasis && fs.foldl (fun z x => z + x.2.size) 0 > 128 * 1024 * 1024 then
              responseB 413 "text/plain" "diff base exceeds the read limit\n".toUTF8
            else responseB 200 "application/octet-stream" (StatusRefs.encode StatusRefs.basisB (n, fs))) (some deadline) (!diffBasis) with
        | .ok bytes =>
          if diffBasis && bytes == responseB 413 "text/plain" "diff base exceeds the read limit\n".toUTF8 then
            return .error "read-limit"
          return .ok bytes
        | .error why => return .error why
  let tmo ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  match ← IO.waitAny [rT.map some (sync := true), Task.map (x := tmo) (sync := true) (fun _ => none)] with
  | some (.ok (.ok b)) => sendCloseB c b
  | some (.ok (.error why)) => sendCloseB c (← readFailureBytes d rid why)
  | some (.error e) =>
    noteReadFailure d rid "exception"
    sendCloseB c (responseB 500 "text/plain" s!"{e}\n".toUTF8)
  | none =>
    noteReadFailure d rid "soft-time"
    sendClose c (busy "the read took too long\n")
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase rid)) rT
  discard <| IO.wait rT

/-- Flatten main's directory tree for THIS generation and keep it for as long as the
generation lasts, so `mochi show PATH` stops paying for it per request.

It says so in the journal for the same reason `conflicts items: built gen=` does: without a
line, nothing can tell a memo that works from one that was quietly removed, and the gate
that pins this counts these. -/
def buildCliPaths (f : FootRuntime) (gen : Nat) (R : Mochi.Foot.Rd) :
    IO (Option (List (Nat × List String))) := do
  let t0 ← IO.monoMsNow
  let fs := Mochi.Forge.Repo.files (Mochi.Foot.CliReadRd.source R)
  let n := (fs.map (·.length)).getD 0
  f.cliPaths.set (some (gen, fs))
  logD s!"cli paths: built gen={gen} files={n} ms={(← IO.monoMsNow) - t0}"
  return fs

/-- HTTP parsing, authorization, admission and text rejection reuse the
production shell's existing functions. -/
def handleFoot (d : Daemon) (f : FootRuntime) (c : Connection) : IO Unit := do
  let t0 ← IO.monoMsNow
  let some (n,acc) ← readHeadBy d.L c (t0+d.L.headMs) .empty
    | refuse d c "http" "-" "slow-head" 400 "bad or slow request head\n" (since := t0)
  let some h := Http.parseHead (acc.extract 0 n).toList
    | refuse d c "http" "-" "bad-head" 400 "bad request\n" (since := t0)
  let trace := requestTrace (acc.extract 0 n)
  -- The compact status route keeps the agent authentication and body cap of its
  -- original target, then takes a read slot, exactly as the loaded shell does.
  let compact := h.method == "POST" && h.target == "/api/cli/status"
  -- C31-R-wsnew-delta: a checkout that carries the manifest of what the client
  -- already holds. Authenticated, classed, planned, reserved and audited as the
  -- ordinary checkout it wraps; the manifest only subtracts files from its reply.
  -- The query survives the rewrite: adoption, automation, the lease and the
  -- checked-head witness are all read from it, and dropping them would quietly
  -- turn an adopting or checked checkout into a plain one.
  let asV1 : String → String := fun t =>
    match t.splitOn "?" with
    | _ :: rest => "/api/v1" ++ (if rest.isEmpty then "" else "?" ++ "?".intercalate rest)
    | [] => "/api/v1"
  let deltaCheckout := h.method == "POST" &&
    (h.target == "/api/cli/checkout" || h.target.startsWith "/api/cli/checkout?")
  match checkHeadP d.L d.tok d.priv
      (if compact then { h with target := "/api/v1" }
       else if deltaCheckout then { h with target := asV1 h.target } else h) with
  | .error (code,msg) => refuse d c "http" h.target (headReason code) code msg (since := t0) (trace := trace)
  | .ok cls =>
    let cls := if compact then Class.read else cls
    -- C31-R-conflicts-phases: the pre-handler path had no log points, so a
    -- conflicts request that spent 12.8 s and grew 2.9 GB before its handler
    -- (whose own stages each measured 0 ms) named no phase, and on the box named
    -- none at all between arrival and a 120 s refusal. These bracket admission,
    -- body and publication: everything between the head and the dispatch. The
    -- socket write is named separately by C31-R-wsnew-span's `send_ms`, but only
    -- on the `sendAnswer` path -- `serveFootWire`, which conflicts uses, writes
    -- with `sendCloseB` and is still unnamed.
    let tSlot ← IO.monoMsNow
    let slotFrom ← IO.monoMsNow
    let ran ← withSlot d cls do
      let slotMs := (← IO.monoMsNow) - slotFrom
      logD s!"foot: pre {h.target} slot waited ms={(← IO.monoMsNow)-tSlot} cls={reprStr cls}"
      let some body ← readBodyOr d c h (acc.extract n acc.size) t0 trace
        | pure ()                       -- readBodyOr has answered and journalled it
      let bodyMs := (← IO.monoMsNow) - slotFrom - slotMs
      let startReq (kind : String) (capped : Bool) (ws : String := "") :=
        beginReq d kind capped ws none trace slotMs (some t0) bodyMs
      let sendNow (bytes : ByteArray) (outcome : String) (phase : String := "") := do
        let rid ← startReq "http" false
        let sendFrom ← IO.monoMsNow
        sendCloseB c bytes
        endReq d rid h.target outcome (phase ++ s!" send_ms={(← IO.monoMsNow)-sendFrom}")
      let tPub ← IO.monoMsNow
      let some P ← f.pub.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0) (trace := trace)
      logD s!"foot: pre {h.target} publication gen={P.gen} rows={P.rows.isSome} ms={(← IO.monoMsNow)-tPub} since_head_ms={(← IO.monoMsNow)-t0}"
      if h.method == "GET" && h.target == "/api/publication" then
        let rid ← startReq "publication" false
        sendClose c (Http.render (Http.text 200 d.policy.response) (.fail ""))
        endReq d rid h.target "answered"
        return
      if h.method == "GET" && h.target == "/api/checked-merge" then
        let rid ← startReq "checked-merge" false
        sendClose c (Http.render (Http.text 200 "mochi checked merge 2\n") (.fail ""))
        endReq d rid h.target "answered"
        return
      let basis := if h.method == "GET" then
          match Mochi.Impl.Cli.splitPath h.target with
          | ["api", "cli", "basis", n] => n.toNat?
          | ["api", "cli", "diff-basis", n] => n.toNat?
          | _ => none
        else none
      -- C27-R-project-id: the project's own identity, answered on the `serve` paths too.
      -- The inetd path has the same hook; `serve` dispatches here instead of through
      -- `Http.route`, which is why the first version answered 404 under `serve` and only
      -- worked under socket activation. Both serve paths need it (loaded and footprint).
      if h.method == "GET" && (h.target.splitOn "?").headD "" == "/api/project" then
        let rid ← startReq "project" true
        let lb ← try IO.FS.readBinFile logFile catch _ => pure ByteArray.empty
        match Mochi.Impl.Agent.ProjectGuard.projectId lb.toList with
        | some pid => sendCloseB c (projectResponse pid)
        | none =>
          sendClose c (Http.render
            (Http.text 404 "this store has no landed change to identify it by\n") (.fail ""))
        endReq d rid "/api/project" "answered"
        return
      if let some rowsAt := (if h.method == "GET" then
            match Mochi.Impl.Cli.splitPath h.target with
            | ["api", "cli", "rows", nn] => nn.toNat?
            | _ => none
          else none) then
        let rid ← startReq "rows" true
        serveRowsFoot d rid P c rowsAt
        endReq d rid h.target "answered"
        return
      if compact || basis.isSome then
        -- Attribution reads only the name prefix, not the complete file payload.
        let ws := (Mochi.Impl.BCodec.string.dec (body.extract 0 (min body.size 4096)) 0).map (·.1) |>.getD ""
        let kind := if compact then "status" else if (WorkspaceDiff.target h.method h.target).isSome then "diff-basis" else "status-basis"
        let rid ← startReq kind true ws
        serveStatusRefsFoot d rid {f with flat := P.flat,paths := P.saved} P.snapshot c body basis (WorkspaceDiff.target h.method h.target).isSome
        endReq d rid h.target "answered"
        return
      let logRequest := cliLogTarget h
      let logJson := (logRequest.map (·.1)).getD false
      if let some target := (logRequest.map (fun p => CliRead.Target.log p.2)).or (CliRead.parse h) then
        if let .ok D := P.snapshot.rd then
          -- Change details retain their existing forge compatibility route.
          -- The supported targets are rendered only inside the bounded read.
          let supported := match target with | .change _ => false | _ => true
          if supported then
            let rid ← startReq "cli-read" true
            -- The flattening of main is a function of THIS generation, so build it once
            -- and keep it for as long as the generation lasts. Entries are made only from
            -- the generation they are stamped with, which is what `replyPaths_eq` asks.
            let fs ← match target with
              | .log _ => pure none
              | _ => match ← f.cliPaths.get with
                | some (gen, fs) =>
                  if gen == P.gen then pure fs else buildCliPaths f P.gen D.reads
                | none => buildCliPaths f P.gen D.reads
            -- The UNLIMITED JSON log is the whole of `rowsRd` over every object, and the
            -- one route that dominates this daemon's day (`cliLogJson` above). It is a
            -- function of this generation, so answer it from the generation's own kept
            -- reply when there is one, and keep the reply when there is not. Nothing else
            -- is kept: a LIMITED log already reads only what it prints and its `N` is the
            -- client's, and `log-all/0` is `no changes` rather than a whole text log.
            -- `keep` runs on the ANSWERED branch of `serveFootWire` alone, so a read that
            -- timed out or was refused stores nothing.
            let whole := logJson && (match target with | .log 0 => true | _ => false)
            let kept ← if whole then
                match ← f.cliLogJson.get with
                | some (gen, b) => pure (if gen == P.gen then some b else none)
                | none => pure none
              else pure none
            match kept with
            | some b => serveFootWire d rid c (fun _ => b)
            | none =>
              serveFootWire d rid c (fun _ =>
                match target with
                | .log n => Mochi.Foot.LogAll.replyRd logJson n D.reads
                | _ => (Mochi.Foot.CliReadRd.replyPaths D.reads fs target).getD
                    (responseB 404 "text/plain" "no readable file or change\n".toUTF8))
                (keep := fun b => if whole then f.cliLogJson.set (some (P.gen, b)) else pure ())
            endReq d rid h.target "answered"
            return
      if specialFoot h then
        let rid ← startReq "footprint-special" true
        serveFootWire d rid c (fun _ => specialFootReplyBounded h P.snapshot)
        endReq d rid h.target "answered"
        return
      let (h, body, held) := if deltaCheckout then
          match Mochi.Remote.StatusRefs.checkoutB.decode body with
          | some (hd, inner) => ({ h with target := asV1 h.target }, inner, some hd)
          | none => (h, body, none)
        else (h, body, none)
      let rt := routeB h body
      match reqOfB h body with
      | none =>
        let bytes := (Http.render rt (.fail "")).toByteArray
        match rt with
        | .now code _ _ =>
          if code ≥ 300 then sendNow bytes "refused" s!" status={code} reason=unknown-route"
          else sendNow bytes "answered"
        | _ => sendNow bytes "answered"
      | some (.error msg) => sendNow (Http.render rt (.fail msg)).toByteArray "refused:protocol"
      | some (.ok reqB) =>
        let checkedHead ← match Mochi.Remote.CheckedMerge.parseTarget h.target with
          | .ok h => pure h
          | .error msg => sendNow (Http.render rt (.fail msg)).toByteArray "refused:checked-head"; return
        if let some reply := Mochi.Remote.TextGate.refusalB reqB then
          sendNow (Http.render rt reply).toByteArray "refused:source-text"
          return
        let rid ← startReq (reqKind reqB.light) (cls != .land) (reqWs reqB.light)
        if let (.proto b _,.other (.forge q),.ok D) := (rt,reqB,P.snapshot.rd) then
          serveFootWire d rid c (fun _ =>
            Mochi.Foot.SearchOwnerMemo.protoReply P.flat D.reads q (replyVersion b))
          endReq d rid h.target "answered"
          return
        -- Full/older clients need the same exact basis as compact status.
        -- FullStatusBasis.plan_eq identifies the complete old mapped plan;
        -- IndexedConflictStatus.machine_eq covers a missing dictionary.
        if let (.agent (.status ws j) inp, .ok D) := (reqB, P.snapshot.rd) then
          if let some (.change n) := Mochi.Impl.Agent.Base.parse inp.base.toList then
            if D.reads.main.contains n then
              let deadline := (← IO.monoMsNow) + min d.L.readHardMs d.L.landHardMs
              unless d.child do
                if let some r := (← d.active.get)[rid]? then d.reading.modify (·.insert rid r)
              let canonical ← statusBasisInFoot d
                  {f with flat := P.flat, paths := P.saved} P.snapshot n (some deadline) (fullStatus := true)
              match canonical with
              | .error why =>
                sendCloseB c (← readFailureBytes d rid why)
                d.reading.modify (·.erase rid)
                endReq d rid h.target "refused"
                return
              | .ok (some canonical) =>
                logD s!"foot: full status basis base={n}"
                serveFootWire d rid c (fun _ => renderB rt
                  (StatusBasis.plan n canonical j ws inp.files).reply) (some deadline)
                endReq d rid h.target "answered"
                return
              | .ok none =>
                -- A conflicted numbered base has no single-side dictionary, so the whole
                -- view is read key by key. C31-R-status-nonhead-base (c), BOUNDED: the
                -- item's (c) refused this read outright, and that premise was measured
                -- false -- it answers correctly in 12-20 s here (host, 2026-12-26), and
                -- refusing at once would turn a slow-but-working read into a refusal for
                -- every join-based workspace. What is wrong is not its cost but its
                -- BUDGET. It was given the hard deadline, while `serveFootWire` answers
                -- the client 503 at `readSoftMs` and then waits for the task anyway: past
                -- the soft cap nothing computed can be delivered, the request keeps a
                -- reading slot, and at `readHardMs` the watchdog exits the daemon. That is
                -- the chain behind the two 1,801 s agent:status reads on ws=bfix2.
                --
                -- So the read gets the budget that can still be delivered, and a base
                -- whose read did not fit it is refused at once thereafter. That rests on
                -- the same immutability as `noBasis` above and nothing more: a numbered
                -- change's view does not change, so a read of it that did not fit will not
                -- fit again.
                --
                -- Two budgets bound it, and the second is the one that was missing. What
                -- can be DELIVERED is `readSoftMs`, because that is when `serveFootWire`
                -- gives the client its 503. What the DAEMON has is what is left before the
                -- watchdog exits it: it fires on `now - r.t0 > readHardMs`, time since the
                -- request ARRIVED, where `deadline` above hands the read a fresh
                -- `readHardMs` from here -- so the deadline could sit past the point the
                -- process is killed, which is how a read of this kind takes the daemon with
                -- it. `ReplanDeadline.remaining` keeps that subtraction in one place
                -- (`remaining_le`, `expired`), so a budget already spent reads as 0 rather
                -- than wrapping into a huge one.
                if (← f.noReadFit.get).contains n then
                  logD s!"foot: no status basis for base={n}; refused rather than read the whole view \
(the same read did not fit its budget for this base, and a numbered change's view does not change)"
                  sendCloseB c (← readFailureBytes d rid s!"basis-read:{n}")
                  d.reading.modify (·.erase rid)
                  endReq d rid h.target "refused"
                  return
                let t0r ← IO.monoMsNow
                -- the request's own arrival time, the watchdog's reference point
                let arrived := ((← d.active.get)[rid]?).map (·.t0) |>.getD t0r
                let budget := min d.L.readSoftMs
                  (Mochi.Remote.ReplanDeadline.remaining arrived d.L.readHardMs t0r)
                if budget == 0 then
                  logD s!"foot: no status basis for base={n}; refused rather than read the whole view \
(nothing of readSoftMs={d.L.readSoftMs} or readHardMs={d.L.readHardMs} is left to read it in)"
                  sendCloseB c (← readFailureBytes d rid s!"basis-read:{n}")
                  d.reading.modify (·.erase rid)
                  endReq d rid h.target "refused"
                  return
                serveFootWire d rid c (fun _ => renderB rt
                  (Mochi.Foot.IndexedConflictStatus.plan P.flat f.keys.get D.reads n j ws inp).reply)
                  (some (min deadline (t0r + budget)))
                if (← IO.monoMsNow) - t0r ≥ budget then
                  -- `serveFootWire` has already answered the client its 503 or its cap
                  -- failure and called `noteReadFailure`, so this request delivered no
                  -- status: the journal says refused, as every other read that ends that
                  -- way does. Saying "answered" here is what made these reads look fine
                  -- in the journal while costing 1,801 s each.
                  logD s!"foot: the status read of base={n} did not fit its budget of {budget} ms; \
refusing this base at once from now on (C31-R-status-nonhead-base (c))"
                  f.noReadFit.modify fun ns => n :: (ns.filter (· != n)).take 63
                  endReq d rid h.target "refused"
                else
                  endReq d rid h.target "answered"
                return
        if let .agent (.conflicts json) _ := reqB then
          -- Each stage is forced and timed in IO, not left in the wire closure: a
          -- `let` in a compiled do-block is strict, so forcing here is what makes
          -- the timing attributable. Measured on a 1,933-change clone every stage
          -- below is 0 ms while the request is 12.8 s, which is how we know the
          -- cost is past the handler, in the wire/send path.
          let t0c ← IO.monoMsNow
          logD s!"foot: conflicts entry rows={P.rows.isSome} rd={(match P.snapshot.rd with | .ok _ => true | .error _ => false)} flat={P.flat.isSome} gen={P.gen}"
          -- C31-R-conflicts-boot-window: the rows come from the warmup, not from boot. The
          -- initial publication calls `rowsFoot` with recovery OFF (`!initial`), so a fresh
          -- daemon starts with `rows=none` and only `warmRowsFoot` fills them. Measured on a
          -- clone of production's store: warmup installs at 14.7 s, after which this handler
          -- answers in 13 s with `rows=true`; before it, the same request fell through to the
          -- land planner and ran past 570 s without answering. So wait for the warmup rather
          -- than start a replay that is known not to finish.
          -- Only a provenance-verified daemon can ever obtain rows: `rowsFoot` returns
          -- `none` at once `unless d.prov`, so without `--hot` the warmup can never install
          -- them and waiting would be pure latency before the same fall-through. Wait only
          -- where the wait can succeed.
          let P ← if P.rows.isSome || !d.prov then pure P else do
            let Q ← awaitFootRows f ((← IO.monoMsNow) + 60000)
            let got := (Q.map (·.rows.isSome)).getD false
            logD s!"foot: conflicts waited {(← IO.monoMsNow)-t0c} ms for the rows warmup; rows={got}"
            pure (Q.getD P)
          if let (some rows, .ok D) := (P.rows, P.snapshot.rd) then
            let keys := f.keys.get
            logD s!"foot: conflicts keys forced ms={(← IO.monoMsNow)-t0c}"
            let t1c ← IO.monoMsNow
            let reads := D.reads
            logD s!"foot: conflicts reads forced rows={rows.length} ms={(← IO.monoMsNow)-t1c}"
            if (← IO.getEnv "MOCHID_CONFLICTS_PHASES").isSome then
              conflictsPhases keys reads rows
            let t2c ← IO.monoMsNow
            -- C31-R-conflicts-gen: the items are a function of the publication, so
            -- the generation's memo answers; a miss computes them once and keeps them.
            let its ← warmConfItems d P keys reads rows
            let t2d ← IO.monoMsNow
            let wire := renderB rt (Mochi.Foot.ConflictsDrops.planWith its json).reply
            -- Force the bytes with a branch BEFORE the clock is read. A `let` whose
            -- only strict use sits inside the log's interpolation is paid after that
            -- string's own `←` lifts, which is why this stage read 0 ms while the
            -- request took ten seconds, and why the cost was recorded as the send
            -- path's. It is not: it is the plan's.
            let sz ← if wire.size > 0 then pure wire.size else pure 0
            let t3c ← IO.monoMsNow
            logD s!"foot: conflicts plan+render bytes={sz} items_ms={t2d-t2c} render_ms={t3c-t2d} total_ms={t3c-t0c}"
            serveFootWire d rid c (fun _ => wire)
            endReq d rid h.target "answered"
            return
          logD s!"foot: conflicts falls through to the planner (rows or rd absent even after waiting) ms={(← IO.monoMsNow)-t0c}"
        match reqB with
        | .other (.pull n hash log) =>
          servePullRangesFoot d rid f P.snapshot c rt n hash log
        | _ =>
          if cls == .land then
            -- C31-R-merge-gate-early: the cheapest refusal first.
            let t0m ← IO.monoMsNow
            match ← earlyMergeRefusal f P reqB with
            | some r =>
              logD s!"foot: merge gate REFUSED before planning in {(← IO.monoMsNow)-t0m} ms path={h.target}"
              sendCloseB c (renderB rt r)
              endReq d rid h.target "refused:merge"
              return
            | none => pure ()
            -- C31-R-tree-gate-early: before anything is planned or queued.
            match ← earlyTreeRefusal d f P reqB with
            | some msg =>
              sendCloseB c (renderB rt (.fail msg))
              endReq d rid h.target "refused:tree"
              return
            | none => pure ()
            -- C31-R-obligations-gen: the same request of the same publication renders the
            -- same bytes, so answer the second and later ones from the memo instead of
            -- forking a child to recompute them. Only `obligations`: `conflicts` has its
            -- own items memo, and `status` depends on the workspace tree the request
            -- carries, so a key that was exact would be megabytes and would never hit.
            -- WHAT THE KEY IS, after two wrong tries that the measurements caught.
            -- Not `rt`'s bytes: `routeB` keeps only the body's FIRST BYTE ("the body kept
            -- as its first byte"), which is the same for `obligations` and
            -- `obligations --json`, so with the memo warm from one the other was answered
            -- in the first one's format. Not the whole request body either: two identical
            -- invocations do not send identical bytes, so that key never matched and every
            -- call paid the full 8 s.
            -- It is the JSON FLAG, which is all the reply depends on besides the state:
            -- `obligationsActs json st = queueActs json (queue st)`, and `queue` is a
            -- function of the state alone. The route's first byte (the protocol version
            -- `renderB` writes) and its `write` flag go in too, since the same command can
            -- arrive at /api/v1 or /api/v1/read.
            let oblBody : Option (Bool × Bytes × Bool) := match reqB, rt with
              | .agent (.obligations j) _, .proto v w => some (j,v,w)
              | _, _ => none
            if let some body := oblBody then
              if let some (g,rows) := ← d.oblAt.get then
                if g == P.gen then
                  if let some (_,bytes) := rows.find? (·.1 == body) then
                    logD s!"foot: obligations from the generation memo gen={P.gen} bytes={bytes.size}"
                    sendCloseB c bytes
                    endReq d rid h.target "answered"
                    return
            let job ← newFootJob reqB rt (Mochi.Impl.Agent.WsNewGuard.adoptsTarget h.target) checkedHead (Mochi.Coord.targetToken h.target) rid (autoOf h) held
            -- A watchdog may resolve the promise while a parent-side
            -- preparation is still running. Keep admission until retirement.
            if MappedWriter.offLane reqB || planAhead d reqB || readOnlyCmd job.req then
              let prep ← IO.asTask (prio := .dedicated) do
                try prepareFoot d f P job
                catch _ => stopFootJob job "preparation" "Planning failed before submission. Nothing written.\n"
              try
                let ans ← IO.wait job.answer.result!
                -- Only a job that ANSWERED becomes a generation's answer. A refusal can be
                -- transient -- a full pool, a stopped child, the watchdog -- and caching one
                -- would make it this generation's permanent reply to that request.
                if let some body := oblBody then
                  if (← job.endedAs.get).isNone then
                    -- Two entries are all there can be (json and not), but keep four:
                    -- the key also carries the route's version byte and write flag.
                    d.oblAt.modify fun cur =>
                      let rows := match cur with
                        | some (g,rows) => if g == P.gen then rows.filter (·.1 != body) else []
                        | none => []
                      some (P.gen,((body,ans) :: rows).take 4)
                sendAnswer c job ans
                endJob d rid h.target job
              finally discard <| IO.wait prep
            else
              submitFoot d f P job
              sendAnswer c job (← IO.wait job.answer.result!)
              endJob d rid h.target job
            return
          else
            let requestTime ← wallMs
            serveFootWire d rid c (fun _ =>
              let noTree := match P.snapshot.rd with
                | .ok D => Mochi.Foot.noTreeReplyRd rt reqB.light D.reads
                | .error _ => none
              match noTree with
              | some bytes => bytes
              | none =>
                match rt,reqB,P.snapshot.rd with
                | .forge _,.other (.forge q),.ok D =>
                  Mochi.Foot.SearchOwnerMemo.reply P.flat D.reads q
                | _,_,_ => renderB rt
                  (Mochi.Remote.RdMachine.planBoundedForge P.flat d.prov P.rows requestTime reqB P.snapshot).reply)
        endReq d rid h.target "answered"
    unless ran do
      refuseBusy d c "http" h.target (if cls == .land then "land-queue-full" else "read-slots-full")
        (if cls == .land then "too many landings queued; retry\n" else "busy; retry\n")
        (since := t0) (trace := trace)

def activeConnections (d : Daemon) : IO Nat :=
  d.load.atomically (m := IO) (β := Nat) do pure (← get).conns

partial def acceptFoot (d : Daemon) (f : FootRuntime) (listener : UInt32)
    (backlog : Bool) : IO Unit := do
  -- A boot can concentrate many seconds of ordinary traffic into one burst.
  -- Until the inherited queue empties, leave excess connections in the kernel.
  -- Before the header, every open connection might be of the same class.
  let queued ← if backlog then listenerPending listener else pure false
  if queued then
    let window := max 1 (min d.L.conns (min d.L.reads d.L.lands))
    while (← activeConnections d) ≥ window do IO.sleep 2
  let fd ← acceptOne listener
  if fd == 0xffffffff then
    logD "draining accepted requests"
    while (← activeConnections d) != 0 do
      IO.sleep 10
    -- A handler can return on a watchdog refusal. Also wait for the
    -- serialized writer to finish its last turn before releasing the lock.
    repeat
      let w ← d.writerWatch.get
      if w.current.isNone && w.waiting.isEmpty then break
      IO.sleep 10
    logD "drained"
    return
  let c : Connection := ⟨fd⟩
  let ok ← d.load.atomically (m := IO) (β := Bool) do
    match admitConn d.L (← get) with
    | some ld => set ld; pure true
    | none => pure false
  if ok then
    discard <| IO.asTask (prio := .dedicated) do
      try handleFoot d f c
      catch e => logD s!"footprint connection: {e}"
      finally
        c.close
        d.load.atomically (m := IO) (β := Unit) (modify fun ld => {ld with conns := ld.conns-1})
  else
    -- Finish this refusal before accepting again so the drain cannot
    -- overlook a task that owns a socket but has no admission slot.
    try sendClose c (busy "too many connections; retry\n")
    finally c.close
  acceptFoot d f listener queued

/-- The original shell resources, without booting its loaded snapshot. -/
def newFootDaemon (policy : Admission) (args : List String) : IO Daemon := do
  let tok ← match tokenFile args with
    | some f => pure (some (← IO.FS.readFile f).trimAscii.toString)
    | none => pure none
  let repairRefusals ← IO.mkRef ({} : Std.HashMap String Nat)
  let load ← Std.Mutex.new ({} : Load)
  let snap ← IO.mkRef (none : Option SnapT)
  let jobs ← Std.CloseableChannel.new (α := Job)
  let writerWatch ← IO.mkRef ({} : WriterWatch)
  let restartPending ← Std.Mutex.new false
  let mappedQ ← Std.Mutex.new ({} : MappedWriter.Queue Job)
  let mappedWake ← Std.CloseableChannel.new (α := Unit)
  let planTurn ← Std.Mutex.new (0, 0)
  let attempts ← IO.mkRef ({} : Std.HashMap Nat (Nat × Option Nat × Job × Bool × Nat × Option String))
  let pub ← IO.mkRef (none : Option Pub)
  let nextGen ← IO.mkRef 0
  let rowsAt ← IO.mkRef (none : Option (Nat × Option (List (ChangeId × List Flag))))
  let rowsM ← Std.Mutex.new ()
  let confAt ← IO.mkRef (none : Option (Nat × Except String (List Mochi.Impl.Agent.Item)))
  let basisWant ← IO.mkRef (none : Option Nat)
  let basisWake ← Std.CloseableChannel.new (α := Unit)
  let confM ← Std.Mutex.new ()
  let oblAt ← IO.mkRef (none : Option (Nat × List ((Bool × Bytes × Bool) × ByteArray)))
  let nextAttempt ← IO.mkRef 0
  let running ← Std.Mutex.new ({} : Occupancy)
  let reading ← IO.mkRef ({} : Std.HashMap Nat ReqRec)
  let nextId ← IO.mkRef 0
  let active ← IO.mkRef ({} : Std.HashMap Nat ReqRec)
  let rix ← IO.mkRef (none : Option Rix.Rix)
  let flat ← IO.mkRef (none : Option Flat.Flat)
  let ckpt ← IO.mkRef (none : Option CkptClone.Parts)
  let ckptWrote ← IO.mkRef ([] : List Mochi.Path)
  let bix ← IO.mkRef (none : Option Flat.Bix)
  let bixg ← IO.mkRef (none : Option Flat.BixG)
  let flags ← IO.mkRef (none : Option FlagsKept)
  let kept ← IO.mkRef (none : Option PreK)
  let tab ← IO.mkRef (none : Option Mochi.Impl.Fast.TabI)
  -- C31-R-one-serve: always on; `--hot` made provenance verification opt-in.
  let prov := true
  let priv := args.contains "--private"
  -- C31-R-one-serve: the write lane is not optional either (C27-R-writelane).
  let writeLane := true
  -- C31-R-one-serve: planning always runs in a child. `--plan-in-process` existed only to
  -- turn off the memory cap and the watchdog that the child exists to carry.
  let child := true
  -- C27-R-planlane: planning attempts allowed at once. A child is a fork of a
  -- multi-gigabyte process, so this, not `Limits.lands`, is what bounds planning
  -- memory; the head ticket's retry may run beside them, so the most at once is
  -- `pool + 1`.
  --
  -- `--plan-pool N` fixes it. Without one it is sized from the machine after boot
  -- (`sizePool`, below the boot wait), because the box is temporary and because the
  -- parent's resident size -- the largest term -- is only known once the store has
  -- loaded.
  let fixedPool := flagNat args "--plan-pool"
  let pool ← IO.mkRef (max 1 (fixedPool.getD 1))
  let plan := fun rows kept tab now req S =>
    Mochi.Remote.ResolveRefusalGuard.guardB req <|
    Mochi.Remote.ResolveSides.addB req (Thunk.mk fun _ => S.st)
      (Mochi.Remote.ResolveSeen.loaded req (Thunk.mk fun _ => S.st)
        (Mochi.Remote.ResolveAtomic.guardB req (Mochi.Remote.RepairGate.guardB req S (Mochi.Foot.QueueBytes.plan prov rows kept tab now req S))))
  let planMemo := fun memo rows kept tab now req S =>
    let r := Mochi.Remote.ReplanViews.guarded memo prov rows kept tab now req S
    (Mochi.Remote.ResolveSides.addB req (Thunk.mk fun _ => S.st)
      (Mochi.Remote.ResolveSeen.loaded req (Thunk.mk fun _ => S.st)
        (Mochi.Remote.ResolveAtomic.guardB req r.1)), r.2)
  -- C31-R-one-serve: the replan memo is always kept; `--no-replan-reuse` only made plans
  -- slower.
  let keepMemo := true
  let d : Daemon := { policy, repairRefusals, L := limitsOf args, tok := tok, load, snap, jobs, writerWatch, restartPending, mappedQ, mappedWake, planTurn, attempts, child, statusBasisBytes := ((flagNat args "--status-basis-mb").map (· * 1024 * 1024)).getD (96 * 1024 * 1024), statusBases := (flagNat args "--status-bases").getD 2, pub, nextGen, rowsAt, rowsM, confAt, confM, oblAt, basisWant, basisWake, nextAttempt, pool, running, plan, planMemo, keepMemo, reading, nextId, active, rix, flat, ckpt, ckptWrote, bix, bixg, prov, priv, flags, kept, tab, writeLane }
  return {d with L := limitsForPool args (← pool.get)}

/-- Opt-in mapped daemon. Recovery precedes every mapping, and the store
lock remains held throughout the service lifetime. -/
def serveFoot (args : List String) : IO UInt32 := do
  unless ← (mochiDir : System.FilePath).isDir do logD "no .mochi here"; return 1
  let some lock ← lockStore | logD "the store is locked by another process"; return 1
  try
    let t0 ← IO.monoMsNow
    let policy ← Admission.openStore
    let (ob,lb) ← bootFootprintArrays
    footprintPhase "checked arrays"
    let D ← footprintTables ob lb
    footprintPhase "prepared tables"
    let om := D.objects
    let size := om.size
    let objects := Mochi.Remote.PullRanges.objects om
    let textIndex ← prepareFootTexts D ob lb
    footprintPhase "prepared text index"
    let flatStart ← IO.monoMsNow
    let (flatOld,flatReason) ← Mochi.Shell.FlatBootStamp.readFor ob lb D.small.main
    -- Force this small value before pure index construction. A plain let is
    -- floated past it by native code motion and retains the 290 MB boot array.
    let prefixCell ← IO.mkRef (Mochi.Shell.FlatBootStamp.ofBytes ob)
    let objectPrefix ← prefixCell.get
    footprintPhase "flat stamp read"
    -- One decode of each change fills the op table, the ancestor index, the key
    -- cache and the packed op columns together, instead of one whole-store
    -- decode pass per table (measured: four separate builders 12.8 s, the same
    -- four in one pass 6.5 s, on a kept boot of the Cove copy). The dependency
    -- index keeps its own pass: it is keyed by the op table's ids. The reader
    -- this builds is the same one preparedRunData builds -- fuseTabs_op,
    -- fuseTabs_anc, fuseTabs_keys, fuseTabs_cols discharge exactly the
    -- hypotheses of preparedRunDataWith_eq.
    let fget := Mochi.Disk.changeAtMS D.objects D.index
    let forder := D.small.storeOrder.toList
    let tabs := Mochi.Foot.fuseTabs fget forder D.small.nextId
    let fop := tabs.op
    let fdeps := Mochi.Foot.depIndex fget fop.order
    -- Force the compact dictionary before installing any callback or thunk.
    -- Otherwise pure code motion can keep the original line-ID lists alive.
    let keyCell ← IO.mkRef (Mochi.Foot.PackedKeys.cells tabs.keyCache)
    let packedKeys ← keyCell.get
    footprintPhase "packed key metadata"
    let prepared := Mochi.Foot.PackedKeys.prepare D textIndex fop tabs.anc fdeps
      packedKeys tabs.cols
    let reads := prepared.store
    -- A fork inherits the parent's in-progress thunk but not the thread
    -- evaluating it. Finish the shared root and packed cells before either
    -- warmup or a planning child can observe the boot reader.
    let root := (reads.reads.head Mochi.Impl.treePath).treeOps.size
    logD s!"footprint shared tree_ops={root} keys={prepared.keys.get.entries.size}"
    footprintPhase "constructed reader"
    logD s!"footprint metadata main={D.small.main.size} headIs={repr D.small.headIs} textIndex={textIndex.isSome} opCache={prepared.opCount} keyChanges={packedKeys.size}"
    footprintPhase "reader indexes"
    let d ← newFootDaemon policy args
    footprintPhase "daemon record"
    -- C31-G7-mapped-indexes: the flat prefix table from `.mochi/footprint` when it is
    -- stamped for exactly this store, else built and written. Without it the first
    -- publish's `advanceFlatParent` builds `buildFlatTab R main.back?` over every live
    -- file: a 1.9 GB peak on a 1,175-landing clone. `Foot.flatTab_ok` and
    -- `Foot.flatTab_main` give the premises `f.flat` is used under, and a table whose
    -- change is not on main is refused by the `R.main.contains` check inside.
    let saved ← Mochi.Shell.FlatBootStamp.finish flatStart objectPrefix lb tabs.keyCache reads.reads flatOld flatReason
    -- The first publication builds its table from saved; accept waits for it.
    -- Keeping another immutable copy here pins all boot line IDs after a merge.
    let f : FootRuntime := ⟨← IO.mkRef none,prepared.keys,packedKeys,rfl,none,← IO.mkRef [],← IO.mkRef saved,
      objectPrefix,om,D.small.headIs,none,← IO.mkRef [],← IO.mkRef [],← IO.mkRef none,
      ← IO.mkRef none⟩
    footprintPhase "runtime"
    let F := Mochi.Remote.RdMachine.opsNative d.prov none objects lb reads
    let F := { F with after := fun R b => Mochi.Foot.AfterLookup.indexed f.keys.get R b.objs b.recs }
    let state := Mochi.Remote.DaemonReplyB.ready objects size lb reads
    footprintPhase "machine"
    discard <| IO.asTask (prio := .dedicated) (workerFoot d f F state none)
    while (← f.pub.get).isNone do IO.sleep 20
    footprintPhase "first publish"
    let parentRss := (← residentBytes).getD 0
    if (flagNat args "--plan-pool").isNone then
      let (cpus,_) ← cpuCount
      if let some (budget,_) ← memBudget then d.pool.set (poolFor cpus budget parentRss)
    let d := {d with L := limitsForPool args (← d.pool.get)}
    discard <| IO.asTask (prio := .dedicated) (watchdog d)
    let server ← openListener (parsePort args).toUInt16
    logD s!"ready on 127.0.0.1:{parsePort args} (footprint; boot {(← IO.monoMsNow)-t0} ms; parent {mb parentRss} MB; pool {← d.pool.get}; {if d.priv then "PRIVATE: every request needs the token" else "public"}; commit serial)"
    discard <| IO.asTask (prio := .dedicated) (warmRowsFoot d f)
    -- C31-R-status-basis-warm: here, the first point where `statusBasisInFoot` and `f`
    -- both exist and the pool has been sized. The publish site only leaves a want, and
    -- the boot want is asked for at the END of warmRowsFoot rather than here: the two
    -- boot warms starve each other otherwise, and the basis warm is the one that loses
    -- -- its bounded child was still unfinished at 30 s while the conflicts items were
    -- being built beside it, where the same warm after a landing takes 3.6 s.
    discard <| IO.asTask (prio := .dedicated) (basisWarmLoop d f)
    acceptFoot d f server (← IO.getEnv "LISTEN_FDS").isSome
    -- The daemon workers wait forever. All client tasks have closed.
    IO.Process.exit 0
  catch e => logD s!"footprint startup: {e}"; return 1
  finally unlockStore lock

-- C31-R-one-serve: both mapped/loaded selectors and their six theorems are gone with the
-- choice they made. `mappedServe` defaulted to the mapped parent; `mappedServeOptIn`
-- replaced it defaulting to the LOADED one, turning every fast path into an opt-in flag,
-- and the older selector stayed beside it referenced only by its own proofs.

namespace ResolveDiskProfile
open Mochi Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def phase {α : Type} (label : String) (f : Unit → IO α) : IO α := do
  logD s!"resolve-profile start {label}"
  let t ← IO.monoMsNow
  let a ← f ()
  logD s!"resolve-profile end {label} ms={(← IO.monoMsNow)-t}"
  footprintPhase s!"resolve-profile {label}"
  return a

/-- Local diagnostic only: use the actual mapped boot and force each observed
result before reading the clock. Run in a fresh private store copy. No commit. -/
def run (request out : String) (savedReply : Option String := none)
    (sharedRoots : Bool := false) : IO UInt32 := do
  let raw ← IO.FS.readBinFile request
  let some (.agent cmd@(.resolve ids ws it rd json) i) := decodeReqB raw
    | throw (IO.userError "expected native resolve request")
  let (ob,lb) ← bootFootprintArrays
  let D ← footprintTables ob lb
  let tx ← prepareFootTexts D ob lb
  let get := Mochi.Disk.changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let prepared := preparedRunDataWith D tx tabs.op tabs.anc (depIndex get tabs.op.order)
    tabs.keyCache tabs.cols
  let cmd := withFlagReadsRd prepared.store.reads i.meta cmd
  let .resolve ids ws it rd json := cmd
    | throw (IO.userError "prepared request is not resolve")
  let some kept ← loadKept lb | throw (IO.userError "exact flags cache required")
  unless kept.ll == lb.size && kept.m == D.small.main.size do
    throw (IO.userError "flags cache is not exact")
  let R ← phase "reader" fun _ => do
    let E := if sharedRoots then RdMachine.resolveSharedRootStore prepared.keys i prepared.store
      else RdMachine.resolveReadStore prepared.keys i prepared.store
    IO.println s!"changes={E.reads.storeOrder.size} headIs={E.reads.headIs}"
    return E.reads
  if let some path := savedReply then
    let bytes ← IO.FS.readBinFile path
    let some (.acts acts) := decodeResp bytes.toList
      | throw (IO.userError "expected saved native actions")
    let p := actionsPlan acts
    let req := ReqB.agent cmd i
    let cold ← phase "admission-cold" fun _ => do
      let x := admitRd prepared.store (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
      IO.println s!"admitted={x}"
      return x
    let shared ← phase "admission-shared" fun _ => do
      let x := admitRd {prepared.store with reads := R}
        (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
      IO.println s!"admitted={x}"
      return x
    unless cold == shared do throw (IO.userError "admission differs")
    return 0
  let inp := PreviewRd.replyInput i
  let some b := Base.parse inp.base | throw (IO.userError "bad base")
  let on := (baseOnRd R b).1
  let rit := ResolveRd.intent it ids
  let rd := rd ++ parseReads inp.reads
  let force := fun (tag : String) (acts : List Action) =>
    IO.FS.writeBinFile (out ++ tag) (respForB version (.acts acts))
  let _ ← phase "preflight" fun _ => do
    let its ← IO.ofExcept (ResolveSelected.items ids R kept.rows)
    force ".items" (its.map fun it => outJ it.json)
  let gr ← phase "graph-reads" fun _ => do
    let x := buildReadsRd R inp i.files on rd
    IO.FS.writeBinFile (out ++ ".reads") (toString (repr x)).toUTF8
    return x
  let fs ← phase "fields" fun _ => do
    let x := fieldStatusRd R on i.files
    IO.FS.writeBinFile (out ++ ".fields") (toString (repr x)).toUTF8
    return x
  let _ ← phase "undecided" fun _ => do
    IO.FS.writeBinFile (out ++ ".undecided") (toString (repr (undecidedRd R on ids))).toUTF8
  let pr ← phase "p4" fun _ => do
    let x := p4OnRd R i.files on
    IO.FS.writeBinFile (out ++ ".p4") (encodeAgentB cmd {i with files := mkWorkspaceB x.1})
    return x
  let o ← phase "snapshot" fun _ => do
    let x := snapshotObjRd R (mkWorkspaceB pr.1) on (wsId ws) rit (rd ++ gr)
    IO.FS.writeBinFile (out ++ ".object") (cobjC.enc x).toByteArray
    return x
  let A := PreviewRd.result R o
  let added := prepared.keys.add o
  let cr ← phase "report" fun _ => do
    let x ← IO.ofExcept (ReportRd.reportKeys added A o.id)
    IO.FS.writeBinFile (out ++ ".report") (toString (repr (x.1.id, x.1.edits.length,
      x.1.reads, x.2.flags.map flagName, x.2.staleBy, x.2.conflicts))).toUTF8
    return x
  let extra := ResolveSelected.callback R kept.rows inp i.files json (wsId ws) ids gr
    fs.1 fs.2.1 fs.2.2
  let ex ← phase "callback" fun _ => do
    let x := extra A cr.1 cr.2
    force ".callback" (x.1 ++ [outJ (.obj x.2.1), .exit x.2.2])
    return x
  let _ ← phase "reply" fun _ => do
    let x := PreviewRd.replyDirectKeys added A inp json (wsId ws) (wsDir ws) o.id
      (fun _ _ => ex) pr.2 false cr.1 cr.2
    force ".reply" (noOut json (PreviewRd.landActions o on) ++ x)
  let _ ← phase "retry" fun _ => do
    let x := RetryRd.findKeys added A (wsId ws) rit b i.files
    IO.FS.writeBinFile (out ++ ".retry") (toString (repr x)).toUTF8
  return 0
end ResolveDiskProfile

/- Offline migration cannot use the legacy workspace's first conflict
side as evidence. Use the same strict observation as publication, including
modes, at the union and at each original tip. -/
open Mochi.Remote.Publication in
private def publicationRoots : IO UInt32 := do
  let some lock ← lockStore | throw (IO.userError "store busy")
  try
    let .ok s := Mochi.Impl.Fast.FState.loadB (← readArr objFile) (← readArr logFile)
      | throw (IO.userError "unreadable migration store")
    let some view := observed s | throw (IO.userError "no unambiguous root")
    unless (parentsOf (Mochi.Foot.StoreRd.ofState s).reads view).isSome do
      throw (IO.userError "unreadable parent")
    IO.println (String.intercalate " " ((view.tip :: view.rest).map toString))
    return 0
  finally unlockStore lock

def main (args : List String) : IO UInt32 := do
  match args with
  -- C31-R-one-serve: ONE server. The mapped reader and the hot read paths used to be
  -- opt-in, so a plain `mochid serve` -- what every older script and every agent that does
  -- not know the flags writes -- took the SLOW loaded reader with the hot paths off. Two
  -- selectors encoded that choice with opposite defaults: `mappedServe [] none = true`
  -- (mapped) was replaced by `mappedServeOptIn [] none = false` (loaded) and kept beside it
  -- "intact", referenced by nothing but its own proofs. Production has served mapped and
  -- hot since 2026-12-17, so the choice only ever selected a path nobody wanted.
  | ["build-store"] => Mochi.Shell.Build.invoke "serve" []
  | "serve" :: rest => serveFoot rest
  | ["profile-resolve", request, out] => ResolveDiskProfile.run request out
  | ["profile-resolve-roots", request, out] => ResolveDiskProfile.run request out none true
  | ["profile-resolve-admission", request, reply] => ResolveDiskProfile.run request "" (some reply)
  | ["publication-roots"] => publicationRoots
  | ["flags-table"] => flagsTable
  | "projects" :: rest => projects rest
  | _ => oneShot

