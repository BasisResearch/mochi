import Mochi.Remote.ResolveSidesRd
import Mochi.Remote.WorkspaceDiff
import Mochi.Disk.BootLocated
import Mochi.Disk.LocatedDense
import Mochi.Foot.ReaderIxFuse
import Mochi.Disk.BootVerifyText
import Mochi.Disk.BootTexts
import Mochi.Remote.ReplanViews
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
import Mochi.Foot.AttemptMemo
import Mochi.Foot.PatchFlatLand
import Mochi.Foot.UFlatRetry
import Mochi.Foot.ReplyTabPlan
import Mochi.Foot.LandTreeMemo
import Mochi.Foot.LandTextCache
import Mochi.Foot.CheckoutPrefix
import Mochi.Foot.CheckoutSaved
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
import Mochi.Remote.PlanX
import Mochi.Remote.PlanXH
import Mochi.Remote.PlanXK
import Mochi.Remote.PlanXKB
import Mochi.Remote.Limits
import Mochi.Remote.Projects
import Mochi.Shell.Store
import Mochi.Shell.WsNewGuard
import Mochi.Shell.FootRead
import Mochi.Shell.FlatBoot
import Mochi.Shell.FlatBootStamp
import Mochi.Foot.FlatBootPacket
import Mochi.Foot.FlatPacketRefs
import Mochi.Foot.PackedKeys
import Mochi.Foot.SavedBasis
import Mochi.Foot.BasisPacket
import Mochi.Foot.AfterLookup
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

/-- Interpret the process machine: system calls with `sys`; a delivery
performs the plan's server messages and sends the response; a failure sends
its response. -/
partial def interp (mk : Bytes → Bytes → Plan) (rt : Http.Route) (s : PState)
    (render : Resp → Bytes := Http.render rt) : IO UInt32 :=
  match pNext mk s with
    | .call x k => do interp mk rt (k (← sys x)) render
    | .emit _ k => interp mk rt k render
    | .recv _ k => interp mk rt k render
    | .deliver p k => do
      discard <| performAll p.server
      send (render p.reply)
      interp mk rt k render
    | .fail r => do send (render r); return 1
    | .done => return 0

def oneShot : IO UInt32 := do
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
        return ← interp (CliGet.plan target) (.forge .files) pInit CliGet.render
      finally
        if let some l := lock then unlockStore l
    if let some n := WorkspaceDiff.target h.method h.target then
      unless ← (mochiDir : System.FilePath).isDir do
        send (WorkspaceDiff.basisResponse (.fail "the server has no store\n")); return 1
      let lock ← lockStore
      let code ← interp (WorkspaceDiff.basisPlan n) (.forge .files) pInit WorkspaceDiff.basisResponse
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
      let lock ← lockStore
      if let .agent cmd _ := req then
        if let some acts ← Mochi.Shell.WsNewGuard.check
            (Mochi.Impl.Agent.WsNewGuard.adoptsTarget h.target) cmd then
          send (Http.render rt (.acts acts))
          if let some l := lock then unlockStore l
          return 1
      let ck := (← readArr (inStore Mochi.Crash.headF)).toList
      let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
      -- a resolve reads again what the landings it names read (C27-R-resolve-noread), as
      -- `serve` does: from the state of the bytes the plan is made on
      let flagged (state : Thunk (Except String Mochi.Impl.Fast.FState)) : Req := match req with
        | .agent cmd@(.resolve ..) inp => match state.get with
          | .ok st => .agent (Mochi.Impl.Agent.ACmd.withFlagReads st inp cmd) inp
          | .error _ => req
        | r => r
      let code ← interp (fun co cl =>
        let state := Thunk.mk fun _ => Mochi.Impl.Fast.FState.load co cl
        let r := flagged state
        Mochi.Remote.ResolveSides.forReq r state
          (Mochi.Remote.RepairGate.guardLazy (Mochi.Remote.TreeGate.checkedReq r)
            (Mochi.Remote.RepairGate.baseReq r) state (planR now ck r co cl))) rt pInit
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

open Std.Async Std.Net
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
  | unplanned

instance : Nonempty Cand := ⟨.unplanned⟩

/-- For the journal line. -/
def Cand.name : Cand → String
  | .ws .. => "ws"
  | .plan .. => "plan"
  | .capped what => "capped-" ++ what
  | .unplanned => "none"

def Cand.gen? : Cand → Option Nat
  | .ws g .. => some g
  | .plan g .. => some g
  | _ => none

structure Job where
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

structure Daemon where
  /-- Diagnostic only: repeated stale dirty-tree repairs in this daemon session.
  The commit lane is the sole writer; a landed land/resolve clears the count. -/
  repairRefusals : IO.Ref (Std.HashMap String Nat)
  L : Limits
  tok : Option String
  load : Std.Mutex Load
  snap : IO.Ref (Option SnapT)
  jobs : Std.CloseableChannel Job
  /-- C27-R-planlane: the planning attempts running now, id ↦ when it started
  (monotonic ms), resident memory then, its job, and whether it is in a child.
  This replaces the single `planning` slot, which could only describe one attempt
  (C27-R-concurrency: "per-attempt accounting"). An attempt in a child has its own
  caps (`planChild`), so the watchdog does not stop the daemon for it. -/
  attempts : IO.Ref (Std.HashMap Nat (Nat × Option Nat × Job × Bool))
  /-- plan in a child (default; `--plan-in-process` turns it off) -/
  child : Bool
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
  /-- ids for planning attempts, kept apart from `nextId` so the journal's request
  ids still count requests -/
  nextAttempt : IO.Ref Nat
  /-- planning attempts allowed at once. A ref, not a field, because it is sized at
  boot from the machine (`poolFor`) once the parent's resident size is known, which
  is only after the store has loaded. `--plan-pool N` sets it before boot instead. -/
  pool : IO.Ref Nat
  /-- planning attempts started and not yet finished, for `pool` -/
  running : Std.Mutex Nat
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
  /-- reads being computed: id ↦ when they started (monotonic ms) -/
  reading : IO.Ref (Std.HashMap Nat Nat)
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

/-- The refusal for a request stopped at a cap: a landing "was not landed"; any
other request (a refresh, `conflicts`, `workspace new`) is named, since an agent
that asked for a list should not read that a landing failed (C31-G2). -/
def capRefusal (req : Req) (what : String) : String :=
  match req with
  | .agent (.land ..) _ | .agent (.resolve ..) _ =>
    s!"the landing exceeded the server's {what} cap; it was not landed\n"
  | .agent c _ => s!"this request (mochi {(cmdKind c).replace "-" " "}) exceeded the server's {what} cap; nothing was written\n"
  | r => s!"this request ({reqKind r}) exceeded the server's {what} cap; nothing was written\n"

/-- The engine path of a request before the worker says otherwise (C27-G): the worker
sets `hot` or `history` for a landing, refresh or resolve from the gate (`gateOn`), and
`bytes` or `merge` for `workspace new`. -/
def reqPath : Req → String
  | _ => "-"

def beginReq (d : Daemon) (kind : String) (capped : Bool) (ws : String := "")
    (since : Option Nat := none) : IO Nat := do
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  let rss := (← residentBytes).getD 0
  -- `since` is when the request actually started, for a line written at the end
  -- of one that was refused: without it a refusal reads `ms=0`, and the time it
  -- really took -- a head that used the whole head deadline, a body that stalled
  -- for the idle bound -- is exactly what we wanted to see.
  let t0 ← match since with | some t => pure t | none => IO.monoMsNow
  d.active.modify fun m =>
    let m := m.insert id ⟨kind, t0, rss, rss, 1, capped, ws⟩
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
  logD s!"request id={id} kind={r.kind} ws={r.ws} ms={(← IO.monoMsNow) - r.t0} rss_start_mb={mb r.rss0} peak_mb={mb peak} grow_mb={mb (peak - r.rss0)} concurrent={r.concurrent} path={path}{phase} outcome={outcome}"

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
landing) it is made while loading the snapshot's store again if `replay`
(`loadRows_eq`), otherwise there is none. -/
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
  -- The cheap loader: it reads each landing's flag rows from the ancestors the
  -- replay has already built instead of folding the store order once per
  -- landing (C27-R-loadedboot-998, where that fold is about 52 ms a landing on
  -- a 16,894-change store). `loadRowsAncB_eq_hash` gives `loadRowsHashB`'s rows
  -- from a certified state, and this is past `gateOn`, whose `hotGate` is
  -- `ordOK st && ...`; the remaining facts come from the state's invariant the
  -- same way `basisTab`'s premises do.
  let load := fun (_ : Unit) => match Mochi.Impl.Agent.loadRowsAncB S.bytes S.l with
    | .ok (_, rows) => (rows, "loaded")
    | .error _ => (bootRows (Mochi.Impl.Agent.storeOf st) M, "replayed")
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
      return some (.error "memory")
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
    return some (.error "memory")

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
      return some (.error "memory")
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
    return some (.error "memory")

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
      return some (.error "memory")
  | 1 => return some (.error "time")
  | 3 => return none
  | 5 => return some (.error "memory")
  | _ =>
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "memory")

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
      return some (.error "memory")
  | 1 => return some (.error "time")
  | 3 => return none
  | 5 => return some (.error "memory")
  | _ =>
    logD "the planning child ended without a usable plan: a crash, a non-zero exit (the plan threw) or a short write; refused (NOT the memory cap, C27-R-childcap)"
    return some (.error "memory")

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

/-- Take a slot of the planning pool, waiting for one. -/
partial def poolTake (d : Daemon) : IO Unit := do
  let cap ← d.pool.get
  let got ← d.running.atomically (m := IO) (β := Bool) do
    let n ← get
    if n < cap then set (n + 1); pure true else pure false
  if got then return
  IO.sleep 5
  poolTake d

def poolDrop (d : Daemon) : IO Unit :=
  d.running.atomically (m := IO) (β := Unit) (modify fun n => n - 1)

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

/-- One planning attempt for `job` on bundle `P`: exactly the value the serial
worker computed, from the same planner family (`d.plan`) and the same three inputs
(`rows`, `kept`, `tab`) it read from the refs — here read out of the pinned bundle
instead. It performs **no** server action, append, event write or reply: planning
only, so running it before its turn cannot be observed. -/
def attemptOn (d : Daemon) (P : Pub) (job : Job) : IO Cand := do
  -- `workspace new` on a single head: its reply as bytes from the head texts
  -- (`wsNewOnB_eq`: no batch, and the server messages and bytes of `planOn`'s plan
  -- on the snapshot it stands for). With no batch the machine would deliver that
  -- plan on the same snapshot and wait again (`dNextB`, batch `none`), so the lane
  -- answers it without the machine.
  if let .agent (.wsNew ..) _ := job.req then
    if let some (srv, bytes) := wsNewOnBT job.now job.rt job.reqB.toReq P.S then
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
  let r ← if d.child then
      -- C27-D-overcap: planned in a child, so a plan past a cap ends the child alone
      match ← planInMemoBytes d memo ctx (fun _ =>
          d.planMemoBytes.val memo rows P.kept P.tab job.now req P.S ctx) with
      | some (.ok (p, m)) =>
        job.memo.set (if d.keepMemo then m else Mochi.Remote.ReplanViews.empty)
        pure (Cand.plan P.gen req p)
      | some (.error what) => pure (Cand.capped what)
      | none => pure Cand.unplanned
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
  logD s!"attempt kind={reqKind job.req} ws={reqWs job.req} gen={P.gen} gate_ms={a1 - a0} rows_ms={a2 - a1} prep_ms={a3 - a2} plan_ms={a4 - a3} branch={branch} memo_in={memo.old.align.length} memo_out={memoOut.old.align.length} memo_common_keys={memoHits} tree_keys_in={memo.old.trees.length} tree_keys_out={memoOut.old.trees.length} tree_common_keys={treeCommon} view_keys_in={memo.views.length} view_keys_out={memoOut.views.length} view_common_keys={viewCommon} where={if d.child then "child" else "process"}"
  return r

/-- `attemptOn` with its row in `d.attempts`, so the watchdog's time and memory caps
apply to it, and (unless it is the head ticket's retry, which must run) a slot of
the planning pool. Returns the candidate and how long the attempt took. -/
def attemptIn (d : Daemon) (P : Pub) (job : Job) (usePool : Bool) : IO (Cand × Nat) := do
  if usePool then poolTake d
  let aid ← d.nextAttempt.modifyGet fun n => (n, n + 1)
  let t0 ← IO.monoMsNow
  d.attempts.modify (·.insert aid (t0, ← residentBytes, job, d.child))
  let c ← try
      attemptOn d P job
    finally
      d.attempts.modify (·.erase aid)
      if usePool then poolDrop d
  return (c, (← IO.monoMsNow) - t0)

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
  let aid ← d.nextAttempt.modifyGet fun n => (n, n + 1)
  let t0 ← IO.monoMsNow
  d.attempts.modify (·.insert aid (t0, ← residentBytes, job, false))
  -- `workspace new` on a single head is still answered from the head texts without
  -- the machine (`wsNewOnB_eq`), as it was before the lane
  if let .agent (.wsNew ..) _ := job.req then
    if let some S ← d.snap.get then
      if let some (srv, bytes) := wsNewOnBT job.now job.rt job.reqB.toReq S then
        job.path.set "bytes"
        discard <| performAll srv
        job.answer.resolve bytes
        d.attempts.modify (·.erase aid)
        return .answered
  -- `conflicts`, `resolve` and refresh read the snapshot's flags table (`planOnGI_itemsC`)
  let rows ← if usesRows job.req then
      match ← d.snap.get with
      | some S => rowsFor d S true
      | none => pure none
    else pure none
  let planner := d.plan rows (← d.kept.get) (← d.tab.get)
  -- the continuation of the machine under *this* planner, not the rows-free one the
  -- loop matched on
  let k := match dNextT planner s with
    | .wait k' => k'
    | _ => k
  let req := match ← d.snap.get with
    | some S => prepReq S job.reqB
    | none => job.reqB
  let s' ← IO.wait (Task.spawn (prio := .dedicated) fun _ => k (job.now, req))
  d.attempts.modify (·.erase aid)
  if (← IO.monoMsNow) - t0 > d.L.landHardMs then
    -- planned past the cap (the watchdog stops a plan still running; this one
    -- ended): refuse it, as if it never arrived; nothing was written
    job.answer.resolve (renderB job.rt (.fail (capRefusal job.req "time")))
    return .answered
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
  let (act, rows) := if d.prov then Mochi.Remote.dNextRows (d.plan none none none) s
    else (dNextT (d.plan none none none) s, none)
  installBootRows d rows
  match act with
  | .call x k => worker d (k (← sys x)) cur pend
  | .emit _ k => worker d k cur pend
  | .recv _ k => worker d k cur pend
  | .wait k =>
    -- C27-R-writelane: FIFO, unless the head is still planning and a later
    -- candidate appends nothing (`nextJob`).
    let some (job, pend) ← nextJob d pend | return
    -- Check at commit, even when speculation planned two creations on the same
    -- generation. The earlier checkout's audit event reserves its name.
    if let .agent cmd _ := job.req then
      if let some acts ← Mochi.Shell.WsNewGuard.check job.adoptWorkspace cmd then
        job.answer.resolve (renderB job.rt (.acts acts))
        return ← worker d s none pend
    -- its FIFO turn: what it spent queued is everything up to here
    let turn ← IO.monoMsNow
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
          -- the retry plans on the bundle the machine agrees with. Nothing can move
          -- it meanwhile: the commit lane is `d.pub`'s only writer and it is here.
          | some P, true => attemptIn d P job false
          -- no bundle, or one that does not describe this state: the serial path
          | _, _ => pure (Cand.unplanned, 0)
    let tookMs := if fresh then planMs else replanMs
    -- `replanned=1` means there *was* a plan and the bundle had moved under it, so
    -- the speculation went to waste. `cand=` says what the attempt actually gave,
    -- so "no candidate at all" and "a candidate the cap ended" do not both read as
    -- a wasted replan.
    let had := cand0.gen?.isSome
    job.phase.set s!" queue_ms={turn - job.adm} plan_ms={planMs} wait_ms={waitMs} replan_ms={replanMs} replanned={if fresh || !had then 0 else 1} cand={cand0.name}"
    match cand with
    | .capped what =>
      logD s!"a request ({reqKind job.req}) exceeded the {what} cap while being planned (in a child); refused, nothing of it was written"
      job.answer.resolve (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)\n")))
      worker d s none pend
    | .ws _ srv bytes =>
      -- the `workspace new` reply the machine would deliver on this same snapshot
      -- before waiting again (`wsNewOnB_eq`): its server messages, then its bytes
      discard <| performAll srv
      job.answer.resolve bytes
      worker d s none pend
    | .plan _ req p =>
      if tookMs > d.L.landHardMs then
        -- planned past the cap (the watchdog stops a plan still running; this one
        -- ended): refuse it, as if it never arrived; nothing was written
        job.answer.resolve (renderB job.rt (.fail (capRefusal job.req "time")))
        worker d s none pend
      else match stepWith s job.now req p with
        | some s' => worker d s' (some job) pend
        | none =>
          -- the machine was not waiting for this plan after all (`waitStep_const`
          -- says it is, given the snapshot test above, so this is a guard): plan it
          -- on the lane instead, exactly as before this change
          match ← planHere d s k job with
          | .step s' => worker d s' (some job) pend
          | .answered => worker d s none pend
    | .unplanned =>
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
    if let some j := cur then j.answer.resolve (renderB j.rt (← repairReply d j p))
    worker d k none pend
  | .refuse r k =>
    if let some j := cur then j.answer.resolve (renderB j.rt r)
    worker d k none pend
  | .done r =>
    if let some j := cur then j.answer.resolve (renderB j.rt (r.getD stopResp))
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

/-- Receive up to `n` bytes, or `none` at the deadline (monotonic ms). -/
def recvBy (c : TCP.Socket.Client) (n : Nat) (deadline : Nat) : IO (Option ByteArray) := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return none
  let sl ← (Selector.sleep (.ofNat (deadline - now))).block
  let r ← (Selectable.one #[.case (c.recvSelector n.toUInt64) (fun r => pure r),
    .case sl (fun _ => pure none)]).block
  return r

def sendClose (c : TCP.Socket.Client) (b : Bytes) : IO Unit := do
  try (c.send b.toByteArray).block; (c.shutdown).block catch _ => pure ()

/-- Read a body of `len` bytes, allowing `idleMs` between chunks and `hard` for
the whole thing. The pause, not a rate, is what decides it has stopped coming,
so a client that keeps making progress is never refused for being slow; `hard`
is only a backstop against a trickle holding a slot. Says which of the two
failures happened, because they are not the same answer
(`Remote.bodyRefusal`, C27-R-resolve-read-400). -/
partial def readBodyIdle (c : TCP.Socket.Client) (len idleMs hard : Nat) (acc : ByteArray) :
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
def sendCloseB (c : TCP.Socket.Client) (b : ByteArray) : IO Unit := do
  try (c.send b).block; (c.shutdown).block catch _ => pure ()

/-- Send a checkpoint stream frame by frame: the head with the total the frames come to,
then each frame built, sent and dropped. Neither the daemon nor the client holds the whole
reply -- `streamOn` folds it into one array and cost the daemon about a gigabyte a request.
The bytes are `streamOn`'s (`CkptClone.streamOn_toList`, `payloadsOn_texts`,
`responseB_split`, `streamOn_size`, `frame_size`); the header is built without the text
table (`CkptClone.hdrFast_eq`). -/
def sendCkptStream (c : TCP.Socket.Client) (st : Mochi.Impl.Fast.FState)
    (p : CkptClone.Parts) : IO Unit := do
  let e := ByteArray.emptyWithCapacity 0
  let n := CkptClone.textChunk
  let hs := CkptClone.toOpt p.hashes
  let frame (b : ByteArray) : ByteArray := Mochi.Impl.BCodec.barr.enc b e
  let head := frame (CkptClone.hdrB.enc (CkptClone.hdrFast st hs n) e)
  let tree := frame (CkptClone.treeB.enc (st.head.get Mochi.Impl.treePath).treeOps.toList e)
  let docs := frame (CkptClone.docsB.enc p.docs e)
  let keys := CkptClone.chunk n st.texts.keys
  -- the live files' paths, last, so the client writes files without decoding the tree
  -- (`CkptClone.filesFromPaths_eq`); the tree frame is still sent, and kept on disk
  let files := frame (CkptClone.filesB.enc (CkptClone.filesOf st) e)
  -- the total, so the head can carry Content-Length: each text frame is built, measured
  -- and dropped, which costs the encoding twice and one frame of memory
  let mut total := head.size + tree.size + docs.size + files.size
  for ks in keys do
    total := total + (frame (CkptClone.chunkB.enc (CkptClone.textsFrame st ks) e)).size
  try
    (c.send (CkptClone.responseHeadB 200 "application/octet-stream" total)).block
    (c.send head).block
    (c.send tree).block
    (c.send docs).block
    for ks in keys do
      (c.send (frame (CkptClone.chunkB.enc (CkptClone.textsFrame st ks) e))).block
    (c.send files).block
    (c.shutdown).block
  catch _ => pure ()

def busy (m : String) : Bytes :=
  Http.response 503 "text/plain" m.toUTF8.toList

/-- Journal a refused request in the same shape as an answered one, with its
status and reason, and answer it (`headReason`, C27-R-refusal-journal). -/
def journalRefusal (d : Daemon) (kind target reason : String) (code : Nat)
    (since : Option Nat := none) (ws : String := "") : IO Unit := do
  let id ← beginReq d kind false ws since
  endReq d id target "refused" s!" status={code} reason={reason}"

def refuse (d : Daemon) (c : TCP.Socket.Client) (kind target reason : String) (code : Nat)
    (msg : String) (since : Option Nat := none) (ws : String := "") : IO Unit := do
  journalRefusal d kind target reason code since ws
  sendClose c (Http.response code "text/plain" msg.toUTF8.toList)

/-- `refuse` for the 503s: the daemon is up but cannot take this request. -/
def refuseBusy (d : Daemon) (c : TCP.Socket.Client) (kind target reason msg : String)
    (since : Option Nat := none) (ws : String := "") : IO Unit := do
  let id ← beginReq d kind false ws since
  endReq d id target "refused" s!" status=503 reason={reason}"
  sendClose c (busy msg)

/-- Read a body, and if it cannot be read answer the refusal that says which of
the two happened (`Remote.bodyRefusal`): a 408 for a stall, which may be sent
again, a 400 for a body that ended early, which may not. -/
def readBodyOr (d : Daemon) (c : TCP.Socket.Client) (target : String)
    (len idleMs hard : Nat) (acc : ByteArray) (since : Nat) : IO (Option ByteArray) := do
  match ← readBodyIdle c len idleMs hard acc with
  | .ok b => return some b
  | .error bad =>
    let (code, msg) := Mochi.Remote.bodyRefusal bad
    refuse d c "http" target (match bad with | .stalled .. => "body-stalled" | .short .. => "short-body")
      code msg (since := since)
    return none

/-- Read a head (up to the head limit, by its deadline): the head's length and the bytes read. -/
partial def readHeadBy (L : Limits) (c : TCP.Socket.Client) (deadline : Nat) (acc : ByteArray) :
    IO (Option (Nat × ByteArray)) := do
  if let some n := Http.headEnd acc.toList then return some (n, acc)
  if acc.size > L.headBytes then return none
  let some chunk ← recvBy c 16384 deadline | return none
  if chunk.isEmpty then return none
  readHeadBy L c deadline (acc ++ chunk)

partial def readBodyBy (c : TCP.Socket.Client) (len deadline : Nat) (acc : ByteArray) : IO (Option ByteArray) := do
  if acc.size ≥ len then return some (acc.extract 0 len)
  let some chunk ← recvBy c (min (len - acc.size) 1048576) deadline | return none
  if chunk.isEmpty then return none
  readBodyBy c len deadline (acc ++ chunk)


/-- Compute a read's reply on its own task; answer `503` at the soft deadline
(the slot is held until the computation ends). -/
def serveRead (d : Daemon) (c : TCP.Socket.Client) (rt : Http.Route) (req : Req) : IO Unit := do
  let some S ← d.snap.get | sendClose c (busy "the store is not loaded yet\n"); return
  let now ← wallMs
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  d.reading.modify (·.insert id (← IO.monoMsNow))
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
  | none => sendClose c (busy "the read took too long\n")
  -- the slot and the hard cap last until the computation ends
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase id)) t
  discard <| IO.wait t

/-- The additive CLI replies use the same read slots, deadlines and snapshot
pinning as other forge reads. Only the output representation differs. -/
abbrev CliPaths := IO.Ref (Option (Nat × Option (List (Nat × List String))))

/-- Versioned complete CLI log routes; the forge's folded list is not a fallback. -/
def cliLogTarget (h : Http.Head) : Option (Bool × Nat) :=
  if h.method != "GET" then none else
  match Mochi.Impl.Cli.splitPath ((h.target.splitOn "?").headD "") with
  | ["api", "cli", "log-json"] => some (true, 0)
  | ["api", "cli", "log-all", n] => n.toNat?.map (false, ·)
  | _ => none

/-- Socket activation recognizes exactly the same complete-log routes. -/
theorem cliLogTarget_eq : @cliLogTarget = @CliGet.logTarget := rfl

def serveCliRead (d : Daemon) (paths : CliPaths) (c : TCP.Socket.Client) (target : CliRead.Target)
    (logJson : Bool := false) : IO Unit := do
  let some P ← d.pub.get | sendClose c (busy "the store is not loaded yet\n"); return
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  d.reading.modify (·.insert id (← IO.monoMsNow))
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
  | none => sendClose c (busy "the read took too long\n")
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase id)) t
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
def serveStatusRefs (d : Daemon) (c : TCP.Socket.Client) (body : ByteArray)
    (basis : Option Nat := none) (diffBasis : Bool := false) : IO Unit := do
  let some P ← d.pub.get | sendClose c (busy "the store is not loaded yet\n"); return
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  d.reading.modify (·.insert id (← IO.monoMsNow))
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
  | none => sendClose c (busy "the read took too long\n")
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase id)) t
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

/-- Answer a read-only request off the commit lane, from the bundle published when it
was admitted. Returns false when it could not be answered that way, and the caller
then gives it a ticket as before: no bundle yet, no child to plan in, or — the check
worth having — a plan that writes after all. The kind says it writes nothing and
`ReadLane.ReadOnly` is what licenses skipping the order, so the plan is tested before
it is acted on rather than trusted; a misclassification costs a slow request its
place in the queue, never a lost write. It takes a pool slot and a row in
`d.attempts`, so the caps apply to it exactly as to a ticketed plan. -/
def readOnly (d : Daemon) (c : TCP.Socket.Client) (job : Job) : IO Bool := do
  let some P ← d.pub.get | return false
  let (cv, ms) ← attemptIn d P job true
  match cv with
  | .plan _ _ p =>
    if p.batch.isNone && p.server.isEmpty then
      job.phase.set s!" read_ms={ms} lane=read"
      sendCloseB c (renderB job.rt p.reply)
      return true
    else
      logD s!"a request ({reqKind job.req}) was taken for read-only but its plan writes; it takes the commit lane instead"
      return false
  | .capped what =>
    logD s!"a request ({reqKind job.req}) exceeded the {what} cap while being planned (in a child); refused, nothing of it was written"
    job.phase.set s!" read_ms={ms} lane=read"
    sendCloseB c (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)\n")))
    return true
  | _ => return false

/-- One connection. -/
def handle (d : Daemon) (paths : CliPaths) (c : TCP.Socket.Client) : IO Unit := do
  let L := d.L
  let t0 ← IO.monoMsNow
  let some (n, acc) ← readHeadBy L c (t0 + L.headMs) ByteArray.empty
    | refuse d c "http" "-" "slow-head" 400 "bad or slow request head\n" (since := t0)
  let some h := Http.parseHead (acc.extract 0 n).toList
    | refuse d c "http" "-" "bad-head" 400 "bad request\n" (since := t0)
  -- Compact status retains the original agent authentication and body cap,
  -- then takes a read slot: its proved plan has no batch or server actions.
  let compact := h.method == "POST" && h.target == "/api/cli/status"
  match checkHead L d.tok (if compact then { h with target := "/api/v1" } else h) with
  | .error (code, m) => refuse d c "http" h.target (headReason code) code m (since := t0)
  | .ok cls =>
    let cls := if compact then Class.read else cls
    let ran ← withSlot d cls do
      let t1 ← IO.monoMsNow
      let hard := t1 + L.bodyGraceMs + h.contentLength * 1000 / L.bodyRate
      let some body ← readBodyOr d c h.target h.contentLength L.bodyIdleMs hard
          (acc.extract n acc.size) t0
        | pure ()                       -- readBodyOr has answered and journalled it
      let receivedAt ← IO.monoMsNow
      let basis := if h.method == "GET" then
          match Mochi.Impl.Cli.splitPath h.target with
          | ["api", "cli", "basis", n] => n.toNat?
          | ["api", "cli", "diff-basis", n] => n.toNat?
          | _ => none
        else none
      if compact || basis.isSome then
        let rid ← beginReq d "status" true
        serveStatusRefs d c body basis (WorkspaceDiff.target h.method h.target).isSome
        endReq d rid "compact-status" "answered"
        return
      let logRequest := cliLogTarget h
      let logJson := (logRequest.map (·.1)).getD false
      if let some target := (logRequest.map (fun p => CliRead.Target.log p.2)).or (CliRead.parse h) then
        let rid ← beginReq d "cli" true
        serveCliRead d paths c target logJson
        endReq d rid "cli-read" "answered"
        return
      if HeadCk.isCkStream h then
        -- a head clone, as a stream of files (`HeadCk.streamFiles_eq`)
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "headck" true
        let fl ← flatFor d S
        sendCloseB c (HeadCk.ckStreamReplyB S.hollow fl)
        endReq d rid "/api/headck?stream" "answered"
        return
      if HistoriesPR.isGet h then
        -- every live path's full history (`HistoriesPR.text_eq`: `Views.historiesP`), from the index
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "historiesP" true
        sendCloseB c (HistoriesPR.reply S.st (← rixFor d S))
        endReq d rid "/api/forge/histories-path" "answered"
        return
      if let some (cid, f, fr, to) := FileAtR.parse h then
        -- a file's lines at a change, for the viewer's expand context (`FileAtR.reply_ok`:
        -- `Forge.Site.fileAtJ`, from the grouped writers of that one file)
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "fileat" true
        sendCloseB c (FileAtR.reply S.st (← bixgFor d S) cid f fr to)
        endReq d rid "/api/forge/file-at" "answered"
        return
      if HeadCk.isCkGet h then
        -- a head clone: main's checkpoint, from the flattened lines (`HeadCk.ckBody_ok`)
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "headck" true
        let fl ← flatFor d S
        sendCloseB c (HeadCk.ckReplyB S.hollow fl)
        endReq d rid "/api/headck" "answered"
        return
      if CkptClone.isCkptStream h then
        -- a checkpoint clone as frames: the client holds one frame rather than the whole
        -- body (`CkptClone.ckptBOfParts_observes`: what it rebuilds is this state's
        -- checkpoint; `hdr_commits`: the commitment is checkable from the first frame).
        -- Checked before the single-body route, whose target match also accepts `?stream`.
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "ckptstream" true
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
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "ckpt" true
        sendCloseB c (CkptClone.ckptReplyB S.st (← ckptFor d S))
        endReq d rid "/api/ckpt" "answered"
        return
      if CkptClone.isCkptLog h then
        -- the store's log, for `mochi fetch-history` (`CkptClone.logReplyB_body`): with the
        -- objects it fetched by id, that is the two files a store is.
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "ckptlog" true
        sendCloseB c (CkptClone.logReplyB S.l)
        endReq d rid "/api/ckpt/log" "answered"
        return
      if let some i := CkptClone.parseObj h then
        -- one change's object by id: a checkpoint client's fetch oracle, serving exactly
        -- the bytes the checkpoint commits to (`CkptClone.objBody_bytes`), so a fetch over
        -- this route satisfies `FetchAgrees` (`served_fetch_agrees`) and hence answers every
        -- query as this daemon does (`ckpt_observes`).
        let some S ← d.snap.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
        let rid ← beginReq d "ckptobj" true
        sendCloseB c (CkptClone.objReplyB S.st i)
        endReq d rid "/api/ckpt/obj" "answered"
        return
      -- the body is decoded in place (`IntakeB.reqOfB_eq`: `Http.reqOf (Http.route h body)`'s
      -- request); the route keeps the body's version byte, all a reply reads (`renderB_take`)
      let rt := routeB h body
      match reqOfB h body with
      | none =>
        -- a `.now` route answers its own status: the usage line (200), or an
        -- unknown query (404). The refusals among them get a line too.
        if let .now code _ _ := rt then
          if code ≥ 300 then journalRefusal d "http" h.target "unknown-route" code (since := t0)
        sendClose c (Http.render rt (.fail ""))
      | some (.error m) => sendClose c (Http.render rt (.fail m))
      | some (.ok reqB) =>
        let decodedAt ← IO.monoMsNow
        if let .agent (.status ..) inp := reqB then
          logD s!"status ingress bytes={body.size} files={inp.files.length} body_ms={receivedAt-t1} decode_ms={decodedAt-receivedAt}"
        -- Inspect the supplied bytes before queueing land or resolve. In particular,
        -- this also applies with absent/stale elaborated facts and to dead tactics.
        if let some reply := Mochi.Remote.TextGate.refusalB reqB then
          sendClose c (Http.render rt reply)
          return
        let req := reqB.light
        match cls, reqB with
        | .land, .agent .. =>
          let rid ← beginReq d (reqKind req) false (reqWs req)
          let p ← IO.Promise.new
          let pathRef ← IO.mkRef (reqPath req)
          let cand : IO.Promise Cand ← IO.Promise.new
          let planMs ← IO.mkRef (0 : Nat)
          let phase ← IO.mkRef ""
          let memo ← IO.mkRef Mochi.Remote.ReplanViews.empty
          let job : Job := ⟨← wallMs, req, reqB, rt, ← IO.monoMsNow, p, pathRef, cand, planMs, phase, memo,
            Mochi.Impl.Agent.WsNewGuard.adoptsTarget h.target⟩
          -- C27-R-readlane: a request that writes nothing commutes with the commit
          -- order (`ReadLane.readOnly_outside_commit`), so it is answered from the
          -- bundle it pinned and never takes a ticket. This is what stops a
          -- ten-minute `conflicts` holding up the landings behind it, which is what
          -- production did between 04:05 and 04:16 on 2026-12-13.
          let answered ← if readOnlyCmd req then readOnly d c job else pure false
          unless answered do
            -- C27-R-planlane: admission fixes the ticket (the channel's order) and the
            -- request's `now`; the plan is computed here and now, on the bundle
            -- published at this moment, while the tickets before it are committing.
            discard <| IO.asTask (prio := .dedicated) do
              -- the lane waits on `cand`, so it must be resolved on every path: an
              -- attempt that throws leaves the request to the lane's own serial path
              try
                match ← d.pub.get with
                | some P =>
                  let (cv, ms) ← attemptIn d P job true
                  planMs.set ms
                  cand.resolve cv
                | none => cand.resolve .unplanned
              catch e =>
                logD s!"a planning attempt ({reqKind job.req}) failed ({e}); it is planned on the commit lane instead"
                cand.resolve .unplanned
            let _ ← d.jobs.send job
            sendCloseB c (← IO.wait p.result!)
          endReq d rid (← pathRef.get) "answered" (← phase.get)
        | _, _ =>
          let rid ← beginReq d (reqKind req) true (reqWs req)
          serveRead d c rt reqB.toReq
          endReq d rid (reqPath req) "answered"
    if !ran then
      refuseBusy d c "http" h.target (if cls == .land then "land-queue-full" else "read-slots-full")
        (if cls == .land then "too many landings queued; retry\n" else "busy; retry\n")
        (since := t0)

/-- Enforce the caps the shell alone can: a landing planned too long or
growing memory too far, or a read running past its hard cap, stops the daemon. -/
partial def watchdog (d : Daemon) : IO Unit := do
  IO.sleep 100
  let now ← IO.monoMsNow
  -- C27-R-planlane: every planning attempt running now, not just one. An attempt in
  -- a child has its own caps (`planIn`): the daemon is not stopped for it.
  for (_, (t0, rss0, job, inChild)) in ← d.attempts.get do
    unless inChild do
      let rss ← residentBytes
      let over := match rss0, rss with
        | some a, some b => b > a + d.L.landMemBytes
        | _, _ => false
      if now - t0 > d.L.landHardMs || over then
        job.answer.resolve (renderB job.rt (.fail (capRefusal job.req (if over then "memory" else "time"))))
        logD s!"a request ({reqKind job.req}) exceeded the {if over then "memory" else "time"} cap while being planned; exiting (nothing of it was written)"
        IO.sleep 500
        IO.Process.exit 75
  -- C27: each request's peak, and the memory cap over a whole read
  if let some rss ← residentBytes then
    d.active.modify fun m => m.fold (fun acc k r => acc.insert k { r with peak := max r.peak rss }) m
    -- a landing past its plan may be writing its batch: never exit then
    let writing := (← d.attempts.get).isEmpty && (← d.active.get).fold (fun b _ r => b || !r.capped) false
    for (id, r) in ← d.active.get do
      if r.capped && !writing && rss > r.rss0 + d.L.landMemBytes then
        logD s!"request id={id} kind={r.kind} grew resident memory by {mb (rss - r.rss0)} MB, past the {mb d.L.landMemBytes} MB cap; exiting (a read writes nothing)"
        IO.sleep 300
        IO.Process.exit 75
  for (_, t0) in ← d.reading.get do
    if now - t0 > d.L.readHardMs then
      logD "a read exceeded the hard time cap; exiting"
      IO.Process.exit 75
  watchdog d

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
    landMemBytes := ((flagNat args "--land-mem-mb").map (· * 1024 * 1024)).getD L.landMemBytes }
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

partial def acceptLoop (d : Daemon) (paths : CliPaths) (srv : TCP.Socket.Server) : IO Unit := do
  let c ← (srv.accept).block
  let ok ← d.load.atomically (m := IO) (β := Bool) do
    match admitConn d.L (← get) with
    | some ld => set ld; pure true
    | none => pure false
  if ok then
    discard <| IO.asTask (prio := .dedicated) do
      try handle d paths c catch e => logD s!"connection: {e}"
      d.load.atomically (m := IO) (β := Unit) (modify fun ld => { ld with conns := ld.conns - 1 })
  else
    discard <| IO.asTask (prio := .dedicated) (sendClose c (busy "too many connections; retry\n"))
  acceptLoop d paths srv

/-- Read the clean-boot files as arrays while the store lock is held. The
pure continuation is the old one (`fastBootArrays_follows`); all failures and
recovery cases resume the unchanged protocol machine. -/
def bootArraysFromFiles : IO (Option DStateT) := do
  try
    let ob ← IO.FS.readBinFile objFile
    let lb ← IO.FS.readBinFile logFile
    let dirty ← sys (.read Mochi.Crash.dirtyF)
    let initial := Mochi.Remote.fastBootArrays ob lb dirty
    logD (if initial.isSome then "boot: clean arrays" else "boot: protocol recovery")
    return initial
  catch _ =>
    logD "boot: protocol recovery"
    return none

/-- How many landings a boot will certify flag rows for. Above this the boot
takes the plain loader and the flags table is built on first use, as it was
before the rows were shared. The two loaders reach the SAME state --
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
      logD s!"boot rows: not certified at boot: {n} landings above --boot-rows-max {maxLandings}; the flags table is built on first use; wall_ms={(← IO.monoMsNow)-t0}"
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

def serve (args : List String) : IO UInt32 := do
  logD "boot cache locator/index: disabled (loaded mode)"
  logD "boot cache text index: disabled (loaded mode)"
  unless ← (mochiDir : System.FilePath).isDir do logD "no .mochi here"; return 1
  let some lock ← lockStore | logD "the store is locked by another process"; return 1
  let tok ← match tokenFile args with
    | some f => pure (some (← IO.FS.readFile f).trimAscii.toString)
    | none => pure none
  let repairRefusals ← IO.mkRef ({} : Std.HashMap String Nat)
  let load ← Std.Mutex.new ({} : Load)
  let snap ← IO.mkRef (none : Option SnapT)
  let jobs ← Std.CloseableChannel.new (α := Job)
  let attempts ← IO.mkRef ({} : Std.HashMap Nat (Nat × Option Nat × Job × Bool))
  let pub ← IO.mkRef (none : Option Pub)
  let nextGen ← IO.mkRef 0
  let rowsAt ← IO.mkRef (none : Option (Nat × Option (List (ChangeId × List Flag))))
  let rowsM ← Std.Mutex.new ()
  let nextAttempt ← IO.mkRef 0
  let running ← Std.Mutex.new 0
  let reading ← IO.mkRef ({} : Std.HashMap Nat Nat)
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
  let prov := args.contains "--hot"
  let writeLane := !args.contains "--no-write-lane"
  let child := !args.contains "--plan-in-process"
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
    Mochi.Remote.ResolveSides.addB req (Thunk.mk fun _ => S.st)
      (Mochi.Remote.ResolveSeen.loaded req (Thunk.mk fun _ => S.st)
        (Mochi.Remote.ResolveAtomic.guardB req (Mochi.Remote.RepairGate.guardB req S (Mochi.Foot.QueueBytes.plan prov rows kept tab now req S))))
  let planMemo := Mochi.Remote.LandTransport.wrapped prov
  let planMemoBytes := ⟨Mochi.Remote.LandTransport.encode prov,
    Mochi.Remote.LandTransport.encode_eq prov⟩
  let keepMemo := !args.contains "--no-replan-reuse"
  let d : Daemon := { repairRefusals, L := limitsOf args, tok := tok, load, snap, jobs, attempts, child, pub, nextGen, rowsAt, rowsM, nextAttempt, pool, running, plan, planMemo, planMemoBytes, keepMemo, reading, nextId, active, rix, flat, ckpt, ckptWrote, bix, bixg, prov, flags, kept, tab, writeLane }
  let bootStart ← IO.monoMsNow
  let _ ← IO.asTask (prio := .dedicated) do
    let (initial, rows) ← bootRowsFromFiles d.prov (bootRowsMax args)
    installBootRows d rows
    worker d (initial.getD dInitT) none
  -- boot (recovery) runs on the worker; serve once the first snapshot is published
  -- *and* its bundle is installed. `d.snap` is set a little earlier in the same
  -- `.publish` step, before `setTab` and the flags table, so waiting on `d.snap`
  -- alone would admit requests with no bundle to plan on; they would be correct
  -- (the lane plans them itself) but would lose the point of the change.
  while (← d.pub.get).isNone do
    IO.sleep 20
  let bootMs := (← IO.monoMsNow) - bootStart
  -- The store is loaded, so the parent's resident size is known: size the planning
  -- pool from this machine (`poolFor`) unless `--plan-pool` fixed it. Every input is
  -- logged, so the "ready on" line says where the number came from.
  let parentRss := (← residentBytes).getD 0
  let (cpus, cpuSrc) ← cpuCount
  let budget ← memBudget
  let poolWhy ← match fixedPool with
    | some n => pure s!"{max 1 n} (--plan-pool)"
    | none =>
      match budget with
      | some (mem, memSrc) =>
        let n := poolFor cpus mem parentRss
        d.pool.set n
        pure s!"{n} (sized: {cpus} cpus from {cpuSrc}, {mb mem} MB from {memSrc}, parent {mb parentRss} MB, {planMemPct}% of it for planning, {mb planChildBytes} MB per child)"
      | none =>
        -- nothing to size against: one attempt, which is the request's own plan
        pure s!"1 (sized: no memory budget readable, {cpus} cpus from {cpuSrc})"
  -- Size admission only after the effective pool is known. The worker keeps its
  -- original limits: only `lands` differs, which is consumed by the accept loop.
  let d := { d with L := limitsForPool args (← d.pool.get) }
  let _ ← IO.asTask (prio := .dedicated) (watchdog d)
  let srv ← TCP.Socket.Server.mk
  srv.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, (parsePort args).toUInt16⟩)
  srv.listen 1024
  logD s!"ready on 127.0.0.1:{parsePort args} (boot {bootMs} ms; hot paths {if d.prov then "on behind the runtime checkers (--hot)" else "off: provenance not verified"}; planning {if d.child then "in children" else "in process"}, pool {poolWhy}, lands {d.L.lands}, commit serial{if d.writeLane then ", a ready batchless candidate may commit ahead of requests still planning (C27-R-writelane)" else ", strict admission order (--no-write-lane)"})"
  let paths ← IO.mkRef none
  acceptLoop d paths srv
  unlockStore lock
  return 0

/-- `mochid projects check|list|caddy|route FILE [PATH]`: the registry, checked
(`Projects.parse`, `parse_valid`), for the box's scripts (install.sh, the per-project
units, the mirror, the forge site). `route` prints where a request path goes
(`Projects.route`), for tools/remote/projects_test.sh. -/
def projects (args : List String) : IO UInt32 := do
  let err ← IO.getStderr
  let usage := "usage: mochid projects check|list|caddy FILE | projects route FILE PATH\n"
  let file := match args with | _ :: f :: _ => some f | _ => none
  let some f := file | err.putStr usage; return 2
  let ps ← match Projects.parse (← IO.FS.readFile f) with
    | .ok ps => pure ps
    | .error e => do err.putStr s!"mochid projects: {f}: {e}\n"; return 2
  let out ← IO.getStdout
  match args with
  | ["check", _] => out.putStr s!"ok: {ps.length} projects ({", ".intercalate (ps.map (·.name))})\n"
  | ["list", _] =>
    for p in ps do
      out.putStr s!"{p.name} {p.port} {Projects.storeOf p.name} {Projects.mirrorOf p.name} {p.github} {p.branch}\n"
  | ["caddy", _] => out.putStr (Projects.caddy ps)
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
    logD s!"flags table: loaded {M.length} landings ({rows.length} flagged) into {flagsFile} ms={(← IO.monoMsNow) - t0} rss_mb={mb ((← residentBytes).getD 0)}"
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
  snapshot : FootSnapshot
  rows : Option (List (Mochi.ChangeId × List Mochi.Flag))
  /-- Pinned with its reader. Built by buildFlatPrefix; extension preserves
  TabIFor, and advanceFlatRd_eq/ok moves it by the canonical loaded step. -/
  flat : Option Mochi.Impl.Fast.TabI
  saved : Option Mochi.Foot.FlatBootReuse.SavedRows

/-- Once publication is pinned, the bootstrap fallback cannot affect the table
selected by any request or subsequent publication. -/
theorem publishedFlat_ignores_bootstrap (P : FootPublication)
    (bootstrap : Option Mochi.Impl.Fast.TabI) :
    ((some P).map (·.flat)).getD bootstrap = ((some P).map (·.flat)).getD none := rfl

#print axioms publishedFlat_ignores_bootstrap

structure FootRuntime where
  pub : IO.Ref (Option FootPublication)
  /-- Immutable prefix metadata; positive entries remain valid across successful
  extensions (`KeyCache.valid_extend`). Appended IDs use the pinned reader. -/
  keys : Thunk Mochi.Foot.KeyCache
  flat : Option Mochi.Impl.Fast.TabI
  /-- The compact status route's canonical bases, read from the mapped tables
  (`Mochi.Foot.basisRd_eq`). Bounded exactly as the loaded route bounds its own. -/
  bases : IO.Ref (List (Nat × Mochi.Impl.Fast.WorkspaceB))
  saved : IO.Ref (Option Mochi.Foot.FlatBootReuse.SavedRows)
  objectPrefix : Mochi.Shell.FlatBootStamp.Prefix
  raw : Mochi.Disk.Mmap
  bootHead : Option Nat
  paths : Option Mochi.Foot.FlatBootReuse.SavedRows

/-- The same flat-cache producer and writer. Its temporary graphs live in the
existing bounded child; a failed transport takes the original producer. -/
def publishFlatIn (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (R : Mochi.Foot.Rd) :
    IO (Option Mochi.Impl.Fast.TabI) := do
  let old ← f.saved.get
  if (old.map (·.1)) == R.main.back? then return Mochi.Shell.FlatBoot.table old
  let t0 ← IO.monoMsNow
  let compute := fun (_ : Unit) => Mochi.Foot.FlatBootReuse.advance f.keys.get R old
  let result ← if d.child then do
      let (code,bytes) ← planChildRaw (fun _ => Mochi.Foot.FlatPacketRefs.produce f.keys.get R old ())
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

/-- A kept exact-prefix table, or its one new report row. Cold/historical
compatibility remains behind the existing planner caps. -/
def rowsFoot (d : Daemon) (S : FootSnapshot) : IO (Option (List (Mochi.ChangeId × List Mochi.Flag))) := do
  unless d.prov do return none
  let .ok D := S.rd | return none
  let kept ← match ← d.flags.get with
    | some k => pure (some k)
    | none => loadKept S.l
  let some k := kept | return none
  let count := D.reads.main.size
  if k.m == count then
    d.flags.set (some k)
    return some k.rows
  if count == k.m + 1 then
    if let some cid := D.reads.main.back? then
      if let .ok report := Mochi.Foot.ReportFlagsThin.report D.reads cid then
        let rows := k.rows ++ Mochi.Impl.Agent.rowOf cid report.flags
        let next : FlagsKept := ⟨S.l.size,logHash S.l,count,rows⟩
        d.flags.set (some next)
        saveKept next
        return some rows
  return none

inductive FootCandidate where
  | ws (server : List Action) (bytes : ByteArray)
  | plan (req : ReqB) (p : Mochi.Remote.PlanReplyB.Packed)

/-- The existing bounded transport, with a proved native checkout envelope. -/
def wsFootAttempt (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (job : Job) :
    IO (Except String (Option (List Action × ByteArray))) := do
  let saved ← f.saved.get
  let compute := fun (_ : Unit) => match S.rd with
    | .ok D => Mochi.Foot.Direct.wsNewSaved saved f.flat f.keys.get job.now job.rt job.reqB.toReq D.reads
    | .error _ => none
  if d.child then
    let (code,bytes) ← planChildRaw (fun _ => Mochi.Foot.wsEncode (compute ()))
      d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
    match code with
    | 0 => match Mochi.Foot.wsDecode bytes with
      | some result => return .ok result
      | none => return .error "memory"
    | 1 => return .error "time"
    | 3 => return .ok none
    | _ => return .error "memory"
  return .ok (compute ())

/-- A single bounded attempt, using the existing child process transport.
No request is committed here. -/
def planFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (rows : Option (List (Mochi.ChangeId × List Mochi.Flag)))
    (job : Job) : IO (Except String FootCandidate) := do
  let aid ← d.nextAttempt.modifyGet fun n => (n,n+1)
  let t0 ← IO.monoMsNow
  d.attempts.modify (·.insert aid (t0, ← residentBytes, job, d.child))
  try
    if let .agent (.wsNew _ none _) _ := job.reqB then
      match ← wsFootAttempt d f S job with
      | .error e => return .error e
      | .ok (some (server,bytes)) =>
        job.planMs.set ((← IO.monoMsNow)-t0)
        -- C27-S4-P0-reads: the mapped request line carries no phases, so a slow read
        -- cannot be attributed from the journal. Say which path answered and how long.
        logD s!"foot: {reqKind job.req} answered by wsFootAttempt in {(← IO.monoMsNow)-t0} ms"
        if (← IO.monoMsNow)-t0 > d.L.landHardMs then return .error "time"
        return .ok (.ws server bytes)
      | .ok none => pure ()
    let req := prepareFootReq S job.reqB
    -- The publication's valid flat prefix serves land's line reads. Other
    -- commands keep the framed planner. Resolve shares the compact historical
    -- key reader through tree admission; planResolveSharedAdmission_sound identifies the result
    -- with the same guarded machine under the existing cache invariants.
    let plan := fun (_ : Unit) => Mochi.Foot.AttemptMemo.refresh req S fun U =>
      Mochi.Remote.ResolveSidesRd.addB req U.rd
        (Mochi.Remote.ResolveSeen.reads req U.rd
          (Mochi.Remote.ResolveAtomic.guardB req
            (Mochi.Foot.LandTextCache.plan f.flat f.keys.get d.prov rows job.now req U)))
    let found ← if d.child then planReplyIn d plan else pure none
    let result ← match found with
      | some r => pure r
      | none => do
        d.attempts.modify (·.insert aid (t0, ← residentBytes, job, false))
        pure (.ok (Mochi.Remote.PlanReplyB.ofPlan (← IO.wait (Task.spawn (prio := .dedicated) plan))))
    job.planMs.set ((← IO.monoMsNow)-t0)
    -- C27-S4-P0-reads: as above. `planSharedLand` is the land-shaped planner that a
    -- read goes through too, so this says what a status actually spends.
    logD s!"foot: {reqKind job.req} planned by planSharedLand in {(← IO.monoMsNow)-t0} ms (child={d.child})"
    if (← IO.monoMsNow)-t0 > d.L.landHardMs then return .error "time"
    return result.map (FootCandidate.plan req ·)
  finally d.attempts.modify (·.erase aid)

/-- The new snapshot machine uses exactly the old WAL calls and durability
boundaries. A child plan enters via the proved constant-planner step. -/
partial def workerFoot (d : Daemon) (f : FootRuntime) (F : FootOps)
    (s : FootState) (cur : Option Job) : IO Unit := do
  match Mochi.Remote.DaemonReplyB.next F (fun n r S => Mochi.Remote.PlanReplyB.ofPlan (F.plan n r S)) s with
  | .call x k => workerFoot d f F (k (← sys x)) cur
  | .emit _ k => workerFoot d f F k cur
  | .recv _ k => workerFoot d f F k cur
  | .wait _ =>
    let some job ← IO.wait (← d.jobs.recv) | return
    if let .agent cmd _ := job.req then
      if let some acts ← Mochi.Shell.WsNewGuard.check job.adoptWorkspace cmd then
        job.answer.resolve (renderB job.rt (.acts acts))
        return ← workerFoot d f F s none
    let some S := Mochi.Remote.DaemonReplyB.planSnap s | throw (IO.userError "footprint wait has no snapshot")
    let pub ← f.pub.get
    let rows := if usesRows job.req then pub.bind (·.rows) else none
    let current := {f with flat := (pub.map (·.flat)).getD f.flat}
    match ← planFoot d current S rows job with
    | .error what =>
      logD s!"a request ({reqKind job.req}) exceeded the {what} cap while being planned (in a child); refused, nothing of it was written"
      job.answer.resolve (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)\n")))
      workerFoot d f F s none
    | .ok (.ws server bytes) =>
      discard <| performAll server
      job.answer.resolve bytes
      workerFoot d f F s none
    | .ok (.plan req p) =>
      match Mochi.Remote.DaemonReplyB.next F (fun _ _ _ => p) s with
      | .wait k => workerFoot d f F (k (job.now,req)) (some job)
      | _ => throw (IO.userError "footprint machine stopped waiting before its plan")
  | .publish S k =>
    let rows ← rowsFoot d S
    let previous := ((← f.pub.get).map (·.flat)).getD f.flat
    let flat ← match S.rd with
      | .ok D => publishFlatIn d f S D.reads
      | .error _ => pure previous
    let saved ← f.saved.get
    f.pub.set (some ⟨S,rows,flat,saved⟩)
    workerFoot d f F k cur
  | .deliver p S k =>
    discard <| performAll (p.server.map Mochi.Remote.ActionB.toAction)
    let rows ← rowsFoot d S
    let previous := ((← f.pub.get).map (·.flat)).getD f.flat
    let flat ← match S.rd with
      | .ok D => publishFlatIn d f S D.reads
      | .error _ => pure previous
    let saved ← f.saved.get
    f.pub.set (some ⟨S,rows,flat,saved⟩)
    if let some job := cur then
      -- The old repair hook reads only batch presence and moved-refusal text.
      -- The proved shadow keeps those while leaving large payloads packed.
      let note ← repairReply d job ⟨p.batch,[],Mochi.Remote.PlanReplyB.shadow p.reply⟩
      job.answer.resolve (Mochi.Remote.PlanReplyB.render job.rt
        (Mochi.Remote.PlanReplyB.restore p.reply note))
    workerFoot d f F k none
  | .refuse r k =>
    if let some job := cur then job.answer.resolve (renderB job.rt r)
    workerFoot d f F k none
  | .done r =>
    if let some job := cur then job.answer.resolve (renderB job.rt (r.getD stopResp))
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
def wireFoot (d : Daemon) (f : Unit → ByteArray) : IO (Except String ByteArray) := do
  poolTake d
  try
    if d.child then
      let (code,bytes) ← planChildRaw f d.L.landMemBytes.toUInt64
        (min (min d.L.readHardMs d.L.landHardMs) 4000000000).toUInt32
      match code with
      | 0 => return .ok bytes
      | 1 => return .error "time"
      | 3 => pure ()
      | _ => return .error "memory"
    return .ok (← IO.wait (Task.spawn (prio := .dedicated) f))
  finally poolDrop d

/-- The soft deadline answers early; its admission slot lasts until the
bounded computation ends, as in the existing serveRead. -/
def serveFootWire (d : Daemon) (c : TCP.Socket.Client) (f : Unit → ByteArray) : IO Unit := do
  let task ← IO.asTask (prio := .dedicated) do
    match ← wireFoot d f with
    | .ok bytes => pure bytes
    | .error what => pure (busy s!"the read exceeded its {what} cap\n").toByteArray
  let timer ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  let result ← IO.waitAny [task.map some, Task.map (x := timer) (sync := true) (fun _ => none)]
  match result with
  | some (.ok bytes) => sendCloseB c bytes
  | some (.error e) => sendClose c (busy s!"{e}\n")
  | none => sendClose c (busy "the read took too long\n")
  discard <| IO.wait task


/-- PullRanges.reply_eq proves the concatenated sends are the unchanged pull
wire. Iterate only offsets here; constructing the model's whole parts list
would retain every chunk. The mapping is the ready snapshot's immutable base. -/
def sendPullRanges (c : TCP.Socket.Client) (b : Bytes) (m : Mochi.Disk.Mmap)
    (tail records : ByteArray) (n off : Nat) : IO Unit := do
  let objectCount := m.size+tail.size-n
  let logCount := records.size-off
  try
    (c.send (Mochi.Remote.PullRanges.head (replyVersion b) objectCount logCount)).block
    for p in Mochi.Remote.PullRanges.ranges n (m.size-n) do
      (c.send (m.slice p.1 p.2)).block
    let start := n-m.size
    for p in Mochi.Remote.PullRanges.ranges start (tail.size-start) do
      (c.send (tail.extract p.1 (p.1+p.2))).block
    (c.send (Mochi.Remote.PullRanges.logHead logCount)).block
    for p in Mochi.Remote.PullRanges.ranges off (records.size-off) do
      (c.send (records.extract p.1 (p.1+p.2))).block
    (c.shutdown).block
  catch _ => pure ()

/-- Only the exact prefix decision crosses the bounded fork; large successful
pulls are sent from the already-open mapping in fixed-size pieces. The same
pool, soft/hard deadlines, version and prefix refusal are retained. -/
def servePullRangesFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot)
    (c : TCP.Socket.Client) (rt : Http.Route) (n : Nat) (hash log : Bytes) : IO Unit := do
  let .proto b _ := rt | return ← (serveFootWire d c
    (fun _ => PullB.render rt (PullB.answer n hash log S.bytes S.l)))
  let task ← IO.asTask (prio := .dedicated) do
    match ← wireFoot d (Mochi.Remote.PullRanges.check n hash log (Thunk.mk fun _ => S.bytes) S.l) with
    | .error what => pure (Except.error what : Except String Bool)
    | .ok bytes => match Mochi.Impl.BCodec.bool.decode bytes with
      | some yes => pure (.ok yes)
      | none => pure (.error "memory")
  let timer ← (Std.Async.sleep (.ofNat d.L.readSoftMs.toUInt32.toNat)).toIO
  let result ← IO.waitAny [task.map some, Task.map (x := timer) (sync := true) (fun _ => none)]
  match result with
  | some (.ok (.ok true)) => sendPullRanges c b f.raw S.ot S.l n log.length
  | some (.ok (.ok false)) => sendCloseB c (PullB.render rt Mochi.Remote.PullRanges.refusal)
  | some (.ok (.error what)) => sendClose c (busy s!"the read exceeded its {what} cap\n")
  | some (.error e) => sendClose c (busy s!"{e}\n")
  | none => sendClose c (busy "the read took too long\n")
  discard <| IO.wait task


def newFootJob (reqB : ReqB) (rt : Http.Route) (adoptWorkspace : Bool := false) : IO Job := do
  let answer ← IO.Promise.new
  let cand ← IO.Promise.new
  cand.resolve .unplanned
  return ⟨← wallMs, reqB.light, reqB, rt, ← IO.monoMsNow, answer,
    ← IO.mkRef "footprint", cand, ← IO.mkRef 0, ← IO.mkRef "", ← IO.mkRef Mochi.Remote.ReplanViews.empty,
    adoptWorkspace⟩

/-- The compact status route's canonical basis in mapped mode. The loaded
route takes it from the pinned state; this reads exactly the same workspace
from the mapped tables (`Mochi.Foot.basisRd_eq`), so one plan serves both
modes. Bounded the same way the loaded cache is bounded. -/
def statusBasisForFoot (f : FootRuntime) (S : FootSnapshot) (n : Nat) : IO (Option Mochi.Impl.Fast.WorkspaceB) := do
  if let some (_, fs) := (← f.bases.get).find? (·.1 == n) then return some fs
  let .ok D := S.rd | return none
  unless D.reads.main.contains n do return none
  let some fs := Mochi.Foot.SavedBasis.basis f.paths f.flat D.reads n | return none
  let size (w : Mochi.Impl.Fast.WorkspaceB) : Nat := w.foldl (fun z (p,b) =>
    z + b.size + p.foldl (fun z s => z + s.utf8ByteSize + 32) 64) 0
  -- Keep the current basis and one predecessor, sharing unchanged bytes.
  -- BasisSharing.keep_eq proves this is the old bounded cache value.
  let cap := 96 * 1024 * 1024
  if size fs > cap then return none
  f.bases.modify (Mochi.Foot.BasisSharing.keep size cap n fs)
  return some fs


/-- The original cache policy, with only a cold historical producer moved
into the existing bounded fork. BasisPacket.produce_eq preserves its result. -/
def statusBasisInFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (n : Nat) : IO (Option Mochi.Impl.Fast.WorkspaceB) := do
  if let some (_, fs) := (← f.bases.get).find? (·.1 == n) then return some fs
  let .ok D := S.rd | return none
  unless D.reads.main.contains n do return none
  let base := ((← f.bases.get).head?.map Prod.snd).getD []
  let t0 ← IO.monoMsNow
  let direct := match f.paths with
    | some (c,rows) => c == n && !rows.isEmpty
    | none => false
  let packet ← if d.child && !direct then do
      let (code,bytes) ← planChildRaw
        (fun _ => Mochi.Foot.BasisPacket.produceRefs base f.paths f.flat
          (Mochi.Foot.BasisPacket.basisReaderAt f.bootHead f.keys.get D.reads n) n ())
        d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
      pure (if code == 0 then Mochi.Foot.BasisPacket.decodeRefs base bytes else none)
    else pure none
  let result := match packet with
    | some fs => fs
    | none => Mochi.Foot.SavedBasis.basis f.paths f.flat D.reads n
  let some fs := result | return none
  unless direct do logD s!"historical status basis: base={n} child={packet.isSome} wall_ms={(← IO.monoMsNow)-t0}"
  let size (w : Mochi.Impl.Fast.WorkspaceB) : Nat := w.foldl (fun z (p,b) =>
    z + b.size + p.foldl (fun z s => z + s.utf8ByteSize + 32) 64) 0
  -- Keep the current basis and one predecessor, sharing unchanged bytes.
  -- BasisSharing.keep_eq proves this is the old bounded cache value.
  let cap := 96 * 1024 * 1024
  if size fs > cap then return none
  f.bases.modify (Mochi.Foot.BasisSharing.keep size cap n fs)
  return some fs

/-- `statusRefsReply` over mapped reads: the same envelope, the same
`StatusBasis.plan`, the same persistent dictionary. -/
def statusRefsReplyFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot) (body : ByteArray) : IO ByteArray := do
  let some (ws, j, n, k, rs) := StatusRefs.requestB.decode body
    | return responseB 400 "text/plain" "invalid compact status\n".toUTF8
  let some canonical ← statusBasisInFoot d f S n
    | return responseB 409 "text/plain" "status needs the original planner\n".toUTF8
  let old ← if rs.any (·.2.isNone) then statusBasisInFoot d f S k else pure (some [])
  let some old := old | return responseB 409 "text/plain" "reference base unavailable\n".toUTF8
  let some files := StatusRefs.unpack old rs
    | return responseB 409 "text/plain" "reference path unavailable\n".toUTF8
  let p := StatusBasis.plan n canonical j ws files
  let hint := (n, StatusRefs.pack files canonical)
  let hint := if (StatusRefs.encode StatusRefs.hintB hint).size ≤ 1048576 then some hint else none
  return responseB 200 "application/octet-stream"
    (StatusRefs.encode StatusRefs.envelopeB (respForB version p.reply, hint))

/-- The mapped twin of `serveStatusRefs`: the same slot accounting and the same
soft deadline. -/
def serveStatusRefsFoot (d : Daemon) (f : FootRuntime) (S : FootSnapshot)
    (c : TCP.Socket.Client) (body : ByteArray) (basis : Option Nat := none)
    (diffBasis : Bool := false) : IO Unit := do
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  d.reading.modify (·.insert id (← IO.monoMsNow))
  let rT ← IO.asTask (prio := .dedicated) do
    match basis with
    | none => statusRefsReplyFoot d f S body
    | some n =>
      let source : IO (Option Mochi.Impl.Fast.WorkspaceB) := do
        if !diffBasis then return ← statusBasisInFoot d f S n
        let .ok D := S.rd | return none
        unless D.reads.main.contains n do return none
        let base := ((← f.bases.get).head?.map Prod.snd).getD []
        let packet ← if d.child then do
            let (code,bytes) ← planChildRaw (fun _ => Mochi.Foot.BasisPacket.produceAnyRefs base (Mochi.Foot.BasisPacket.basisReaderAt f.bootHead f.keys.get D.reads n) n ())
              d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
            pure (if code == 0 then Mochi.Foot.BasisPacket.decodeRefs base bytes else none)
          else pure none
        return match packet with
          | some fs => fs
          | none => some (Mochi.Foot.RefreshRd.viewFilesAnyB D.reads (some n))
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
  | none => sendClose c (busy "the read took too long\n")
  discard <| IO.mapTask (fun _ => d.reading.modify (·.erase id)) t
  discard <| IO.wait t

/-- HTTP parsing, authorization, admission and text rejection reuse the
production shell's existing functions. -/
def handleFoot (d : Daemon) (f : FootRuntime) (c : TCP.Socket.Client) : IO Unit := do
  let t0 ← IO.monoMsNow
  let some (n,acc) ← readHeadBy d.L c (t0+d.L.headMs) .empty
    | refuse d c "http" "-" "slow-head" 400 "bad or slow request head\n" (since := t0)
  let some h := Http.parseHead (acc.extract 0 n).toList
    | refuse d c "http" "-" "bad-head" 400 "bad request\n" (since := t0)
  -- The compact status route keeps the agent authentication and body cap of its
  -- original target, then takes a read slot, exactly as the loaded shell does.
  let compact := h.method == "POST" && h.target == "/api/cli/status"
  match checkHead d.L d.tok (if compact then { h with target := "/api/v1" } else h) with
  | .error (code,msg) => refuse d c "http" h.target (headReason code) code msg (since := t0)
  | .ok cls =>
    let cls := if compact then Class.read else cls
    let ran ← withSlot d cls do
      let now ← IO.monoMsNow
      let hard := now+d.L.bodyGraceMs+h.contentLength*1000/d.L.bodyRate
      let some body ← readBodyOr d c h.target h.contentLength d.L.bodyIdleMs hard
          (acc.extract n acc.size) t0
        | pure ()                       -- readBodyOr has answered and journalled it
      let some P ← f.pub.get | refuseBusy d c "http" h.target "store-not-loaded" "the store is not loaded yet\n" (since := t0)
      let basis := if h.method == "GET" then
          match Mochi.Impl.Cli.splitPath h.target with
          | ["api", "cli", "basis", n] => n.toNat?
          | ["api", "cli", "diff-basis", n] => n.toNat?
          | _ => none
        else none
      if compact || basis.isSome then
        let rid ← beginReq d "status" true
        serveStatusRefsFoot d {f with flat := P.flat,paths := P.saved} P.snapshot c body basis (WorkspaceDiff.target h.method h.target).isSome
        endReq d rid "compact-status" "answered"
        return
      let logRequest := cliLogTarget h
      let logJson := (logRequest.map (·.1)).getD false
      if let some target := (logRequest.map (fun p => CliRead.Target.log p.2)).or (CliRead.parse h) then
        if let .ok D := P.snapshot.rd then
          -- Change details retain their existing forge compatibility route.
          -- The supported targets are rendered only inside the bounded read.
          let supported := match target with | .change _ => false | _ => true
          if supported then
            let rid ← beginReq d "cli-read" true
            serveFootWire d c (fun _ =>
              match target with
              | .log n => Mochi.Foot.LogAll.replyRd logJson n D.reads
              | _ => (Mochi.Foot.CliReadRd.reply D.reads target).getD
                  (responseB 404 "text/plain" "no readable file or change\n".toUTF8))
            endReq d rid h.target "answered"
            return
      if specialFoot h then
        let rid ← beginReq d "footprint-special" true
        serveFootWire d c (fun _ => specialFootReplyBounded h P.snapshot)
        endReq d rid h.target "answered"
        return
      let rt := routeB h body
      match reqOfB h body with
      | none =>
        -- a `.now` route answers its own status: the usage line (200), or an
        -- unknown query (404). The refusals among them get a line too.
        if let .now code _ _ := rt then
          if code ≥ 300 then journalRefusal d "http" h.target "unknown-route" code (since := t0)
        sendClose c (Http.render rt (.fail ""))
      | some (.error msg) => sendClose c (Http.render rt (.fail msg))
      | some (.ok reqB) =>
        if let some reply := Mochi.Remote.TextGate.refusalB reqB then
          sendClose c (Http.render rt reply)
          return
        let rid ← beginReq d (reqKind reqB.light) (cls != .land) (reqWs reqB.light)
        if let (.proto b _,.other (.forge q),.ok D) := (rt,reqB,P.snapshot.rd) then
          serveFootWire d c (fun _ =>
            Mochi.Remote.RdMachine.boundedForgeProtoReply P.flat D.reads q (replyVersion b))
          endReq d rid h.target "answered"
          return
        if let .agent (.conflicts json) _ := reqB then
          if let (some rows, .ok D) := (P.rows, P.snapshot.rd) then
            serveFootWire d c (fun _ => renderB rt
              (Mochi.Foot.ConflictsStream.plan D.reads rows json).reply)
            endReq d rid h.target "answered"
            return
        match reqB with
        | .other (.pull n hash log) =>
          servePullRangesFoot d f P.snapshot c rt n hash log
        | _ =>
          if cls == .land then
            let job ← newFootJob reqB rt (Mochi.Impl.Agent.WsNewGuard.adoptsTarget h.target)
            let mut answered := false
            if readOnlyCmd reqB.light then
              poolTake d
              let result ← try planFoot d {f with flat := P.flat} P.snapshot P.rows job finally poolDrop d
              match result with
              | .ok (.ws ..) => pure ()
              | .ok (.plan _ plan) =>
                if plan.batch.isNone && plan.server.isEmpty then
                  sendCloseB c (Mochi.Remote.PlanReplyB.render rt plan.reply)
                  answered := true
              | .error what =>
                sendCloseB c (renderB rt (.fail (capRefusal reqB.light what ++ "(the server kept running)\n")))
                answered := true
            unless answered do
              discard <| d.jobs.send job
              sendCloseB c (← IO.wait job.answer.result!)
          else
            let requestTime ← wallMs
            serveFootWire d c (fun _ =>
              let noTree := match P.snapshot.rd with
                | .ok D => Mochi.Foot.noTreeReplyRd rt reqB.light D.reads
                | .error _ => none
              match noTree with
              | some bytes => bytes
              | none =>
                match rt,reqB,P.snapshot.rd with
                | .forge _,.other (.forge q),.ok D =>
                  Mochi.Remote.RdMachine.boundedForgeReply P.flat D.reads q
                | _,_,_ => renderB rt
                  (Mochi.Remote.RdMachine.planBoundedForge P.flat d.prov P.rows requestTime reqB P.snapshot).reply)
        endReq d rid h.target "answered"
    unless ran do
      refuseBusy d c "http" h.target (if cls == .land then "land-queue-full" else "read-slots-full")
        (if cls == .land then "too many landings queued; retry\n" else "busy; retry\n")
        (since := t0)

partial def acceptFoot (d : Daemon) (f : FootRuntime) (server : TCP.Socket.Server) : IO Unit := do
  let c ← server.accept.block
  let ok ← d.load.atomically (m := IO) (β := Bool) do
    match admitConn d.L (← get) with
    | some ld => set ld; pure true
    | none => pure false
  if ok then
    discard <| IO.asTask (prio := .dedicated) do
      try handleFoot d f c catch e => logD s!"footprint connection: {e}"
      d.load.atomically (m := IO) (β := Unit) (modify fun ld => {ld with conns := ld.conns-1})
  else discard <| IO.asTask (prio := .dedicated) (sendClose c (busy "too many connections; retry\n"))
  acceptFoot d f server


/-- The original shell resources, without booting its loaded snapshot. -/
def newFootDaemon (args : List String) : IO Daemon := do
  let tok ← match tokenFile args with
    | some f => pure (some (← IO.FS.readFile f).trimAscii.toString)
    | none => pure none
  let repairRefusals ← IO.mkRef ({} : Std.HashMap String Nat)
  let load ← Std.Mutex.new ({} : Load)
  let snap ← IO.mkRef (none : Option SnapT)
  let jobs ← Std.CloseableChannel.new (α := Job)
  let attempts ← IO.mkRef ({} : Std.HashMap Nat (Nat × Option Nat × Job × Bool))
  let pub ← IO.mkRef (none : Option Pub)
  let nextGen ← IO.mkRef 0
  let rowsAt ← IO.mkRef (none : Option (Nat × Option (List (ChangeId × List Flag))))
  let rowsM ← Std.Mutex.new ()
  let nextAttempt ← IO.mkRef 0
  let running ← Std.Mutex.new 0
  let reading ← IO.mkRef ({} : Std.HashMap Nat Nat)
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
  let prov := args.contains "--hot"
  let writeLane := !args.contains "--no-write-lane"
  let child := !args.contains "--plan-in-process"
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
    Mochi.Remote.ResolveSides.addB req (Thunk.mk fun _ => S.st)
      (Mochi.Remote.ResolveSeen.loaded req (Thunk.mk fun _ => S.st)
        (Mochi.Remote.ResolveAtomic.guardB req (Mochi.Remote.RepairGate.guardB req S (Mochi.Foot.QueueBytes.plan prov rows kept tab now req S))))
  let planMemo := fun memo rows kept tab now req S =>
    let r := Mochi.Remote.ReplanViews.guarded memo prov rows kept tab now req S
    (Mochi.Remote.ResolveSides.addB req (Thunk.mk fun _ => S.st)
      (Mochi.Remote.ResolveSeen.loaded req (Thunk.mk fun _ => S.st)
        (Mochi.Remote.ResolveAtomic.guardB req r.1)), r.2)
  let keepMemo := !args.contains "--no-replan-reuse"
  let d : Daemon := { repairRefusals, L := limitsOf args, tok := tok, load, snap, jobs, attempts, child, pub, nextGen, rowsAt, rowsM, nextAttempt, pool, running, plan, planMemo, keepMemo, reading, nextId, active, rix, flat, ckpt, ckptWrote, bix, bixg, prov, flags, kept, tab, writeLane }
  return {d with L := limitsForPool args (← pool.get)}

/-- Opt-in mapped daemon. Recovery precedes every mapping, and the store
lock remains held throughout the service lifetime. -/
def serveFoot (args : List String) : IO UInt32 := do
  unless ← (mochiDir : System.FilePath).isDir do logD "no .mochi here"; return 1
  let some lock ← lockStore | logD "the store is locked by another process"; return 1
  try
    let t0 ← IO.monoMsNow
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
    footprintPhase "constructed reader"
    logD s!"footprint metadata main={D.small.main.size} headIs={repr D.small.headIs} textIndex={textIndex.isSome} opCache={prepared.opCount} keyChanges={packedKeys.size}"
    footprintPhase "reader indexes"
    let d ← newFootDaemon args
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
    let f : FootRuntime := ⟨← IO.mkRef none,prepared.keys,none,← IO.mkRef [],← IO.mkRef saved,
      objectPrefix,om,D.small.headIs,none⟩
    footprintPhase "runtime"
    let F := Mochi.Foot.AfterLookup.ops d.prov none objects lb reads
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
    let server ← TCP.Socket.Server.mk
    server.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, (parsePort args).toUInt16⟩)
    server.listen 1024
    logD s!"ready on 127.0.0.1:{parsePort args} (footprint; boot {(← IO.monoMsNow)-t0} ms; parent {mb parentRss} MB; pool {← d.pool.get}; commit serial)"
    acceptFoot d f server
    return 0
  catch e => logD s!"footprint startup: {e}"; return 1
  finally unlockStore lock

/-- Select the mapped parent by default. The explicit loaded escape wins even
over an inherited opt-in; the old positive flag still overrides an environment
opt-out. Only the exact environment value `0` opts out. -/
def mappedServe (args : List String) (footprintEnv : Option String) : Bool :=
  !args.contains "--no-mapped" &&
    (args.contains "--footprint" || footprintEnv != some "0")

theorem mappedServe_default : mappedServe [] none = true := rfl

theorem mappedServe_escape (args : List String) (env : Option String)
    (h : args.contains "--no-mapped" = true) : mappedServe args env = false := by
  simp only [mappedServe, h, Bool.not_true, Bool.false_and]

theorem mappedServe_envOptOut (args : List String)
    (h : args.contains "--footprint" = false) : mappedServe args (some "0") = false := by
  simp only [mappedServe, h, Bool.false_or]
  simp

theorem mappedServe_legacyOptIn (args : List String) (env : Option String)
    (escape : args.contains "--no-mapped" = false)
    (optIn : (args.contains "--footprint" || env == some "1") = true) :
    mappedServe args env = true := by
  simp only [Bool.or_eq_true] at optIn
  rcases optIn with flag | envOne
  · simp only [mappedServe, escape, flag, Bool.not_false, Bool.true_or, Bool.true_and]
  · have h : env = some "1" := by simpa only [beq_iff_eq] using envOne
    simp only [mappedServe, escape, h]
    simp

/-- Deployment policy while mapped request latency is being improved. Keep the
former selector and its proofs intact; require an explicit opt-in at startup. -/
def mappedServeOptIn (args : List String) (env : Option String) : Bool :=
  !args.contains "--no-mapped" && (args.contains "--footprint" || env == some "1")

theorem mappedServeOptIn_eq (args : List String) (env : Option String) :
    mappedServeOptIn args env =
      (!args.contains "--no-mapped" && (args.contains "--footprint" || env == some "1")) := rfl

theorem mappedServeOptIn_default : mappedServeOptIn [] none = false := rfl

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

def main (args : List String) : IO UInt32 := do
  match args with
  | "serve" :: rest =>
    if mappedServeOptIn rest (← IO.getEnv "MOCHID_FOOTPRINT") then serveFoot rest
    else serve rest
  | ["profile-resolve", request, out] => ResolveDiskProfile.run request out
  | ["profile-resolve-roots", request, out] => ResolveDiskProfile.run request out none true
  | ["profile-resolve-admission", request, reply] => ResolveDiskProfile.run request "" (some reply)
  | ["flags-table"] => flagsTable
  | "projects" :: rest => projects rest
  | _ => oneShot

