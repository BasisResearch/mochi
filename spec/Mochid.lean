import Mochi.Remote.Http
import Mochi.Remote.TextGate
import Mochi.Remote.Proc
import Mochi.Remote.Daemon
import Mochi.Remote.HotPlan
import Mochi.Hot.Gate
import Mochi.Hot.RefreshH
import Mochi.Hot.PlanT
import Mochi.Hot.PlanI
import Mochi.Remote.PlanB
import Mochi.Remote.PlanBR
import Mochi.Hot.RefreshR
import Mochi.Hot.BootRows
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
import Mochi.Remote.PlanTab
import Mochi.Remote.PlanTabI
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
partial def interp (mk : Bytes → Bytes → Plan) (rt : Http.Route) : PState → IO UInt32
  | s => match pNext mk s with
    | .call x k => do interp mk rt (k (← sys x))
    | .emit _ k => interp mk rt k
    | .recv _ k => interp mk rt k
    | .deliver p k => do
      discard <| performAll p.server
      send (Http.render rt p.reply)
      interp mk rt k
    | .fail r => do send (Http.render rt r); return 1
    | .done => return 0

def oneShot : IO UInt32 := do
  match ← readRequest with
  | .error resp => send resp; return 1
  | .ok (h, body) =>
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
      let ck := (← readArr (inStore Mochi.Crash.headF)).toList
      let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat
      -- a resolve reads again what the landings it names read (C27-R-resolve-noread), as
      -- `serve` does: from the state of the bytes the plan is made on
      let flagged (co cl : Bytes) : Req := match req with
        | .agent cmd@(.resolve ..) inp => match Mochi.Impl.Fast.FState.load co cl with
          | .ok st => .agent (Mochi.Impl.Agent.ACmd.withFlagReads st inp cmd) inp
          | .error _ => req
        | r => r
      let code ← interp (fun co cl => planR now ck (flagged co cl) co cl) rt pInit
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

structure Job where
  now : Nat
  /-- the request without its files (`ReqB.light`): its kind, cap refusal and table use -/
  req : Req
  /-- the request as decoded, its files byte arrays (`decodeReqB`) -/
  reqB : ReqB
  rt : Http.Route
  answer : IO.Promise ByteArray
  /-- the engine path the worker took, for the journal line -/
  path : IO.Ref String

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
  L : Limits
  tok : Option String
  load : Std.Mutex Load
  snap : IO.Ref (Option SnapT)
  jobs : Std.CloseableChannel Job
  /-- the landing being planned: when it started (monotonic ms), resident memory then, its job -/
  planning : IO.Ref (Option (Nat × Option Nat × Job))
  /-- C27-D-overcap: the plan is being computed in a child (`planChild`), which has its
  own caps: the watchdog does not stop the daemon for it -/
  inChild : IO.Ref Bool
  /-- plan in a child (default; `--plan-in-process` turns it off) -/
  child : Bool
  /-- reads being computed: id ↦ when they started (monotonic ms) -/
  reading : IO.Ref (Std.HashMap Nat Nat)
  nextId : IO.Ref Nat
  /-- every request in flight (C27 journal): id ↦ its record -/
  active : IO.Ref (Std.HashMap Nat ReqRec)
  /-- the read index of the latest snapshot a read used (`Remote.Rix`) -/
  rix : IO.Ref (Option Rix.Rix)
  /-- each live file's flattened lines, for the last snapshot a read used (`Remote.Flat`) -/
  flat : IO.Ref (Option Flat.Flat)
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
  | .wsNew .. => "workspace-new" | .wsRm .. => "workspace-rm" | .land .. => "land"
  | .resolve .. => "resolve" | .conflicts .. => "conflicts" | .obligations .. => "obligations"
  | .claim .. => "claim" | .release .. => "release" | .refresh .. => "refresh" | .status .. => "status"

def queryKind : Mochi.Forge.Api.Query → String
  | .changes => "changes" | .files => "files" | .conflicts => "conflicts" | .blame .. => "blame"
  | .bundle => "bundle" | .tree .. => "tree" | .history .. => "history" | .change .. => "change"
  | .search .. => "search" | .histories => "histories" | .raw .. => "raw" | .raws => "raws"

def reqKind : Req → String
  | .agent c _ => "agent:" ++ cmdKind c
  | .pull .. => "pull"
  | .forge q => "forge:" ++ queryKind q
  | .search .. => "search"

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

def beginReq (d : Daemon) (kind : String) (capped : Bool) : IO Nat := do
  let id ← d.nextId.modifyGet fun n => (n, n + 1)
  let rss := (← residentBytes).getD 0
  let t0 ← IO.monoMsNow
  d.active.modify fun m =>
    let m := m.insert id ⟨kind, t0, rss, rss, 1, capped⟩
    m.fold (fun acc k r => acc.insert k { r with concurrent := max r.concurrent m.size }) m
  return id

def mb (b : Nat) : Nat := b / 1048576

/-- The journal line of a finished request (C27, one per request). -/
def endReq (d : Daemon) (id : Nat) (path outcome : String) : IO Unit := do
  let some r := (← d.active.get).get? id | return
  d.active.modify (·.erase id)
  let rss := (← residentBytes).getD 0
  let peak := max r.peak rss
  logD s!"request id={id} kind={r.kind} ms={(← IO.monoMsNow) - r.t0} rss_start_mb={mb r.rss0} peak_mb={mb peak} grow_mb={mb (peak - r.rss0)} concurrent={r.concurrent} path={path} outcome={outcome}"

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
  let load := fun (_ : Unit) => match loadRows S.bytes.toList S.l.toList with
    | .ok (_, rows) => (rows, "loaded")
    | .error _ => (bootRows (Mochi.Impl.Agent.storeOf st) M, "replayed")
  let (rows, how) := match kept with
    | some k => if ext then (extendRows st k.m k.rows, "extended") else load ()
    | none => load ()
  let k : FlagsKept := ⟨S.l.size, logHash S.l, M.length, rows⟩
  d.flags.set (some k)
  saveKept k
  logD s!"flags table: {how} to {M.length} landings ({rows.length} flagged) ms={(← IO.monoMsNow) - t0} rss_start_mb={mb rss0} rss_mb={mb ((← residentBytes).getD 0)}"
  return some rows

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
forked child with `cap` more bytes of address space and `ms` milliseconds. `(0, its
bytes)`; `1` past the time; `2` the child ended otherwise (out of memory, a crash);
`3` no child (the caller plans in-process). -/
@[extern "mochid_plan_child"]
opaque planChildRaw (f : Unit → ByteArray) (cap : UInt64) (ms : UInt32) : IO (UInt8 × ByteArray)

/-- A request's plan computed in a child (`Remote.PlanChild`): the machine's next state
from waiting state `s` (snapshot `S0`, `planSnapT`), stepped with the child's plan as a
constant planner (`waitStep_const`: the state `planner` reaches; the plan decoded is the
child's, `decodePlan_encodePlan`). `.error what` when the child passed a cap (`what` is
"memory" or "time"); `none` when there was no child. -/
def planChild (d : Daemon) (planner : Nat → ReqB → SnapT → Plan) (s : DStateT) (S0 : SnapT)
    (now : Nat) (req : ReqB) : IO (Option (Except String DStateT)) := do
  let (st, out) ← planChildRaw (fun _ => ⟨(encodePlan (planner now req S0)).toArray⟩)
    d.L.landMemBytes.toUInt64 (min d.L.landHardMs 4000000000).toUInt32
  match st with
  | 0 =>
    match decodePlan out.toList with
    | some p =>
      match waitStep (dNextT (fun _ _ _ => p) s) (now, req) with
      | some s' => return some (.ok s')
      | none => return none
    | none => return some (.error "memory")
  | 1 => return some (.error "time")
  | 3 => return none
  | _ => return some (.error "memory")

/-- Interpret the daemon machine on the worker thread, its requests `ReqB`s
(`dNextT`; `drunR_drunB`: its runs are `dNextB`'s, planned with `mkOf`, since
`mkOfB_some`/`mkOfB_none` plan each as `mkOf` plans `r.toReq`). `cur` is the landing
being answered. A landing is planned with `mk rows`, `rows` the table of the
snapshot it is planned on (`rowsFor`); every other step does not plan
(`dNext_congr`). -/
partial def worker (d : Daemon) (mk : Option (List (ChangeId × List Flag)) → Option PreK → Option Mochi.Impl.Fast.TabI → Nat → ReqB → SnapT → Plan) (s : DStateT)
    (cur : Option Job) : IO Unit := do
  match dNextT (mk none none none) s with
  | .call x k => worker d mk (k (← sys x)) cur
  | .emit _ k => worker d mk k cur
  | .recv _ k => worker d mk k cur
  | .wait k =>
    let some job ← IO.wait (← d.jobs.recv) | return
    -- `workspace new` on a single head: its reply as bytes from the head texts
    -- (`wsNewOnB_eq`: no batch, and the server messages and bytes of `planOn`'s plan
    -- on the snapshot it stands for). With no batch the machine would deliver that
    -- plan on the same snapshot and wait again (`dNextB`, batch `none`), so it is
    -- answered here without the machine.
    if let .agent (.wsNew ..) _ := job.req then
      if let some S ← d.snap.get then
        d.planning.set (some (← IO.monoMsNow, ← residentBytes, job))
        let r ← IO.wait (Task.spawn (prio := .dedicated) fun _ => wsNewOnBT job.now job.rt job.reqB.toReq S)
        d.planning.set none
        if let some (srv, bytes) := r then
          job.path.set "bytes"
          discard <| performAll srv
          job.answer.resolve bytes
          return ← worker d mk s none
    d.planning.set (some (← IO.monoMsNow, ← residentBytes, job))
    if let .agent cmd _ := job.req then
      match cmd with
      | .land .. | .refresh .. | .resolve .. =>
        let g := match ← d.snap.get with | some S => gateOn d.prov S.hollow | none => false
        job.path.set (if g then "hot" else "history")
      | .wsNew .. => job.path.set "merge"
      | _ => pure ()
    -- `conflicts`, `resolve` and refresh read the snapshot's flags table (`planOnGI_itemsC`)
    let rows ← if usesRows job.req then
        match ← d.snap.get with
        | some S => rowsFor d S true
        | none => pure none
      else pure none
    let planner := mk rows (← d.kept.get) (← d.tab.get)
    let k := match dNextT planner s with
      | .wait k' => k'
      | _ => k
    -- the plan is computed by this task, while `planning` is set (the caps apply)
    let t0 ← IO.monoMsNow
    -- a resolve reads again what the landings it names read (`Agent.flagReads`,
    -- C27-R-resolve-noread): as if its author had passed those paths with --read
    let req ← match job.reqB with
      | .agent cmd i =>
        match cmd with
        | .resolve .. => match ← d.snap.get with
          | some S => match S.st with
            | .ok st => let inp := i.toInput; pure (ReqB.other (Req.agent (Mochi.Impl.Agent.ACmd.withFlagReads st inp cmd) inp))
            | .error _ => pure job.reqB
          | none => pure job.reqB
        | _ => pure job.reqB
      | r => pure r
    -- C27-D-overcap: planned in a child, so a plan past a cap ends the child alone
    let viaChild ← match d.child, planSnapT s with
      | true, some S0 => do
        d.inChild.set true
        let r ← planChild d planner s S0 job.now req
        d.inChild.set false
        pure r
      | _, _ => pure none
    if let some (.error what) := viaChild then
      d.planning.set none
      logD s!"a request ({reqKind job.req}) exceeded the {what} cap while being planned (in a child); refused, nothing of it was written"
      job.answer.resolve (renderB job.rt (.fail (capRefusal job.req what ++ "(the server kept running)\n")))
      return ← worker d mk s none
    let s' ← match viaChild with
      | some (.ok s') => pure s'
      | _ => IO.wait (Task.spawn (prio := .dedicated) fun _ => k (job.now, req))
    d.planning.set none
    if (← IO.monoMsNow) - t0 > d.L.landHardMs then
      -- planned past the cap (the watchdog stops a plan still running; this
      -- one ended): refuse it, as if it never arrived; nothing was written
      job.answer.resolve (renderB job.rt (.fail (capRefusal job.req "time")))
      worker d mk s none
    else worker d mk s' (some job)
  | .publish S0 k =>
    let S ← mapObjs S0
    let k := withSnapD S k
    d.tab.set none
    d.snap.set (some S)
    d.kept.set none
    setTab d S
    -- the flags table from `.mochi-flags`, if it is there (`rowsFor`; no replay at boot)
    discard <| rowsFor d S false
    worker d mk k cur
  | .deliver p S k =>
    discard <| performAll p.server
    -- the snapshot before this landing and its batch (`PreK.ofSnap`, as `ofSnapL` holds it: `ofSnapL_eq`); no batch: `S` is the same snapshot
    if let some b := p.batch then
      d.kept.set (match ← d.snap.get with | some S0 => PreK.ofSnapLT S0 b | none => none)
    let t0 ← d.tab.get
    d.tab.set none
    d.snap.set (some S)
    if let some j := cur then j.answer.resolve (renderB j.rt p.reply)
    -- the line-id table moved to the new snapshot, after the answer (`TabI.step`)
    stepTab d t0 S
    -- bring the flags table up to the new snapshot, after the answer, if no replay is needed (`rowsFor`)
    discard <| rowsFor d S false
    worker d mk k none
  | .refuse r k =>
    if let some j := cur then j.answer.resolve (renderB j.rt r)
    worker d mk k none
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
  -- the reads from an index answer only forge queries (`uses_stateOnly`), which plan the
  -- same on the snapshot with no bytes (`planOn_hollow`), so they are given `S.hollow`;
  -- anything else is `readB`, the plan on the snapshot `S` stands for (`readB_eq`)
  let H := S.hollow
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

/-- `sendClose` of bytes already in an array: a reply from `renderB` (`renderB_eq`: the
bytes `Http.render` renders), with no list of them (C27-R). -/
def sendCloseB (c : TCP.Socket.Client) (b : ByteArray) : IO Unit := do
  try (c.send b).block; (c.shutdown).block catch _ => pure ()

def busy (m : String) : Bytes :=
  Http.response 503 "text/plain" m.toUTF8.toList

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
  let tmo ← IO.asTask (IO.sleep d.L.readSoftMs.toUInt32)
  let r ← IO.waitAny [t.map some, tmo.map fun _ => none]
  match r with
  | some b => sendCloseB c b
  | none => sendClose c (busy "the read took too long\n")
  -- the slot and the hard cap last until the computation ends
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

/-- One connection. -/
def handle (d : Daemon) (c : TCP.Socket.Client) : IO Unit := do
  let L := d.L
  let t0 ← IO.monoMsNow
  let some (n, acc) ← readHeadBy L c (t0 + L.headMs) ByteArray.empty
    | sendClose c (Http.response 400 "text/plain" "bad or slow request head\n".toUTF8.toList)
  let some h := Http.parseHead (acc.extract 0 n).toList
    | sendClose c (Http.response 400 "text/plain" "bad request\n".toUTF8.toList)
  match checkHead L d.tok h with
  | .error (code, m) => sendClose c (Http.response code "text/plain" m.toUTF8.toList)
  | .ok cls =>
    let ran ← withSlot d cls do
      let t1 ← IO.monoMsNow
      let deadline := t1 + L.bodyGraceMs + h.contentLength * 1000 / L.bodyRate
      let some body ← readBodyBy c h.contentLength deadline (acc.extract n acc.size)
        | sendClose c (Http.response 400 "text/plain" "short or slow body\n".toUTF8.toList)
      if HeadCk.isCkStream h then
        -- a head clone, as a stream of files (`HeadCk.streamFiles_eq`)
        let some S ← d.snap.get | sendClose c (busy "the store is not loaded yet\n")
        let rid ← beginReq d "headck" true
        let fl ← flatFor d S
        sendCloseB c (HeadCk.ckStreamReplyB S.hollow fl)
        endReq d rid "/api/headck?stream" "answered"
        return
      if HistoriesPR.isGet h then
        -- every live path's full history (`HistoriesPR.text_eq`: `Views.historiesP`), from the index
        let some S ← d.snap.get | sendClose c (busy "the store is not loaded yet\n")
        let rid ← beginReq d "historiesP" true
        sendCloseB c (HistoriesPR.reply S.st (← rixFor d S))
        endReq d rid "/api/forge/histories-path" "answered"
        return
      if let some (cid, f, fr, to) := FileAtR.parse h then
        -- a file's lines at a change, for the viewer's expand context (`FileAtR.reply_ok`:
        -- `Forge.Site.fileAtJ`, from the grouped writers of that one file)
        let some S ← d.snap.get | sendClose c (busy "the store is not loaded yet\n")
        let rid ← beginReq d "fileat" true
        sendCloseB c (FileAtR.reply S.st (← bixgFor d S) cid f fr to)
        endReq d rid "/api/forge/file-at" "answered"
        return
      if HeadCk.isCkGet h then
        -- a head clone: main's checkpoint, from the flattened lines (`HeadCk.ckBody_ok`)
        let some S ← d.snap.get | sendClose c (busy "the store is not loaded yet\n")
        let rid ← beginReq d "headck" true
        let fl ← flatFor d S
        sendCloseB c (HeadCk.ckReplyB S.hollow fl)
        endReq d rid "/api/headck" "answered"
        return
      -- the body is decoded in place (`IntakeB.reqOfB_eq`: `Http.reqOf (Http.route h body)`'s
      -- request); the route keeps the body's version byte, all a reply reads (`renderB_take`)
      let rt := routeB h body
      match reqOfB h body with
      | none => sendClose c (Http.render rt (.fail ""))
      | some (.error m) => sendClose c (Http.render rt (.fail m))
      | some (.ok reqB) =>
        -- Inspect the supplied bytes before queueing land or resolve. In particular,
        -- this also applies with absent/stale elaborated facts and to dead tactics.
        if let some reply := Mochi.Remote.TextGate.refusalB reqB then
          sendClose c (Http.render rt reply)
          return
        let req := reqB.light
        match cls, reqB with
        | .land, .agent .. =>
          let rid ← beginReq d (reqKind req) false
          let p ← IO.Promise.new
          let pathRef ← IO.mkRef (reqPath req)
          let job : Job := ⟨← wallMs, req, reqB, rt, p, pathRef⟩
          let _ ← d.jobs.send job
          sendCloseB c (← IO.wait p.result!)
          endReq d rid (← pathRef.get) "answered"
        | _, _ =>
          let rid ← beginReq d (reqKind req) true
          serveRead d c rt reqB.toReq
          endReq d rid (reqPath req) "answered"
    if !ran then sendClose c (busy (if cls == .land then "too many landings queued; retry\n" else "busy; retry\n"))

/-- Enforce the caps the shell alone can: a landing planned too long or
growing memory too far, or a read running past its hard cap, stops the daemon. -/
partial def watchdog (d : Daemon) : IO Unit := do
  IO.sleep 100
  let now ← IO.monoMsNow
  -- a plan in a child has its own caps (`planChild`): the daemon is not stopped for it
  if let some (t0, rss0, job) ← (do if ← d.inChild.get then pure none else d.planning.get) then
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
    let writing := (← d.planning.get).isNone && (← d.active.get).fold (fun b _ r => b || !r.capped) false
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
    readSoftMs := (flagNat args "--read-soft-ms").getD L.readSoftMs
    readHardMs := (flagNat args "--read-hard-ms").getD L.readHardMs
    landHardMs := (flagNat args "--land-hard-ms").getD L.landHardMs
    landMemBytes := ((flagNat args "--land-mem-mb").map (· * 1024 * 1024)).getD L.landMemBytes }
def tokenFile (args : List String) : Option String :=
  match args.dropWhile (· != "--token-file") with
  | _ :: v :: _ => some v
  | _ => none

partial def acceptLoop (d : Daemon) (srv : TCP.Socket.Server) : IO Unit := do
  let c ← (srv.accept).block
  let ok ← d.load.atomically (m := IO) (β := Bool) do
    match admitConn d.L (← get) with
    | some ld => set ld; pure true
    | none => pure false
  if ok then
    discard <| IO.asTask (prio := .dedicated) do
      try handle d c catch e => logD s!"connection: {e}"
      d.load.atomically (m := IO) (β := Unit) (modify fun ld => { ld with conns := ld.conns - 1 })
  else
    discard <| IO.asTask (prio := .dedicated) (sendClose c (busy "too many connections; retry\n"))
  acceptLoop d srv

def serve (args : List String) : IO UInt32 := do
  unless ← (mochiDir : System.FilePath).isDir do logD "no .mochi here"; return 1
  let some lock ← lockStore | logD "the store is locked by another process"; return 1
  let tok ← match tokenFile args with
    | some f => pure (some (← IO.FS.readFile f).trimAscii.toString)
    | none => pure none
  let load ← Std.Mutex.new ({} : Load)
  let snap ← IO.mkRef (none : Option SnapT)
  let jobs ← Std.CloseableChannel.new (α := Job)
  let planning ← IO.mkRef (none : Option (Nat × Option Nat × Job))
  let inChild ← IO.mkRef false
  let reading ← IO.mkRef ({} : Std.HashMap Nat Nat)
  let nextId ← IO.mkRef 0
  let active ← IO.mkRef ({} : Std.HashMap Nat ReqRec)
  let rix ← IO.mkRef (none : Option Rix.Rix)
  let flat ← IO.mkRef (none : Option Flat.Flat)
  let bix ← IO.mkRef (none : Option Flat.Bix)
  let bixg ← IO.mkRef (none : Option Flat.BixG)
  let flags ← IO.mkRef (none : Option FlagsKept)
  let kept ← IO.mkRef (none : Option PreK)
  let tab ← IO.mkRef (none : Option Mochi.Impl.Fast.TabI)
  let d : Daemon := { L := limitsOf args, tok := tok, load, snap, jobs, planning, inChild, child := !args.contains "--plan-in-process", reading, nextId, active, rix, flat, bix, bixg, prov := args.contains "--hot", flags, kept, tab }
  let _ ← IO.asTask (prio := .dedicated) (worker d (fun rows kept tab => mkOfGT d.prov rows kept tab) dInitT none)
  -- boot (recovery) runs on the worker; serve once the first snapshot is published
  let mut waited := 0
  while (← d.snap.get).isNone do
    IO.sleep 20; waited := waited + 20
  let _ ← IO.asTask (prio := .dedicated) (watchdog d)
  let srv ← TCP.Socket.Server.mk
  srv.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, (parsePort args).toUInt16⟩)
  srv.listen 1024
  logD s!"ready on 127.0.0.1:{parsePort args} (boot {waited} ms; hot paths {if d.prov then "on behind the runtime checkers (--hot)" else "off: provenance not verified"})"
  acceptLoop d srv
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
  let o := (← readArr objFile).toList
  let lb ← readArr logFile
  let l := lb.toList
  let t0 ← IO.monoMsNow
  match loadRows o l with
  | .error e => logD s!"the store does not load: {e}"; unlockStore lock; return 1
  | .ok (st, rows) =>
    let M := mainOf st
    saveKept ⟨lb.size, logHash lb, M.length, rows⟩
    logD s!"flags table: loaded {M.length} landings ({rows.length} flagged) into {flagsFile} ms={(← IO.monoMsNow) - t0} rss_mb={mb ((← residentBytes).getD 0)}"
    unlockStore lock
    return 0

def main (args : List String) : IO UInt32 :=
  match args with
  | "serve" :: rest => serve rest
  | ["flags-table"] => flagsTable
  | "projects" :: rest => projects rest
  | _ => oneShot
