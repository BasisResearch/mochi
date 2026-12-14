import Mochi.Disk.BootLocated
import Mochi.Foot.ReaderIxFuse
import Mochi.Disk.BootVerifyText
import Mochi.Disk.BootTexts
import Mochi.Remote.ReplanViews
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

def mark (s : String) : IO Unit := do
  IO.println s!"MARK {s}"
  let status ← IO.FS.readFile "/proc/self/status"
  for l in status.splitOn "\n" do
    if l.startsWith "VmRSS:" || l.startsWith "VmHWM:" then IO.println l
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let [store, out, mode, count] := args | throw (IO.userError "land_memory STORE OUT capture|whole|parts COUNT")
  let some n := count.toNat? | throw (IO.userError "count")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let (st, _) ← IO.ofExcept (loadRowsHashB ob lb)
  mark s!"loaded changes={st.storeOrder.size} main={st.main.size}"
  let some h := st.main.back? | throw (IO.userError "empty main")
  unless st.frontier == [h] do throw (IO.userError "capture requires one head; use the native workspace-new merged base otherwise")
  let some fs := viewFilesB st.headView | throw (IO.userError "head not flat")
  let files := fs ++ (List.range n).map fun i =>
    (["c27-land-memory",s!"file-{i}.txt"], (String.join ((List.range 100).map fun j =>
      s!"private import file {i} row {j}: " ++ String.ofList (List.replicate 100 'x') ++ "\n")).toUTF8)
  let i : InputB := {files, base := (Base.change h).render.toUTF8, now := 1729}
  let req := ReqB.agent (.land "land-memory" (some "land-memory") "private land memory curve" [] true) i
  mark s!"input existing={fs.length} changed={n} files={files.length} bytes={files.foldl (fun n f => n + f.2.size) 0}"
  IO.FS.writeBinFile s!"{out}.request.bin" (encodeAgentB (.land "land-memory" (some "land-memory") "private land memory curve" [] true) i)
  if mode == "capture" then return 0
  if mode == "curve" then
    for k in [100,500,1223,3000] do
      let ik := {i with files := fs ++ (files.drop fs.length).take k}
      IO.FS.writeBinFile s!"{out}-{k}.request.bin" (encodeAgentB (.land "land-memory" (some "land-memory") "private land memory curve" [] true) ik)
    return 0
  let S : SnapT := {o := Thunk.mk fun _ => ob, ot := .empty, l := lb, st := .ok st}
  let tab := some (TabI.build st h)
  mark "tab built"
  let p := ReplanViewsLoaded.guardedU ReplanViews.empty true none none tab 1729 req S
  let held ← IO.mkRef p
  mark s!"planned batch={p.1.batch.isSome}"
  let ctx := ReplanViews.context ReplanViews.empty req S
  let bytes := (ReplanViews.encode ReplanViews.empty ctx p).toByteArray
  mark s!"encoded packet={bytes.size}"
  IO.FS.writeBinFile s!"{out}.packet" bytes
  IO.println s!"retained={((← held.get).2.old.align).length}"
  return 0
