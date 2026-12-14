import Mochi.Disk.BootLocated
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
import Mochi.Foot.LandTable
import Mochi.Foot.UntouchedPlan
import Mochi.Foot.CheckoutPrefix
import Mochi.Foot.NoTreeReply
import Mochi.Remote.Proc
import Mochi.Remote.Daemon
import Mochi.Remote.BootT
import Mochi.Remote.BootArrays
import Mochi.Remote.HotPlan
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
import Mochi.Remote.PlanTab
import Mochi.Remote.PlanTabI
import Mochi.Remote.ResolveC
import Mochi.Remote.ReadLane
import Mochi.Remote.ReadAfterLand
import Mochi.Remote.PlanT
import Mochi.Disk.Mmap

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def phase {α : Type} (label : String) (f : Unit → IO α) : IO α := do
  IO.println s!"START {label}"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let result ← f ()
  IO.println s!"PHASE {label} {(← IO.monoMsNow)-start} ms"
  (← IO.getStdout).flush
  return result

def main (args : List String) : IO UInt32 := do
  let [store,out,mode] := args | throw (IO.userError "wsnew_profile STORE OUT capture|parts|whole")
  let ob ← IO.FS.readBinFile s!"{store}/.mochi/objects"
  let lb ← IO.FS.readBinFile s!"{store}/.mochi/log"
  let loaded ← phase "setup-load" fun _ => IO.ofExcept (FState.loadB ob lb)
  IO.println s!"loaded main={loaded.main.size} snapshots={loaded.snaps.size} frontier={loaded.frontier}"
  let (ob,lb,st) ← if mode == "capture" then do
    let (_,a) ← IO.ofExcept (loaded.doMergeHeads "wsnew-copy-a" "private concurrent no-op branch")
    let (_,b) ← IO.ofExcept (({loaded with nextChange:=loaded.nextChange+1}:FState).doMergeHeads
      "wsnew-copy-b" "private concurrent no-op branch")
    let mut objects := ob
    let mut log := lb
    for act in a++b do
      if let .append path bytes := act then
        if path == objFile then objects := objects ++ bytes.toByteArray
        else if path == logFile then log := log ++ bytes.toByteArray
        else throw (IO.userError "unexpected fixture append")
    IO.FS.createDirAll s!"{out}/.mochi"
    IO.FS.writeBinFile s!"{out}/.mochi/objects" objects
    IO.FS.writeBinFile s!"{out}/.mochi/log" log
    let some (.ok st) := afterOn loaded (a++b)
      | throw (IO.userError "fixture extension failed")
    IO.println s!"fixture frontier={st.frontier}"
    pure (objects,log,st)
    else pure (ob,lb,loaded)
  let inp : Input := {now:=1729}
  let i : InputB := {now:=1729}
  let cmd := ACmd.wsNew "wsnew-profile" none true
  IO.FS.writeBinFile (out++".request.bin") (encodeAgentB cmd i)
  let pinned ← IO.mkRef (ob,lb,st,inp)
  if mode == "capture" then return 0
  if mode == "whole" || mode == "all" then
    let S : SnapT := ⟨Thunk.pure ob,.empty,lb,.ok st⟩
    let res ← phase "planner" fun _ => do
      let res := ReplanViewsLoaded.guardedU ReplanViews.empty true none none none inp.now (.agent cmd i) S
      let r ← IO.mkRef res
      return ← r.get
    let encoded ← phase "encode-packet" fun _ => do
      let b := (ReplanViews.encode ReplanViews.empty [] res).toByteArray
      let r ← IO.mkRef b
      return ← r.get
    let decoded ← phase "decode-packet" fun _ => do
      let some p := ReplanViews.decode ReplanViews.empty [] encoded.toList
        | throw (IO.userError "packet decode failed")
      let r ← IO.mkRef p
      return ← r.get
    let bytes ← phase "render-http" fun _ => do
      let b := renderB (.proto [3] true) decoded.1.reply
      let r ← IO.mkRef b
      return ← r.get
    IO.FS.writeBinFile (out++".whole.http") bytes
    IO.FS.writeBinFile (out++".whole.plan") (encodePlan res.1).toByteArray
    IO.println s!"packet={encoded.size} http={bytes.size} batch={res.1.batch.isSome}"
  if mode != "whole" then
    let a ← phase "merge-heads" fun _ => do
      let a := mergeHeadsOn st "wsnew-profile" "merge heads"
      let r ← IO.mkRef a
      return ← r.get
    let post ← phase "afterOn" fun _ => do
      let s := (afterOn st a).get!.toOption.get!
      let r ← IO.mkRef s
      return ← r.get
    let view ← phase "changeView" fun _ => do
      let v := post.changeView st.nextChange
      let r ← IO.mkRef v
      return ← r.get
    let checkout ← phase "checkoutActs" fun _ => do
      let c := checkoutActs inp.now true "wsnew-profile" post view (wsDir "wsnew-profile") (.change st.nextChange)
      let r ← IO.mkRef c
      return ← r.get
    let batch ← phase "batchOf" fun _ => do
      let b := Crash.batchOf (noOut true a ++ checkout)
      let r ← IO.mkRef b
      return ← r.get
    let msgs ← phase "split-reply" fun _ => do
      let m := (batch.2.filter serverSide,batch.2.filter clientSide)
      let r ← IO.mkRef m
      return ← r.get
    let plan : Plan := ⟨batch.1,msgs.1,.acts msgs.2⟩
    let encoded ← phase "encode-plan" fun _ => do
      let b := (encodePlan plan).toByteArray
      let r ← IO.mkRef b
      return ← r.get
    let decoded ← phase "decode-plan" fun _ => do
      let some p := decodePlan encoded.toList | throw (IO.userError "plan decode failed")
      let r ← IO.mkRef p
      return ← r.get
    let bytes ← phase "render-http" fun _ => do
      let b := renderB (.proto [3] true) decoded.reply
      let r ← IO.mkRef b
      return ← r.get
    IO.FS.writeBinFile (out++".parts.http") bytes
    IO.FS.writeBinFile (out++".parts.plan") encoded
    IO.println s!"packet={encoded.size} http={bytes.size} batch={plan.batch.isSome}"
  IO.println s!"retained={(← pinned.get).1.size}"
  return 0
