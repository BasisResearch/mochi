import Mochi.Shell.Upload
import Mochi.Remote.PublicationStore
import Mochi.Remote.ReqDecB
import Lean.Data.Json
import Mochi.Shell.Build
import Mochi.Shell.CoordIO
import Mochi.Remote.ResolveRefusalPacked
import Mochi.Remote.ResolveReplyEffectPacked
import Mochi.Remote.LandBase
import Mochi.Shell.LocalLandFlat
import Mochi.Foot.LocalLandPolicy
import Mochi.Foot.LocalLandPrepared
import Mochi.Foot.LocalLandQueries
import Mochi.Foot.LocalRefreshResolve
import Mochi.Foot.LocalRRSelected
import Mochi.Foot.LocalLandPlan
import Mochi.Shell.LocalLandTexts
import Mochi.Impl.Agent.BaseFiles
import Mochi.Impl.Agent.ModeDiff
import Mochi.Impl.Agent.ModeBasis
import Mochi.Foot.ConflictsBound
import Mochi.Impl.Agent.WsRemove
import Mochi.Impl.Agent.RefreshModePolicy
import Mochi.Foot.CheckoutNumbered
import Mochi.Foot.RefreshModeStatus
import Mochi.Shell.WsNewGuard
import Mochi.Shell.ProjectGuard
import Mochi.Shell.AppendCheck
import Mochi.Shell.AppendCheckB
import Mochi.Remote.WorkspaceDiff
import Mochi.Foot.WsNewLocal
import Mochi.Foot.ConflictsRead
import Mochi.Foot.LocalLog
import Mochi.Foot.LogAll
import Mochi.Remote.HeadCkW
import Mochi.Remote.StatusInput
import Mochi.Remote.RemoveInput
import Mochi.Shell.TextGate
import Mochi.Remote.StatusRefs
import Mochi.Forge.DiffDiskM
import Mochi.Forge.HeadDiskRun
import Mochi.Forge.HistDisk
import Mochi.Forge.RestDisk
import Mochi.Forge.LandDisk
import Mochi.Shell.ForgeSite
import Mochi.Forge.DiffDiskB
import Mochi.Forge.PrepP
import Mochi.Disk.MirrorCli
import Mochi.Forge.CliText
import Mochi.Impl.Agent.ResolveReads
import Mochi.Impl.Agent.RunAU
import Mochi.Impl.Agent.RunAT
import Mochi.Impl.Fast.CkptA
import Mochi.Shell.FootRead
import Mochi.Shell.FlatBoot
import Mochi.Remote.HeadCkS
import Mochi.Remote.CkptServe
import Mochi.Remote.CkptStream
import Mochi.Impl.Fast.CkptB
import Mochi.Crash.Cli
import Mochi.Crash.Ckpt
import Mochi.Crash.LockFree
import Mochi.Search.Cli
import Mochi.Forge.Api
import Mochi.Shell.ReadHook
import Mochi.Impl.Agent.Cli
import Mochi.Impl.Agent.RetryR
import Mochi.Impl.Agent.HeaderGraph
import Mochi.Forge.Fast
import Mochi.Shell.Store
import Mochi.Shell.Disk
import Mochi.Remote.PullClientB
import Mochi.Remote.PullHash
import Mochi.Remote.PullDense
import Mochi.Shell.PullStore
import Mochi.Remote.Server
import Mochi.Remote.ReqB
import Mochi.Remote.RespB
import Mochi.Forge.SiteLines
import Mochi.Remote.HistoriesP
import Std.Time
import Mochi.Shell.BuildCache
import Mochi.Shell.Toolchains
import Mochi.Shell.Upgrade
import Mochi.Shell.NextAction
import Mochi.Remote.Projects
import Mochi.Shell.RemoteGet
import Mochi.Shell.Tool
import Mochi.Shell.Telemetry
import Mochi.Shell.Help

/-!
# The `mochi` executable: the I/O shell

The only unverified code. These functions read and write bytes; the few
decisions they make (when to print, when to exit, refusing a missing store)
are listed in `docs/TCB.md`. Every command is one process of the proved store protocol
`Mochi.Crash.wal` (`runProc` follows `walNext`; `Mochi.Crash.cli_t10`), and
`Mochi.Impl.Fast.runCB` decides what the command does with the store it
loaded and the checkpoint `.mochi/head`: it is `runC` with the checkpoint as a
`ByteArray` (`runCB_eq`), `runC` emits exactly the actions of `Fast.run`
(`runC_refines`), and `Fast.run` prints exactly what the reference
`Mochi.Impl.Cli.run` prints (`Fast.twin_outputs`). Local `log` instead shares
the remote CLI text and forge JSON (`Foot.LocalLog`); its diagnostic core
renderer remains available to the reference commands. A checkpoint is written
after the command's batch is acknowledged, by `Mochi.Crash.ckNext`
(`ckpt_atomic`). Each function is listed in `docs/TCB.md`.
-/

open Mochi.Impl Mochi.Impl.Cli Mochi.Shell Mochi.Shell.RemoteGet

/-! ## The store lock

`main` takes the store lock without waiting. If another process holds it (the
`mochid` daemon holds it for its whole life), a command runs on a lock-free
read of the store (`Crash.lockFree`, `lockFree_clean`) if all it does is
print; a command that would write waits up to `MOCHI_LOCK_WAIT` seconds
(default 5) for the lock, then fails with a message instead of blocking. -/

/-- The lock this process holds, if any. -/
initialize heldLock : IO.Ref (Option Mochi.Shell.StoreLock) ← IO.mkRef none
/-- Another process held the store lock when this one started. -/
initialize storeBusy : IO.Ref Bool ← IO.mkRef false
/-- The mark this process wrote into the lock file it holds (`Store.lockMark`),
so a write can check that `.mochi/lock` is still that file (C27-R-pull-race). -/
initialize lockMarked : IO.Ref (Option String) ← IO.mkRef none
/-- This process's arguments, to run the command again after an automatic upgrade. -/
initialize mainArgs : IO.Ref (List String) ← IO.mkRef []
/-- The upgraded client to run this command again with, once this one is done (`refusedOld`). -/
initialize rerun : IO.Ref (Option System.FilePath) ← IO.mkRef none

def busyWrite : String :=
  "error: the store is locked by another process (the mochid daemon holds it while it serves this store); " ++
  "this command writes, so run it through the daemon with --remote URL (agent commands), " ++
  "or stop the process that holds the lock\n"

/-- Is `.mochi/lock` still the file this process locked? `flock` is held on the
open file, so a lock file that someone removed excludes nobody and another mochi
process may be writing to the store right now; a command that is about to append
refuses rather than race it (C27-R-pull-race). -/
def stillLocked (cmd : String) : IO Bool := do
  let some mark ← lockMarked.get | return true
  if ← lockMarkIs mark then return true
  (← IO.getStderr).putStr
    (s!"error: .mochi/lock was removed or replaced while this {cmd} was running, so another mochi " ++
     "process may be writing to this store; nothing was changed. Let it finish (or stop it) and run " ++
     s!"the {cmd} again; never delete .mochi/lock while a mochi command is running\n")
  return false

/-- Take the lock if it is free; wait up to `MOCHI_LOCK_WAIT` seconds (default 5). -/
def waitLock : IO Bool := do
  unless ← storeBusy.get do return true
  let secs := ((← IO.getEnv "MOCHI_LOCK_WAIT").bind String.toNat?).getD 5
  for _ in [0:secs * 10 + 1] do
    if let .ok h ← tryLockStore then
      heldLock.set h; storeBusy.set false
      if let some l := h then
        let mark ← lockMark l
        writeLockMark mark
        lockMarked.set (some mark)
      return true
    IO.sleep 100
  return false

/-- A lock-free read of the store (`Crash.lockFree`): log, objects, marker, log;
read again while a change is in flight, for up to about 10 s. -/
partial def readLockFree (tries : Nat) : IO (Option (Bytes × Bytes)) := do
  let l1 ← sys (.read Mochi.Crash.logF)
  let o ← sys (.read Mochi.Crash.objF)
  let m ← sys (.read Mochi.Crash.dirtyF)
  let l2 ← sys (.read Mochi.Crash.logF)
  if let (.data a, .data b, .data c) := (l1, o, l2) then
    if let some r := Mochi.Crash.lockFree a b m c then return some r
  if tries = 0 then return none
  IO.sleep 50
  readLockFree (tries - 1)

/-- `sys (.read f)`'s bytes as a `ByteArray`: `none` exactly where `sys`
answers `.enoent` or `.err`. Trusted as `sys` is (`docs/TCB.md`). -/
def readStoreArr (f : Mochi.Crash.Name) : IO (Option ByteArray) := do
  try
    if ← Fs.pathExists (inStore f) then return some (← Fs.readBinFile (inStore f))
    else return none
  catch _ => return none

/-- `readLockFree` with the files as byte arrays (C27-R-client-ux): the same
four reads in the same order -- log, objects, marker, log -- and
`Fast.lockFreeA`, which accepts exactly what `Crash.lockFree` accepts and holds
its bytes (`lockFreeA_eq`), so `lockFree_clean` applies to it unchanged. The
objects file is never turned into a list. -/
partial def readLockFreeA (tries : Nat) : IO (Option (ByteArray × ByteArray)) := do
  let l1 ← readStoreArr Mochi.Crash.logF
  let o ← readStoreArr Mochi.Crash.objF
  let m ← sys (.read Mochi.Crash.dirtyF)
  let l2 ← readStoreArr Mochi.Crash.logF
  if let (some a, some b, some c) := (l1, o, l2) then
    if let some r := Mochi.Impl.Fast.lockFreeA a b m c then return some r
  if tries = 0 then return none
  IO.sleep 50
  readLockFreeA (tries - 1)

/-- The store's two files as byte arrays when the protocol's boot would take
its fast path: the same three reads `walNext` makes from `.bootO` -- objects,
log, marker -- in the same order, with `Fast.validB` for `Crash.fastOK`'s
torn-tail test (`validB_iff`: `Crash.valid c = c`). `none` when a file is
missing or the marker is there, i.e. exactly when recovery must run, and then
the caller takes the unchanged protocol. The daemon boots the same way
(`bootArraysFromFiles`, `fastBootArrays`). Trusted, `docs/TCB.md`. -/
def cleanArrays : IO (Option (ByteArray × ByteArray)) := do
  let some ob ← readStoreArr Mochi.Crash.objF | return none
  let some lb ← readStoreArr Mochi.Crash.logF | return none
  match ← sys (.read Mochi.Crash.dirtyF) with
  | .enoent =>
    if Mochi.Impl.Fast.validB ob && Mochi.Impl.Fast.validB lb then return some (ob, lb) else return none
  | _ => return none

/-- Messages that only print. -/
def printsOnly (msgs : List Action) : Bool :=
  msgs.all fun a => match a with | .out _ | .err _ | .exit _ => true | _ => false

/-- One store command: `runProc` under the lock; without it (another process
holds it), `make` on a lock-free read if it has no batch and only prints, else
the lock after `waitLock`, else a message. No checkpoint is written without
the lock. -/
def runStore (make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray) :
    IO UInt32 := do
  unless ← storeBusy.get do return ← runProc make .bootO (none, [], []) false
  let some (co, cl) ← readLockFree 200 | do
    (← IO.getStderr).putStr ("error: the store is locked by another process and kept changing " ++
      "while this command read it; try again\n"); return 1
  match make co cl with
  | (none, msgs, _) =>
    if printsOnly msgs then return codeOf msgs (← performAll msgs)
    if ← waitLock then return ← runProc make .bootO (none, [], []) false
    (← IO.getStderr).putStr busyWrite; return 1
  | (some _, _, _) =>
    if ← waitLock then return ← runProc make .bootO (none, [], []) false
    (← IO.getStderr).putStr busyWrite; return 1

/-- One `mochi` process on a clean store, from its two files as byte arrays.
On a clean store `walNext` from `.bootO` reaches `.fastRec co cl`, whose report
is the bytes `runProc` hands `make` and whose continuation is
`.serve co.length cl.length`; so `makeA ob lb` stands for
`make ob.toList lb.toList` and the rest of the protocol is `runProc`'s, entered
at `.serve` with the command's batch already in hand. `make` is never asked for
again from there (`walNext` reaches `.recv` only at `.serve`, and this process
answers it once), so the batch is supplied as a constant. -/
def runProcA (makeA : ByteArray → ByteArray → Option Mochi.Crash.Batch × List Action × List ByteArray)
    (ob lb : ByteArray) : IO UInt32 := do
  match makeA ob lb with
  | (none, msgs, hs) => do
    let ok ← performAll msgs
    ckWrite hs
    return codeOf msgs ok
  | (some b, msgs, hs) =>
    -- C27-R-pull-race: the store lock must still be ours before the append, and
    -- what the files hold afterwards must be this batch and nothing else; if it
    -- is not and the store no longer loads, it is rolled back to the lengths it
    -- had before (`Shell.loadsOrRollback`), so no mochi process leaves a store
    -- that does not load
    unless ← stillLocked "command" do return 1
    let code ← runProc (fun _ _ => (some b, msgs, hs)) (.serve ob.size lb.size) (some b, msgs, hs) false
    let (o1, l1) ← Mochi.Shell.storeSizes
    if o1 == ob.size && l1 == lb.size then return code
    unless ← Mochi.Shell.appendedIs ob.size lb.size b do
      unless ← Mochi.Shell.loadsOrRollback ob.size lb.size "this command's own append" do return 1
    return code

/-- `runStore` with the store's bytes as byte arrays (C27-R-client-ux item 1):
`makeA` stands for `make` on the files' bytes -- `runARWUA_eq` for the agent
commands, `runCA_eq` for the rest -- so this decides nothing `runStore` did not.
The list path remains for the store that is not clean, which is the store
recovery has to repair anyway. -/
def runStoreA (makeA : ByteArray → ByteArray → Option Mochi.Crash.Batch × List Action × List ByteArray)
    (make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray) : IO UInt32 := do
  let locked : IO UInt32 := do
    match ← cleanArrays with
    | some (ob, lb) => runProcA makeA ob lb
    | none =>
      -- the store was not clean at boot, so the shell does not hold the batch
      -- here; it can still refuse to leave a store that does not load
      let (o0, l0) ← Mochi.Shell.storeSizes
      unless ← stillLocked "command" do return 1
      let code ← runProc make .bootO (none, [], []) false
      let (o1, l1) ← Mochi.Shell.storeSizes
      if o1 == o0 && l1 == l0 then return code
      unless ← Mochi.Shell.appendedLoads o0 l0 "this command's append" do return 1
      return code
  unless ← storeBusy.get do return ← locked
  let some (co, cl) ← readLockFreeA 200 | do
    (← IO.getStderr).putStr ("error: the store is locked by another process and kept changing " ++
      "while this command read it; try again\n"); return 1
  match makeA co cl with
  | (none, msgs, _) =>
    if printsOnly msgs then return codeOf msgs (← performAll msgs)
    if ← waitLock then return ← locked
    (← IO.getStderr).putStr busyWrite; return 1
  | (some _, _, _) =>
    if ← waitLock then return ← locked
    (← IO.getStderr).putStr busyWrite; return 1

/-- `runStore` for a read-only command whose answer can be a whole string (`mochi forge site`,
`site-inc`): `text co cl` gives the string, written as its UTF-8 bytes (what `perform` writes for
`say s`, without the byte list), or the actions to perform when there is none. As `runProc` and
`runStore`, with no batch and no checkpoint. -/
partial def runProcT (text : Bytes → Bytes → Option String × List Action) :
    Mochi.Crash.Ctl → IO UInt32
  | c =>
    match Mochi.Crash.walNext c with
    | .call x k => do runProcT text (k (← sys x))
    | .emit (.recovered _ _) _ => do
      let some (co, cl) := Mochi.Crash.loadedOf c | return 1
      match text co cl with
      | (some s, _) => do (← IO.getStdout).write s.toUTF8; return 0
      | (none, msgs) => return codeOf msgs (← performAll msgs)
    | .emit (.begin _) k => runProcT text k
    | .emit .ack k => runProcT text k
    | .recv _ => return 0
    | .stop => do
      (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"
      return 1

def runStoreT (text : Bytes → Bytes → Option String × List Action) : IO UInt32 := do
  unless ← storeBusy.get do return ← runProcT text .bootO
  let some (co, cl) ← readLockFree 200 | do
    (← IO.getStderr).putStr ("error: the store is locked by another process and kept changing " ++
      "while this command read it; try again\n"); return 1
  match text co cl with
  | (some s, _) => do (← IO.getStdout).write s.toUTF8; return 0
  | (none, msgs) =>
    if printsOnly msgs then return codeOf msgs (← performAll msgs)
    if ← waitLock then return ← runProcT text .bootO
    (← IO.getStderr).putStr busyWrite; return 1

/-- `runProcT`, the answer any value `out` writes (`mochi forge site --lines`: one line at a time,
`site-inc --lines`: and the cache file). -/
partial def runProcW {α : Type} (out : α → IO Unit) (text : Bytes → Bytes → Option α × List Action) :
    Mochi.Crash.Ctl → IO UInt32
  | c =>
    match Mochi.Crash.walNext c with
    | .call x k => do runProcW out text (k (← sys x))
    | .emit (.recovered _ _) _ => do
      let some (co, cl) := Mochi.Crash.loadedOf c | return 1
      match text co cl with
      | (some a, _) => do out a; return 0
      | (none, msgs) => return codeOf msgs (← performAll msgs)
    | .emit (.begin _) k => runProcW out text k
    | .emit .ack k => runProcW out text k
    | .recv _ => return 0
    | .stop => do
      (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"
      return 1

/-- `runStoreT`, the answer any value `out` writes. -/
def runStoreW {α : Type} (out : α → IO Unit) (text : Bytes → Bytes → Option α × List Action) : IO UInt32 := do
  unless ← storeBusy.get do return ← runProcW out text .bootO
  let some (co, cl) ← readLockFree 200 | do
    (← IO.getStderr).putStr ("error: the store is locked by another process and kept changing " ++
      "while this command read it; try again\n"); return 1
  match text co cl with
  | (some a, _) => do out a; return 0
  | (none, msgs) =>
    if printsOnly msgs then return codeOf msgs (← performAll msgs)
    if ← waitLock then return ← runProcW out text .bootO
    (← IO.getStderr).putStr busyWrite; return 1

/-- Write lines to stdout, each as its UTF-8 bytes, flushing as it goes. -/
def writeLines (ls : List String) : IO Unit := do
  let o ← IO.getStdout
  for l in ls do o.write l.toUTF8
  o.flush

/-- `mochi forge diffs-disk PATHS` (C16-R-disk S1): the site's diffs, one landed change per line,
without loading the store. One read of the store's bytes (`Forge.Site.prep`) gives the change
index, each key's writers, the dependencies and the text owners; the index and dependency
tables go to files that are then mapped, the bytes are dropped, and each change's entry reads
only the maps (`Forge.Site.diffsM_eq`, `diffsDC_eq`: the lines `site --lines` prints after its first, given
PATHS, the live files' paths: `none`, or one `inode<TAB>segment<TAB>...` line per file). -/
def diffsDisk (pmf : String) : IO UInt32 := do
  let err (m : String) : IO UInt32 := do (← IO.getStderr).putStr s!"error: {m}\n"; return 1
  unless ← Fs.pathExists mochiDir do return ← err "no .mochi here (run `mochi init`)"
  let pmText ← Fs.readFile pmf
  let pm : Option (Std.HashMap Nat (List String)) :=
    if pmText.trimAscii.toString == "none" then none else
    some (Mochi.Forge.Site.pathMap ((pmText.splitOn "\n").filterMap fun l =>
      match l.splitOn "\t" with
      | i :: segs => i.toNat?.map (·, segs)
      | [] => none))
  let objF : System.FilePath := System.FilePath.mk mochiDir / "objects"
  let tmp ← IO.FS.createTempDir
  let prepIO : IO (Option (Mochi.Forge.Site.Prep × Nat)) := do
    let lb ← Fs.readBinFile (System.FilePath.mk mochiDir / "log")
    let ob ← Fs.readBinFile objF
    -- `prepB` is `prep`, decoding without lists (`Forge.Site.prepB_eq`)
    let P := Mochi.Forge.Site.prepB ob lb
    let sp := Mochi.Disk.spanRows 0 P.deps
    let fd := Mochi.Disk.flatDeps P.deps
    let ok := Mochi.Forge.Site.fitsB (Mochi.Disk.ixCells P.ix) && decide ((Mochi.Disk.ixCells P.ix).length < 256 ^ 8) &&
      Mochi.Forge.Site.fitsB (Mochi.Disk.ixCells sp) && decide ((Mochi.Disk.ixCells sp).length < 256 ^ 8) &&
      Mochi.Forge.Site.fitsB fd
    unless ok do return none
    Fs.writeBinFile (tmp / "ix") (Mochi.Disk.encIx P.ix)
    Fs.writeBinFile (tmp / "dx") (Mochi.Disk.encIx sp)
    Fs.writeBinFile (tmp / "ex") (Mochi.Disk.encTM Mochi.Disk.tabMagic fd)
    return some (P, ob.size)
  let some (P, osz) ← prepIO | do Fs.removeDirAll tmp; err "a table cell does not fit in 64 bits"
  let om ← Mochi.Disk.Mmap.open objF.toString
  let xm ← Mochi.Disk.Mmap.open (tmp / "ix").toString
  let dx ← Mochi.Disk.Mmap.open (tmp / "dx").toString
  let ex ← Mochi.Disk.Mmap.open (tmp / "ex").toString
  Fs.removeDirAll tmp
  unless om.size == osz do return ← err "the store changed while it was read; run again"
  unless Mochi.Forge.Site.checksOK P xm dx ex do
    return ← err "the store order or the text order check failed"
  let V := Mochi.Forge.Site.diskV om xm dx ex P.W P.own.rows
  let isMain := (Std.HashSet.ofList P.main).contains
  -- pages share their writers' decoded line ops (at most `cap` changes) and their owners' texts
  -- (emptied past `capT` texts) through caches, and each file's placed state (at most `capP` files)
  -- (`Forge.Site.diffsDC_eq`: the same pages)
  let cap := ((← IO.getEnv "MOCHI_DISK_CACHE").bind String.toNat?).getD 4000
  let capT := ((← IO.getEnv "MOCHI_DISK_TEXTS").bind String.toNat?).getD 500000
  let capP := ((← IO.getEnv "MOCHI_DISK_FILES").bind String.toNat?).getD 4000
  let out ← IO.getStdout
  let mut c : Mochi.Forge.Site.CacheS := ⟨{}, {}, 0, {}⟩
  for i in Mochi.Disk.orderM xm do
    if isMain i then
      let r := Mochi.Forge.Site.step V pm cap capT capP c i
      c := r.1
      if let some j := r.2 then
        out.write (Mochi.Forge.Site.lineSF j).toUTF8
  out.flush
  return 0

/-- `mochi forge head-disk` (C16-R-disk S2): the site's head line up to its diffs, read from the
store's files a key at a time (`Forge.HeadRun`), never loading the store: what it prints starts
`site --lines`' first line (`Forge.HeadRun.headDisk_prefix`). With `hist`, `histories-path-disk`
(S3): `histories-path`'s answer from the same reads (`Forge.HeadRun.histDisk_eq`). With `site`,
`site-disk --no-flags --lines` (S4): all of `site --no-flags --lines`, the head line from
`Forge.HeadRun.headAll` (`headAll_line`) and then each landed change's diff as `diffs-disk` prints
them, with the live files' paths from the head tree (`diffsM_eq`). -/
def headDiskM (hist : Bool) (site : Bool := false) (noFlags : Bool := true)
    (cache : ForgeSite.Cache := ForgeSite.empty) (assets : Option System.FilePath := none) : IO UInt32 := do
  let start ← IO.monoMsNow
  let err (m : String) : IO UInt32 := do (← IO.getStderr).putStr s!"error: {m}\n"; return 1
  unless ← Fs.pathExists mochiDir do return ← err "no .mochi here (run `mochi init`)"
  let objF : System.FilePath := System.FilePath.mk mochiDir / "objects"
  let tmp ← IO.FS.createTempDir
  let prepIO : IO (Option (ForgeSite.Setup × Nat)) := do
    let lb ← Fs.readBinFile (System.FilePath.mk mochiDir / "log")
    let ob ← Fs.readBinFile objF
    let np := ((← IO.getEnv "MOCHI_DISK_PREP").bind String.toNat?).getD 8
    let setup ← ForgeSite.prepare cache np ob lb
    let P := setup.P
    let sp := Mochi.Disk.spanRows 0 P.deps
    let fd := Mochi.Disk.flatDeps P.deps
    let ok := Mochi.Forge.Site.fitsB (Mochi.Disk.ixCells P.ix) && decide ((Mochi.Disk.ixCells P.ix).length < 256 ^ 8) &&
      Mochi.Forge.Site.fitsB (Mochi.Disk.ixCells sp) && decide ((Mochi.Disk.ixCells sp).length < 256 ^ 8) &&
      Mochi.Forge.Site.fitsB fd
    unless ok do return none
    Fs.writeBinFile (tmp / "ix") (Mochi.Disk.encIx P.ix)
    Fs.writeBinFile (tmp / "dx") (Mochi.Disk.encIx sp)
    Fs.writeBinFile (tmp / "ex") (Mochi.Disk.encTM Mochi.Disk.tabMagic fd)
    return some (setup, ob.size)
  let some (setup, osz) ← prepIO | do Fs.removeDirAll tmp; err "a table cell does not fit in 64 bits"
  let P := setup.P
  let cache := setup.cache
  ForgeSite.mark s!"{setup.added}/{P.ix.length} objects" start
  let om ← Mochi.Disk.Mmap.open objF.toString
  let xm ← Mochi.Disk.Mmap.open (tmp / "ix").toString
  let dx ← Mochi.Disk.Mmap.open (tmp / "dx").toString
  let ex ← Mochi.Disk.Mmap.open (tmp / "ex").toString
  Fs.removeDirAll tmp
  unless om.size == osz do return ← err "the store changed while it was read; run again"
  unless Mochi.Forge.Site.checksOK P xm dx ex do
    return ← err "the store order or the text order check failed"
  let t0 ← IO.monoMsNow
  let L := Mochi.Disk.orderM xm
  let pos := Mochi.Impl.Agent.posMap L
  let A := Mochi.Impl.Agent.ancRows (Mochi.Disk.depsAtM dx ex) (fun d => pos[d]?) L
  let pb := Mochi.Impl.Agent.pastBits A (fun d => pos[d]?)
  let get := Mochi.Disk.changeAtMS om xm
  let H : Mochi.Forge.HeadRun.HeadV := ⟨get, L, P.main, fun p => P.W.getD p [], pb, P.own.rows⟩
  let errS ← IO.getStderr
  errS.putStr s!"head-disk: ancestry {(← IO.monoMsNow) - t0} ms\n"
  let V := Mochi.Forge.Site.diskV om xm dx ex P.W P.own.rows
  let small := {H with get := fun i => setup.summaries[i]?}
  let X := Mochi.Forge.HeadRun.headInD small.get L (Mochi.Disk.depsAtM dx ex) P.main (P.W.toList.map (·.1))
  if hist then
    -- `Forge.HeadRun.histPD`: `histories-path`'s answer (`HeadRun.histDisk_eq`)
    let out ← IO.getStdout
    out.putStr (Mochi.Forge.HeadRun.histPD small X)
    out.flush
    errS.putStr s!"histories-path-disk: done {(← IO.monoMsNow) - t0} ms\n"
    return 0
  let cap := ((← IO.getEnv "MOCHI_DISK_CACHE").bind String.toNat?).getD 4000
  let capT := ((← IO.getEnv "MOCHI_DISK_TEXTS").bind String.toNat?).getD 500000
  if site then
    -- the landings' flags as `flagsK` gives them: the kept table if it is this store's
    -- (`Forge.HeadRun.tabFor_M`), else none with --no-flags; never the replay
    let kept ← do
      let f : System.FilePath := ".mochi-flags"
      if ← Fs.pathExists f then pure (some (← Fs.readFile f)) else pure none
    let lb ← Fs.readBinFile (System.FilePath.mk mochiDir / "log")
    let fl ← match Mochi.Forge.HeadRun.tabForM lb.toList P.main kept with
      | some rows => pure (some (Mochi.Forge.Site.landT P.main rows))
      | none =>
        if noFlags then pure none
        else return 3
    let T := Mochi.Forge.HeadTree.treeDB small.get H.pb (Mochi.Forge.HeadRun.mainW H [])
    let some tree := Mochi.Impl.TreeK.flatten ⟨T⟩ | return 3
    let fs := Mochi.Impl.liveFiles T tree
    let pm := some (Mochi.Forge.Site.pathMap fs)
    ForgeSite.mark "tree" start
    unless ← ForgeSite.head cache H small V X cap capT fl T fs assets start do return 3
    let out ← IO.getStdout
    -- the diffs, as `diffs-disk` prints them (`Forge.Site.diffsM_eq`, `diffsDC_eq`), with the live
    -- files' paths from the head tree (`Forge.HeadRun.files_treeH`: `Repo.files`)
    let capP := ((← IO.getEnv "MOCHI_DISK_FILES").bind String.toNat?).getD 4000
    let isMain := (Std.HashSet.ofList P.main).contains
    -- (`Forge.Site.diffsDCP_eq`: the past as the ancestor bits, one lookup, not a fold per change,
    -- and each page's change decoded once; `stepH_eq`: each file's hunk rows in two passes;
    -- `diffsDCG_eq`: the owners' texts kept in two generations, the old one read before decoding).
    -- The main changes are cut into `MOCHI_DISK_JOBS` parts (`cutN_flatten`), each written by its
    -- own worker from empty caches to a file, and the files copied out in the parts' order: the
    -- pages are the whole pass's (`Forge.Site.diffsDCP_split`).
    let requested ← IO.getEnv "MOCHI_DISK_JOBS"
    let jobs := if cache.enabled then 1 else (requested.bind String.toNat?).getD 1
    let missing ← IO.mkRef 0
    let part (l : List Mochi.ChangeId) (h : IO.FS.Stream) : IO Unit := do
      let mut c : Mochi.Forge.Site.CacheS × Std.HashMap Mochi.ChangeId (Std.HashMap Nat ByteArray) :=
        (⟨{}, {}, 0, {}⟩, {})
      for i in l do
        let key := ForgeSite.diffKey small.get pm i
        let line ← match ← cache.get key with
          | some b => pure b
          | none =>
            let r := Mochi.Forge.Site.stepG V H.pb pm cap capT capP c i
            c := r.1
            let some j := r.2 | throw (IO.userError "missing forge change")
            if jobs ≤ 1 then missing.modify (· + 1)
            pure (Mochi.Forge.Site.lineSF j).toUTF8
        cache.put key line
        h.write line
    let parts := Mochi.Forge.Site.cutN (max jobs 1) (L.filter isMain)
    if parts.length ≤ 1 then
      part (L.filter isMain) out
    else
      let dir ← IO.FS.createTempDir
      try
        let ts ← parts.zipIdx.mapM fun (l, k) => IO.asTask (prio := .dedicated) do
          let f := dir / s!"part{k}"
          IO.FS.withFile f .write fun h => part l (IO.FS.Stream.ofHandle h)
          pure f
        for t in ts do
          let f ← IO.ofExcept (← IO.wait t)
          IO.FS.withFile f .read fun h => do
            repeat
              let b ← h.read (1048576 : USize)
              if b.isEmpty then break
              out.write b
          Fs.removeFile f
      finally
        Fs.removeDirAll dir
    out.flush
    let count ← missing.get
    ForgeSite.mark (if jobs ≤ 1 then s!"{count} diffs" else "diffs") start
    return 0
  -- `Forge.HeadRun.headStrD`: the start of `site --lines`' head line (`HeadRun.headDisk_prefix`, with
  -- `prepB_eq`; its one open hypothesis is C27-S3's `headFold_eq` at line keys)
  let out ← IO.getStdout
  out.putStr (Mochi.Forge.HeadRun.headStrD H V X cap capT)
  out.flush
  errS.putStr s!"head-disk: done {(← IO.monoMsNow) - t0} ms\n"
  return 0


def headDisk : IO UInt32 := headDiskM false

/-- `mochi forge QUERY`: one read-only process of the store protocol. Its
`make` runs `Forge.Fast.serveC` as `shellServe` does: through the checkpoint
`.mochi/head` without the objects first, with them if asked
(`Forge.Fast.serveC_eq`: it prints exactly `Forge.Api.serve`, which never has a
batch, `Forge.Api.forge_readonly`). -/
def forge (qs : List String) : IO UInt32 := do
  -- `mochi forge site` (C16): everything the viewer shows, through the checkpoint path;
  -- `serveSitePS` is `serveSiteC` (`Forge.Site.serveSitePS_eq`, `serveSitePB_eq`, `serveSiteP_eq`, `serveSiteK_eq`): the thin store
  -- (no op's past), each change's past computed once, written paths as sets, line ops grouped by
  -- path, each file's history placed once along its writers (`Forge/SitePl.lean`), and the
  -- landings' flags from mochid's kept table (`.mochi-flags`, C27-M (b)) when it is this log's,
  -- else by replaying the full store. `--no-flags` skips that replay (`landings` null) when
  -- there is no table, for stores whose full expansion does not fit.
  -- The kept flags table, if mochid left one here (read as data: `Forge.Site.tabFor` checks it)
  let readKept : IO (Option String) := do
    let f : System.FilePath := ".mochi-flags"
    if ← Fs.pathExists f then pure (some (← Fs.readFile f)) else pure none
  -- `mochi forge histories-path` (C16-R-follow): every live path's full history, following the path
  -- across delete and re-create (`Remote.HistoriesPR.text_eq`: `Views.historiesP`)
  if let ["diffs-disk", pmf] := qs then return ← diffsDisk pmf
  if qs == ["head-disk"] then return ← headDisk
  -- `mochi forge histories-path-disk` (C16-R-disk S3): `histories-path`'s answer from the store's
  -- files, never loading the store (`Forge.HeadRun.histDisk_eq`)
  if qs == ["histories-path-disk"] then return ← headDiskM true
  -- `mochi forge site-disk [--no-flags] --lines` (C16-R-disk S4): `site [--no-flags] --lines` from the
  -- store's files, never loading the store (`Forge.HeadRun.headAll_line`, `Forge.Site.diffsM_eq`)
  if qs == ["site-disk", "--no-flags", "--lines"] then return ← headDiskM false true true
  if qs == ["site-disk", "--lines"] then return ← headDiskM false true false
  if qs == ["histories-path"] then
    unless ← Fs.pathExists mochiDir do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    let ck := (← readArr (inStore Mochi.Crash.headF)).toList
    let text : Bytes → Bytes → Option String × List Action := fun co cl =>
      let r := match Mochi.Remote.HistoriesPR.serveText ck cl none with
        | (none, [.needObjects]) => Mochi.Remote.HistoriesPR.serveText ck cl (some co)
        | r => r
      (r.1, r.2.filterMap fun a => match a with | .act x => some x | _ => none)
    return ← runStoreT text
  let opt := fun (name : String) => (qs.dropWhile (· != name))[1]?
  let incLines := qs.head? == some "site-inc" && qs.contains "--lines"
  if incLines then
    let some dest := opt "--cache-out" | do
      (← IO.getStderr).putStr "error: site-inc --lines needs --cache-out FILE\n"; return 2
    let assets := (opt "--assets-out").map System.FilePath.mk
    -- The mapped answer needs a clean tree and either kept flags or --no-flags.
    -- Leave the existing site query responsible for conflict sides and replay.
    let rc ← ForgeSite.withCache (opt "--cache") dest fun cache =>
      headDiskM false true (qs.contains "--no-flags") cache assets
    if rc != 3 then return rc
  if incLines || qs == ["site", "--lines"] || qs == ["site", "--no-flags", "--lines"] then
    let kept ← readKept
    let serve := Mochi.Forge.Site.siteLinesG (Mochi.Forge.Site.hunkRowsF 3) (qs.contains "--no-flags") kept
    unless ← Fs.pathExists mochiDir do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    let ck := (← readArr (inStore Mochi.Crash.headF)).toList
    let text : Bytes → Bytes → Option (List String) × List Action := fun co cl =>
      let r := match serve ck cl none with
        | (none, [.needObjects]) => serve ck cl (some co)
        | r => r
      (r.1, r.2.filterMap fun a => match a with | .act x => some x | _ => none)
    return ← runStoreW writeLines text
  if qs == ["site"] || qs == ["site", "--no-flags"] then
    let kept ← readKept
    -- `siteTextG (hunkRowsF 3)` answers `siteJTH (hunkRows 3)`: each change's diff as hunks with
    -- 3 lines of context (C16-R-scale (b), Kiran 2026-12-10; `Forge.Site.siteTextG_eq`,
    -- `hunkRowsF_eq`, `hunkS_chg`). Before (b), the answer was `siteTextF`:
    -- `siteTextF` is `siteTextT` (`Forge.Site.siteTextF_eq`, the answer written faster),
    -- `siteTextT` is `siteTextD` (`Forge.Site.siteTextT_eq`, the ids before the cursor as a set),
    -- `siteTextD` is `siteText` (`Forge.Site.siteTextD_eq`, cursor placement), which is
    -- `serveSitePS`'s answer as a string (`Forge.Site.serveSitePS_text`)
    let serve := Mochi.Forge.Site.siteTextG (Mochi.Forge.Site.hunkRowsF 3) (qs != ["site"]) kept
    unless ← Fs.pathExists mochiDir do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    let ck := (← readArr (inStore Mochi.Crash.headF)).toList
    let text : Bytes → Bytes → Option String × List Action := fun co cl =>
      let r := match serve ck cl none with
        | (none, [.needObjects]) => serve ck cl (some co)
        | r => r
      (r.1, r.2.filterMap fun a => match a with | .act x => some x | _ => none)
    return ← runStoreT text
  -- The non-lines JSON interface keeps the public cache described in SiteI.
  -- `mochi forge site-inc [--no-flags] [--cache FILE]` (C16-R-scale): the site answer and every
  -- landed change's diff lines (`{"site": .., "cache": ..}`), reusing FILE's lines (a previous
  -- answer's "cache") where `Forge.Site.checkB` shows they still hold (`siteIncJF_eq`, `serveSiteIncFB_eq`, `serveSiteIncFS_eq`)
  if qs.head? == some "site-inc" then
    let rest := qs.drop 1
    let noFlags := rest.contains "--no-flags"
    let kept ← readKept
    let cacheFile := match rest.dropWhile (· != "--cache") with
      | _ :: f :: _ => some f
      | _ => none
    unless ← Fs.pathExists mochiDir do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    let prev ← match cacheFile with
      | some f => do
        if ← Fs.pathExists f then
          pure (Mochi.Forge.Json.parse (← Fs.readFile f).toList)
        else pure none
      | none => pure none
    let ck := (← readArr (inStore Mochi.Crash.headF)).toList
    -- `siteIncTextG (hunkRowsF 3)`: the site part as hunks (`Forge.Site.siteIncTextG_eq`,
    -- `siteIncJFG_eq`); the cache keeps whole rows. Before (b):
    -- `siteIncTextF` is `siteIncTextT` (`Forge.Site.siteIncTextF_eq`), which is `siteIncTextD`
    -- (`Forge.Site.siteIncTextT_eq`), which is `siteIncText`
    -- (`Forge.Site.siteIncTextD_eq`), which is `serveSiteIncFS`'s
    -- answer as a string (`Forge.Site.serveSiteIncFS_text`)
    let text : Bytes → Bytes → Option String × List Action := fun co cl =>
      let r := match Mochi.Forge.Site.siteIncTextG (Mochi.Forge.Site.hunkRowsF 3) noFlags kept prev ck cl none with
        | (none, [.needObjects]) => Mochi.Forge.Site.siteIncTextG (Mochi.Forge.Site.hunkRowsF 3) noFlags kept prev ck cl (some co)
        | r => r
      (r.1, r.2.filterMap fun a => match a with | .act x => some x | _ => none)
    return ← runStoreT text
  let some q := Mochi.Forge.Api.parseQuery qs | do
    (← IO.getStderr).putStr Mochi.Forge.Api.usage; return 2
  unless ← Fs.pathExists mochiDir do
    (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  let ck := (← readArr (inStore Mochi.Crash.headF)).toList
  let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
    -- `serveCE`, not `serveC`: a query read off main's flattened tree fails when
    -- main has no flattening, instead of answering null or empty as if it did
    -- (`Forge.Fast.serveCE_eq_serveC`: it is `serveC` wherever main flattens).
    let acts := match Mochi.Forge.Fast.serveCE q ck cl none with
      | [.needObjects] => Mochi.Forge.Fast.serveCE q ck cl (some co)
      | acts => acts
    let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
    let (b, m) := Mochi.Crash.batchOf plain
    (b, m, [])
  runStore make

/-- **C27-R-modes-land, the shell's half.** What the walk reports about modes: one
`(path, kind)` for every workspace file whose mode is not a plain file -- the executable
bit, and a symlink. Reading a mode is no more in the `Action` vocabulary than setting one
(docs/TCB.md, next to `applyModes`), so it is two `find` runs over the workspace, `.mochi`
pruned, each printing paths one per line; everything else the landing decides itself, by
comparing what this says with the modes the store's own tree carries (`modeOpsFor`).
`none` -- any command that does not land -- means "not reported", and nothing changes. -/
def walkModes (dir : String) (strict : Bool := false) : IO (List (List String × Mochi.Tree.Kind)) := do
  let run (args : Array String) : IO (List (List String)) := do
    let out ← IO.Process.output
      -- C31-R-refresh-clears-untracked-exec: the parentheses are LOAD-BEARING. `find` binds
      -- juxtaposition tighter than `-o`, so without them `-prune` attaches to `__pycache__`
      -- ALONE: `.mochi`, `.git` and `.lake` matched but were never pruned, find descended into
      -- them, and every executable under `spec/.lake/build/bin` was observed as a workspace
      -- mode edit. The restore half then "restored" those untracked binaries to plain, i.e.
      -- `chmod -x`, which is how mochi, mochid and leanfacts kept losing the exec bit -- and
      -- `run_all.sh` then reported "leanfacts did not build" and refused to run the suite.
      -- Measured on this worktree: the unparenthesised form observes 3 files under .lake, the
      -- parenthesised form observes 0.
      { cmd := "find",
        args := #[dir, "("] ++ #["-name", ".mochi", "-o", "-name", ".git", "-o", "-name", ".lake",
          "-o", "-name", "__pycache__"] ++ #[")", "-prune", "-o"] ++ args ++ #["-print"],
        stdin := .null }
    if out.exitCode != 0 then
      if strict then throw (IO.userError s!"cannot read file modes under {dir} (find exited {out.exitCode})")
      return []
    let mut ps := []
    for line in out.stdout.splitOn "\n" do
      let rel : String := if line.startsWith (dir ++ "/") then (line.drop (dir.length + 1)).toString
        else ""
      if rel.isEmpty then continue
      if (rel.splitOn "/").contains ".mochi" then continue
      ps := (rel.splitOn "/") :: ps
    return ps
  let links ← run #["-type", "l"]
  let exes ← run #["-type", "f", "-perm", "-u+x"]
  return (links.map fun p => (p, Mochi.Tree.Kind.link)) ++ (exes.map fun p => (p, Mochi.Tree.Kind.exe))

/-- The `WS/.mochi/modes` lines as (kind, workspace-relative path). The mode is the first
token, so a path may contain spaces. -/
def parseModes (txt : String) : List (String × String) :=
  (txt.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | [] => none
    | kind :: rest =>
      let rel := " ".intercalate rest
      if rel.isEmpty then none else some (kind, rel)

/-- The modes file as it stands, empty when there is none (a workspace being created). -/
def readModes (dir : String) : IO String := do
  let p := dir ++ "/.mochi/modes"
  if ← Fs.pathExists p then Fs.readFile p else pure ""

/-- Attach the same baseline the shell uses for refresh. Its namespace is
pruned by both walks. A client without a modes file reports just the walk. -/
def landModeInput (dir : String) : IO (List (List String × Mochi.Tree.Kind)) := do
  let current ← walkModes dir true
  unless ← Fs.pathExists (Mochi.Impl.Agent.modesFile dir) do return current
  let old := Mochi.Impl.Agent.ModeBasis.fromLines (parseModes (← readModes dir))
  return current ++ Mochi.Impl.Agent.ModeBasis.metadata old

/-- The status check has already examined the tree unless discard was
explicit. Removal needs only the workspace base and clock. -/
private def removeInputB (ws : String) : IO Mochi.Remote.InputB := do
  let dir := Mochi.Impl.Agent.wsDir ws
  let base ← readArr (Mochi.Impl.Agent.baseFile dir)
  let now ← Std.Time.Timestamp.now
  return Mochi.Remote.RemoveInput.make base now.toMillisecondsSinceUnixEpoch.toInt.toNat

/-- `walk` with each file's bytes as a `ByteArray` (C31-G5): the same files in the same order. -/
partial def walkB (root : System.FilePath) (rel : List String) : IO (List (List String × ByteArray)) := do
  let dir := rel.foldl (· / ·) root
  let mut out : Array (List String × ByteArray) := #[]
  for e in ← Fs.readDir dir do
    match (← Fs.symlinkMetadata e.path).type with
    | .dir => if !skipDir e.fileName then out := out ++ (← walkB root (rel ++ [e.fileName])).toArray
    | .symlink =>
      if skipDir e.fileName then pure () else
      match ← readLinkTarget e.path.toString with
      | some t => out := out.push (rel ++ [e.fileName], t.toUTF8)
      | none => pure ()
    | .file => out := out.push (rel ++ [e.fileName], ← Fs.readBinFile e.path)
    | _ => pure ()
  return out.toList

/-- Sample the proposal once. The checker reads the checked root and submitted
files. The submitting process supplies no policy, fact tables or receipt. -/
def agentInputB (cmd : Mochi.Impl.Agent.ACmd) : IO Mochi.Remote.InputB := do
  if let .wsRm ws _ := cmd then return ← removeInputB ws
  let mut inp : Mochi.Remote.InputB := {}
  if let some d := cmd.dir? then
    if ← Fs.isDir d then
      let captured ← match cmd with
        | .land .. | .resolve .. | .refresh .. => ReadHook.capturedReads d
        | _ => pure none
      let reads ← match captured with
        | some (rs, _) => pure (String.join (rs.map fun r => "/".intercalate r ++ "\n")).toUTF8
        | none => readArr (Mochi.Impl.Agent.readsFile d)
      if let .land .. := cmd then
        Mochi.Shell.Telemetry.put "reads" (reads.foldl (fun n c => if c == 10 then n + 1 else n) 0)
        Mochi.Shell.Telemetry.put "hook" (if captured.isSome then 1 else 0)
      let base ← readArr (Mochi.Impl.Agent.baseFile d)
      let files ← walkB d []
      let imports ← if ← Fs.pathExists (Mochi.Impl.Agent.importsFile d) then
          readArr (Mochi.Impl.Agent.importsFile d)
        else pure (Mochi.Impl.Agent.HeaderGraph.render (Mochi.Impl.Agent.HeaderGraph.headerGraphB files)).toByteArray
      let mark := match captured with | some (_, m) => m | none => ""
      -- C27-R-modes-land: a landing carries the walk's modes, so a bit changed in the
      -- workspace (or carried onto a rename's new key) lands as a mode op
      let modes ← match cmd with
        | .land .. | .resolve .. => do pure (some (← landModeInput d))
        | _ => pure none
      inp := { inp with files, base, reads, modes, mark, imports }
  let now ← Std.Time.Timestamp.now
  return { inp with now := now.toMillisecondsSinceUnixEpoch.toInt.toNat }

/-- Status needs the exact files and base, without constructing the import
graph or reading gate/capture metadata (`StatusInput.status_eq`). -/
def statusInputB (ws : String) : IO Mochi.Remote.InputB := do
  let dir := Mochi.Impl.Agent.wsDir ws
  unless ← Fs.isDir dir do return {}
  let base ← readArr (Mochi.Impl.Agent.baseFile dir)
  let files ← walkB dir []
  return Mochi.Remote.StatusInput.make files base

/-- The shared refresh context is captured before dispatch (and before the store
lock), with the status command that classified the edits. The modes file remains
the NEW BASE's baseline, never a record of edits. -/
initialize refreshModeContext : IO.Ref
    (Option (List (String × Mochi.Impl.Agent.RefreshModePolicy.Mode) ×
      List (String × Mochi.Impl.Agent.RefreshModePolicy.File) ×
      IO IO.Process.Output)) ← IO.mkRef none

/-- Of `paths`, those the refreshed workspace holds and main does not. The modes
file names no plain file, so it cannot tell a dropped mode from a removed file. -/
def modesRemoved (status : IO IO.Process.Output) (paths : List String) :
    IO (Std.HashSet String) := do
  if paths.isEmpty then return {}
  let r ← status
  let some j := if r.exitCode == 0 then Mochi.Forge.Json.parse r.stdout.trimAscii.toString.toList else none
    | throw (IO.userError s!"refreshed, but cannot tell whether main changed the mode or removed {", ".intercalate paths}: check it before landing")
  return Std.HashSet.ofList (Mochi.Impl.Agent.WsRemove.paths (some j) "added")

/-- No mode operation may follow an obstructing ancestor, including a symlink. -/
def modeParentsBlocked (dir rel : String) : IO Bool := do
  let mut parentPath := dir
  for part in (rel.splitOn "/").dropLast do
    parentPath := parentPath ++ "/" ++ part
    match ← symlinkKind parentPath with
    | none | some .dir => pure ()
    | _ => return true
  return false

/-- Apply the `next` modes for untouched paths, and the proved preservation
policy for touched paths. `removed` are the touched paths main no longer has. Link bytes are always their target, never read through.
Filesystem calls and status decoding are the existing trusted shell boundary. -/
def applyModeEdits (dir : String)
    (base : List (String × Mochi.Impl.Agent.RefreshModePolicy.Mode))
    (next : List (String × Mochi.Impl.Agent.RefreshModePolicy.Mode))
    (kept : List (String × Mochi.Impl.Agent.RefreshModePolicy.File))
    (removed : Std.HashSet String) : IO Unit := do
  let bm := Mochi.Impl.Fast.firstMap base
  let km := Mochi.Impl.Fast.firstMap kept
  let nm := Mochi.Impl.Fast.firstMap next
  let mut exes : Array String := #[]
  let mut unexes : Array String := #[]
  let mut recovery : Option String := none
  let mut unlinked : Array String := #[]
  let checked (cmd : String) (args : Array String) : IO Unit := do
    let r ← IO.Process.output {cmd, args, stdin := .null}
    unless r.exitCode == 0 do throw (IO.userError s!"mode application failed: {cmd}: {r.stderr}")
  let setMode (f : String) (m : Mochi.Impl.Agent.RefreshModePolicy.Mode) : IO Unit := do
    match m with
    | .link =>
      match ← symlinkKind f with
      | some .symlink => pure ()
      | _ =>
        let b ← Fs.readBinFile f
        let some target := String.fromUTF8? b
          | throw (IO.userError s!"cannot represent symlink target at {f}")
        if target.isEmpty || target.contains '\x00' then
          throw (IO.userError s!"cannot represent symlink target at {f}")
        -- Rename a finished link into place, so a refused target loses no bytes.
        let tmp := dir ++ "/.mochi/link"
        if (← symlinkKind tmp).isSome then Fs.removeFile tmp
        checked "ln" #["-s", "--", target, tmp]
        Fs.rename tmp f
    | _ =>
      match ← symlinkKind f with
      | some .symlink =>
        let some target ← readLinkTarget f
          | throw (IO.userError s!"cannot read symlink target at {f}")
        Fs.removeFile f
        writeFileR f target.toUTF8 2
      | _ => pure ()
  for rel in Mochi.Impl.Agent.RefreshModePolicy.paths base next kept do
    let f := dir ++ "/" ++ rel
    let k := km[rel]?
    let old := bm[rel]?.getD .plain
    let main := if removed.contains rel then old else nm[rel]?.getD .plain
    let desired := (k.map (Mochi.Impl.Agent.RefreshModePolicy.settle old main)).getD main
    let mut blocked ← modeParentsBlocked dir rel
    let kind ← if blocked then pure none else symlinkKind f
    match kind with
    | some .dir | some .other => blocked := true
    | _ => pure ()
    -- A byte merge can produce an unrepresentable link target. Preserve the
    -- complete observed version rather than throw away either side.
    if !blocked && desired == .link then
      if let some .file := kind then
        let b ← Fs.readBinFile f
        blocked := match String.fromUTF8? b with
          | none => true
          | some t => t.isEmpty || t.contains '\x00' || t.utf8ByteSize ≥ 4096
        if blocked && k.any (·.mode != .link) then unlinked := unlinked.push rel
    let post := kind.map fun _ =>
      (⟨ByteArray.empty, .plain⟩ : Mochi.Impl.Agent.RefreshModePolicy.File)
    let op := Mochi.Impl.Agent.RefreshModePolicy.plan k old main post blocked
    let mut applied : Option (String × Mochi.Impl.Agent.RefreshModePolicy.Mode) := none
    match op with
    | .skip => pure ()
    | .setMode m => setMode f m; applied := some (f, m)
    | .restore old =>
      if let some parent := (f : System.FilePath).parent then Fs.createDirAll parent
      writeFileR f old.bytes 2
      setMode f old.mode
      applied := some (f, old.mode)
    | .recover old =>
      let root ← match recovery with
        | some p => pure p
        | none => do
          let stem := dir ++ "/.mochi/conflicts/workspace-modes-" ++ toString (← IO.monoMsNow)
          let mut p := stem
          let mut n := 0
          while (← symlinkKind p).isSome do
            n := n + 1
            p := stem ++ "-" ++ toString n
          Fs.createDirAll p
          recovery := some p
          pure p
      let copy := root ++ "/" ++ rel
      if let some parent := (copy : System.FilePath).parent then Fs.createDirAll parent
      writeFileR copy old.bytes 2
      setMode copy old.mode
      applied := some (copy, old.mode)
      (← IO.getStderr).putStr s!"kept workspace mode edit: {copy} (original path obstructed or link target changed)\n"
    if let some (p, m) := applied then
      if m == .exe then exes := exes.push p
      else if m == .plain then unexes := unexes.push p
  let batched (flag : String) (paths : List String) : IO Unit := do
    let mut rest := paths
    while !rest.isEmpty do
      let chunk := rest.take 200
      rest := rest.drop 200
      -- BSD chmod treats "--" after the mode as a filename. Protect
      -- leading dashes with a relative prefix on both platforms.
      let safe := chunk.map fun path => if path.startsWith "-" then "./" ++ path else path
      checked "chmod" (#[flag] ++ safe.toArray)
  batched "+x" exes.toList
  -- A bare "-x" obeys the umask: under 077 it fails and leaves the other bits set.
  batched "a-x" unexes.toList
  unless unlinked.isEmpty do
    throw (IO.userError s!"refreshed, but main made {", ".intercalate unlinked.toList} a symbolic link and your edited bytes cannot be a link target. Your version is in {recovery.getD ""}. Replace the path with the link you want before landing, or landing will undo main's change")

def applyModes (dir : String) (before : String := "") : IO Unit := do
  let (base, kept, status) := (← refreshModeContext.get).getD
    (Mochi.Impl.Agent.RefreshModePolicy.decodeModes (parseModes before), [],
      throw (IO.userError "no workspace status"))
  let next := Mochi.Impl.Agent.RefreshModePolicy.decodeModes (parseModes (← readModes dir))
  let bm := Mochi.Impl.Fast.firstMap base
  let nm := Mochi.Impl.Fast.firstMap next
  let removed ← modesRemoved status (kept.filterMap fun (p, f) =>
    if f.mode != .plain && bm[p]? == some f.mode && nm[p]?.isNone then some p else none)
  applyModeEdits dir base next kept removed

/-! Default text uses the structured reply. Free-form intents can contain
newlines, forged item headers or the phrase a watcher is looking for. -/
namespace ConflictView
open Mochi.Impl.Agent Mochi.Impl.Agent.NextAction
open Mochi.Impl.Agent.Workspaces (strF numF field)
open Mochi.Forge.Json (J)

def brief (all : Bool) : ACmd → Bool
  | .conflicts false => !all
  | _ => false

def line (s : String) := (s.replace "\r" "\\r").replace "\n" "\\n"

def summary (j : J) : List String :=
  let id := (strF j "id").getD "?"
  let path := (strF j "path").getD "?"
  match strF j "kind" with
  | some "file" => [s!"{id} conflicted file: {path}"]
  | some "tree" => [s!"{id} tree conflict: {path}"]
  | some "dropped" =>
    [s!"{id} dropped edits: {path} (inspect with mochi conflicts --all)"] ++
      (arrF j "lines").flatMap fun group => match group with
        | .arr xs => (strs xs).map ("  + " ++ ·)
        | _ => []
  | _ =>
    let n := (numF j "change").getD 0
    let paths := ((arrF j "stale").flatMap (strsF · "paths")).eraseDups
    let extra := if paths.length > 3 then s!" (+{paths.length - 3} more)" else ""
    [s!"{id} flagged: change {n} (by {(strF j "workspace").getD "?"}): {" ".intercalate (strsF j "flags")}; open"] ++
      openByLine n (strsF j "open_by") ++
      (if paths.isEmpty then [] else [s!"  review: {", ".intercalate (paths.take 3)}{extra}"])

def render (items : List J) : List Action :=
  let live := items.filter (fun j => boolF j "open" == some true)
  let hidden := items.length - live.length
  let lines := (live.flatMap summary).map line ++
    (if live.isEmpty then ["nothing to resolve"] else
      ["before resolving, run mochi refresh NAME, inspect the changes and rerun tests."]) ++
    (if hidden == 0 then [] else [s!"{hidden} resolved flag(s) hidden; `mochi conflicts --all` shows them"])
  [say ("\n".intercalate lines ++ "\n"), .exit exitOk]

def present (short : Bool) (acts : List Action) : List Action := Id.run do
  if !short then return acts
  let [.out bytes, .exit code] := acts | return acts
  if code != exitOk && code != exitOpen then return acts
  let bad := failA false "invalid conflicts report"
  let some j := Mochi.Shell.NextAction.parse ⟨bytes.toArray⟩ | return bad
  let some (.arr items) := field j "items" | return bad
  if boolF j "ok" != some true then return bad
  return render items

end ConflictView

namespace PrivateProposal
open Mochi.Remote Mochi.Impl.Agent

/-- The exact input to admission, never a second walk after a refusal.
No store protocol or server endpoint reads the client archive. -/
initialize pending : IO.Ref (Option (Thunk ByteArray)) ← IO.mkRef none

initialize evidence : IO.Ref String ← IO.mkRef ""

/-- Byte replies can carry JSON diagnostics. Keep them out of telemetry. -/
def capture (run : IO UInt32) : IO UInt32 := do
  let out ← IO.getStdout
  IO.withStdout { out with write := fun b => do
    out.write b
    if (← pending.get).isSome then
      if let some text := String.fromUTF8? (b.extract 0 (min b.size 4096)) then
        if text.contains "\"ok\":false" then evidence.set text } run

def remember (cmd : ACmd) (request : Thunk ByteArray) : IO Unit := do
  match cmd with
  | .land .. | .resolve .. => pending.set (some request)
  | _ => pure ()

private def directory : IO System.FilePath := do
  let home ← IO.getEnv "HOME"
  let some base := (← IO.getEnv "MOCHI_PROPOSALS").orElse (fun _ => home.map (· ++ "/.local/state/mochi/proposals"))
    | throw (IO.userError "missing private state directory")
  let dir := System.FilePath.mk base
  unless dir.isAbsolute do throw (IO.userError "proposal directory must be absolute")
  return dir

private def sync (p : System.FilePath) : IO Unit := do
  unless ← fsyncPath p.toString do throw (IO.userError "proposal fsync failed")

def save (body : ByteArray) (reason : String) : IO String := do
  let dir ← directory
  let r ← IO.Process.output {cmd := "mkdir", args := #["-p","-m","700",dir.toString]}
  unless r.exitCode == 0 && (← symlinkKind dir.toString) == some .dir do
    throw (IO.userError "cannot create private proposal directory")
  let owner ← IO.Process.output {cmd := "id", args := #["-u"]}
  let check ← IO.Process.output {cmd := "find", args := #[dir.toString,"-prune","-type","d",
    "-user",owner.stdout.trimAscii.toString,"-perm","0700","-print"]}
  unless owner.exitCode == 0 && check.exitCode == 0 && check.stdout == dir.toString ++ "\n" do
    throw (IO.userError "proposal directory must be private and owned by this user")
  let made ← IO.Process.output {cmd := "mktemp", args := #["-d",(dir / ".pending-XXXXXXXXXXXXXXXXXXXXXXXX").toString]}
  unless made.exitCode == 0 do throw (IO.userError "cannot stage private proposal")
  let temp := System.FilePath.mk made.stdout.trimAscii.toString
  let some name := temp.fileName | throw (IO.userError "missing proposal name")
  let id := "P-" ++ (name.drop 9).toString
  for (file,b) in [("request",body),("evidence",reason.toUTF8)] do
    writeFileR (temp / file) b 2
    sync (temp / file)
  sync temp
  Fs.rename temp (dir / id)
  sync dir
  return id

def showOne (id : String) (file : Option String) : IO UInt32 := do
  unless id.startsWith "P-" && id.length == 26 && (id.drop 2).toString.toList.all Char.isAlphanum do
    throw (IO.userError "invalid proposal ID")
  let entry := (← directory) / id
  unless (← symlinkKind entry.toString) == some .dir do throw (IO.userError "proposal unavailable")
  let some (.agent cmd i) := decodeReqB (← Fs.readBinFile (entry / "request"))
    | throw (IO.userError "invalid proposal")
  let some ws := LandBase.workspace? cmd | throw (IO.userError "not an edit")
  if let some path := file then
    let some (_,data) := i.files.find? (fun (p,_) => "/".intercalate p == path)
      | throw (IO.userError "no such proposal file")
    (← IO.getStdout).write data
  else
    let base := (String.fromUTF8? i.base).getD ""
    let reason ← Fs.readFile (entry / "evidence")
    let agent := match cmd with | .land _ a .. => a.getD ws | _ => ws
    let files := i.files.map fun (p,_) => Lean.Json.str ("/".intercalate p)
    let executable := (i.modes.getD []).filterMap fun (p,k) =>
      if k == .exe then some (Lean.Json.str ("/".intercalate p)) else none
    IO.println <| Lean.Json.compress <| Lean.Json.mkObj
      [("executable",.arr executable.toArray),("proposal",.str id),("workspace",.str ws),("agent",.str agent),
       ("base",.str base.trimAscii.toString),("evidence",.str reason),("files",.arr files.toArray)]
  return 0

end PrivateProposal

open Mochi.Remote.Publication (Receipt agentWriter Admission preflight)

/-- The immutable inputs have been sampled. Drop the writer lock before
checking, then re-read the store under a fresh lock for planning. -/
private def localCheck (w : Mochi.Remote.Publication.Writer) : IO (Option Receipt) := do
  if let .unknown := w then return none
  if let some h ← heldLock.get then
    unlockStore h
    heldLock.set none
    lockMarked.set none
    storeBusy.set true
  let receipt ← try
    let st := Mochi.Impl.Fast.FState.loadB (← readArr objFile) (← readArr logFile)
    preflight (0,0) w (st.map Mochi.Foot.StoreRd.ofState)
  catch _ => pure none
  unless ← waitLock do throw (IO.userError busyWrite)
  return receipt

namespace Coordination
open Mochi.Coord Mochi.Impl.Agent Mochi.Remote

/-- Resolve checks ownership on the same locked state and submitted input
as publication. Lease commands use this same reader without a proposal. -/
def admission (q : Request) (intent : String) (inp : InputB)
    (tables : Mochi.Disk.RdTables) (lb : ByteArray) : IO (Option (List Action)) := do
  unless ← stillLocked "conflict" do return some (failure q "store lock changed").actions
  let tm ← Mochi.Shell.FootRead.textIndex tables
  let data := Mochi.Foot.ConflictsBound.prepared tables tm
  let R := data.store.reads
  let kept ← CoordIO.read ".mochi-flags"
  let rs := (Mochi.Foot.ConflictsRd.rowsForMain lb.toList tables.small.main kept).orElse
    fun _ => Mochi.Foot.ConflictsCold.cold data.keys R
  let some rows := rs | return some (failure q "cannot read conflict rows").actions
  CoordIO.check q (decideOn q intent inp R data.keys rows) CoordIO.direct (stillLocked "conflict")

end Coordination

/-- A local command has one input, one plan and one admission decision.
Only the store is read again after the checker releases the writer lock. -/
def agent (cmd : Mochi.Impl.Agent.ACmd) (showAll := false) : IO UInt32 := do
  let fail (reason : String) : IO UInt32 := do
    let acts := Mochi.Impl.Agent.failA cmd.json reason
    return codeOf acts (← performAll acts)
  -- Sample an edit once. The store snapshot must follow the check and lock
  -- reacquisition. Otherwise a worker can authorize a stale mapped plan.
  let inp ← match cmd with
    | .status ws _ => statusInputB ws
    | .conflicts .. => pure {}
    | _ => agentInputB cmd
  PrivateProposal.remember cmd (Thunk.mk fun _ => Mochi.Remote.encodeAgentB cmd inp)
  if let some acts := Mochi.Shell.TextGate.check cmd inp then
    return codeOf acts (← performAll acts)
  let w := agentWriter cmd inp
  let checked ← try
      let receipt ← localCheck w
      let policy ← match w with
        | .unknown => pure Admission.readOnly
        | _ => Admission.openStore
      pure (Except.ok (policy,receipt))
    catch e => pure (Except.error e.toString)
  let (policy,receipt) ← match checked with
    | .error reason => return ← fail reason
    | .ok value => pure value
  let busy ← storeBusy.get
  let some (ob, lb) ← (if busy then readLockFreeA 200 else Mochi.Shell.PullStore.boot)
    | return ← fail "cannot read the store"
  let some tables ← Mochi.Shell.FootRead.tables busy ob lb
    | return ← fail "cannot open the store tables"
  if let .resolve _ _ intent .. := cmd then
    if let some q := Mochi.Coord.request cmd (← CoordIO.tokenFor cmd) then
      if let some acts ← Coordination.admission q intent inp tables lb then
        return codeOf acts (← performAll acts)
  if let .conflicts json := cmd then
    let kept ← try pure (some (← Fs.readFile ".mochi-flags")) catch _ => pure none
    let tm ← Mochi.Shell.FootRead.textIndex tables
    let data := Mochi.Foot.ConflictsBound.prepared tables tm
    let R := data.store.reads
    -- The kept rows retain their existing validation. Without them the cold
    -- checker is exactly ColdRows.cold, with prefix work reused locally.
    let rows := match Mochi.Foot.ConflictsRd.rowsForMain lb.toList tables.small.main kept with
      | some rs => some rs
      | none => Mochi.Foot.ConflictsCold.cold data.keys R
    if let some rs := rows then
      let short := ConflictView.brief showAll cmd
      let wire := Mochi.Impl.Agent.ACmd.conflicts (json || short)
      let plan := Mochi.Foot.ConflictsBound.planKeys data.keys R rs wire.json
      let acts := ConflictView.present short (plan.localActs wire)
      return codeOf acts (← performAll acts)
    return ← fail "cannot read conflict rows"
  -- line texts out of P5's mapped text index when the daemon has left a
  -- canonical one (`Foot.clientSnapTexts_eq`: it is `clientSnap`, so the plan
  -- and status statements below are unchanged). Without it every line read
  -- decodes its owning change against a one-entry cache, which was the whole of
  -- `workspace status`'s forty minutes on the 1,175-landing clone.
  let land := match cmd with | .land .. => true | _ => false
  let rr := match cmd with | .refresh .. | .resolve .. => true | _ => false
  -- The internal mode preflight is a cold status of the OLD workspace base.
  -- Prepare the same verified text index as refresh, rather than re-decoding
  -- historical line text per file when its footprint is fresh.
  let modeStatus := (match cmd with | .status .. => true | _ => false) &&
    ((← IO.getEnv "MOCHI_REFRESH_MODE_STATUS") == some "1")
  let prov := Mochi.Foot.LocalLandPolicy.verifiedOrigin (← try Fs.readFile Mochi.Remote.remoteFile catch _ => pure "")
  let tm ← if modeStatus || ((land || rr) && prov) then Mochi.Shell.FootRead.landTextIndex busy tables
    else Mochi.Shell.FootRead.textIndex tables
  -- K8g: on a fresh store no daemon has served, the text index is absent and
  -- every line text is read by decoding its owning change (the checkout's and
  -- status's "forty minutes" on a store with large files). Build and persist it
  -- once, as `serve --footprint` boot does, then read it back; a busy store or a
  -- write failure just keeps the slower read (`Foot.clientSnapTexts_eq`: texts
  -- unchanged either way). Skipped where `landTextIndex` already answered.
  let tm ← match tm with
    | some _ => pure tm
    | none =>
      if busy || modeStatus || ((land || rr) && prov) then pure none
      else do
        Mochi.Shell.FootRead.buildTextIndex tables
        Mochi.Shell.FootRead.textIndex tables
  let S := Mochi.Foot.clientSnapTexts tables tm (Thunk.mk fun _ => tables.objects.slice 0 tables.objects.size) lb
  let .ok D := S.rd | return ← fail "cannot read the store index"
  -- `workspace status` reads the workspace's base change file by file; with the
  -- flat prefix table beside the store each of those is a line-id lookup instead
  -- of a per-key snapshot and a flatten (`Foot.statusTabB_eq`: it is
  -- `statusKeyB`, which `statusKeyB_eq`/`statusB_eq` carry to the loaded status).
  -- Every post-policy the plan would add is the identity for a status: a status
  -- has no batch, so `ResolveSeen.reads` and `ResolveAtomic.guard` pass it
  -- through, and `ResolveSidesRd.add` matches only land, conflicts and refresh.
  if let .status ws j := cmd then
    if modeStatus then
      let acts := Mochi.Foot.RefreshModeStatus.actions tables tm j ws inp
      return codeOf acts (← performAll acts)
    let rows ← Mochi.Shell.FootRead.flatRows busy ob lb D.reads
    let rowsFor : Mochi.ChangeId → Option (List (Nat × List String × Option (List Nat))) := fun n =>
      match rows with
      | some (c, rs) => if c == n then some rs else none
      | none => none
    let acts := Mochi.Foot.statusRowsB rowsFor D.reads j ws inp
    return codeOf acts (← performAll acts)
  -- The indexed planner requires a verified origin.
  -- Hot land builds and shares the daemon's fused reader/key cache once.
  let (tab, S, cache, landData) ← if land && prov then do
    let data := Mochi.Foot.LocalLandQueries.prepare tables tm
    let tab ← Mochi.Shell.FootRead.landFlatTabShared busy ob lb data.queries
    let S : Mochi.Remote.RdMachine.SnapF := {S with rd := .ok data.source}
    pure (tab, S, data.keys, some data)
  else if rr && prov then do
    -- Share P2's historical tree table through flags and both local consumers.
    let data := Mochi.Foot.LocalRRPair.prepare tables tm
    let S : Mochi.Remote.RdMachine.SnapF := {S with rd := .ok data.source}
    pure (none, S, data.keys, some data)
  else if land || rr then pure (none, S, (⟨{}⟩ : Mochi.Foot.KeyCache), none)
  else do
    -- K8g: build the head flat prefix with the fused key cache via the
    -- column-delta builder, not `flatTab` on the bare reader. On a fresh store
    -- `flatTab` reconstructs every live file's snapshot through the reader per
    -- file (~O(files x changes)); on the Kensa mogi import (1,625 files, 166 MB,
    -- large binaries) that did not finish, where this builds it in ~7 s. The
    -- rows are the same: `FlatBootReuse.build_eq` gives `build P.keys R none c =`
    -- `(c, canonical R c)` (the per-file rows `flatTab` produces), so
    -- `FlatBoot.table_ok` gives the same `TabIFor`. No statement changes.
    let P := Mochi.Foot.LocalLand.fusedData tables tm
    let saved := Mochi.Foot.FlatBootReuse.advance P.keys P.store.reads none
    -- persist the prefix as `flatRows` did, so later local commands read it back
    -- (`FlatBoot.read`/`flatRows`) instead of rebuilding; skipped on a busy store.
    unless busy do
      match saved with
      | some r => discard <| Mochi.Shell.FlatBoot.write ob lb P.store.reads r
      | none => pure ()
    let tab := Mochi.Shell.FlatBoot.table saved
    -- Reuse the same indexed reads for numbered checkouts. Otherwise each file
    -- decodes its owning revision again. fusedData_eq and compactStore_eq
    -- identify this snapshot with clientSnapTexts. Keep that reader's own line
    -- texts: it holds the last change it decoded. A landing leaves the text index
    -- stale, and P.store would then decode the owning change again for each line.
    let store := {P.store with reads := {P.store.reads with text := D.reads.text}}
    let indexed : Mochi.Remote.RdMachine.SnapF := {S with rd := .ok store}
    pure (tab, indexed, P.keys, none)
  -- `workspace new NAME --base head` on a single head, answered from that table
  -- rather than by flattening each of the head's live files: `Foot.wsNewLocal_eq`
  -- says the actions are `runAOnF`'s, the loaded command's own. This is the local
  -- half of `Direct.wsNewPrefix`, which the daemon has had since the fused
  -- tables but which no local client could reach, because it answers an
  -- `Http.Route`. Over 45 minutes at 2.35 GB on the 1,175-landing clone without
  -- it, against 13 s for `workspace status` off the same table.
  if let some acts := Mochi.Foot.wsNewLocal tab D.reads cmd inp then
    return codeOf acts (← performAll acts)
  let flagReader := match landData with
    | some data => data.queries
    | none => D.reads
  let cmd' := Mochi.Foot.FlagReadsSparse.command flagReader (Mochi.Remote.InputB.meta inp) cmd
  -- the table threaded into the plan for everything else
  -- (`CheckoutNumbered.clientPlan_eq`: with it the plan is still the loaded plan)
  let p := match landData with
    | some data => if land then
        Mochi.Foot.LocalLandQueries.plan data tab prov none inp.now (.agent cmd' inp) S.o lb
      else Mochi.Foot.LocalRRSelected.plan data S.o lb prov inp.now (.agent cmd' inp)
    | none => Mochi.Foot.CheckoutNumbered.clientPlan tab cache false none inp.now (.agent cmd' inp) S
  let p := Mochi.Remote.ResolveRefusalGuard.guard cmd p
  -- The cold planner uses a sparse reader. Reuse its indexed equivalent
  -- for full images, or each line may decode its whole owning change.
  -- LocalLandQueries.source_agrees supplies the same store contract.
  let admission := Thunk.mk fun _ => match landData with
    | some data => Except.ok data.source
    | none => .ok (Mochi.Foot.LocalLandQueries.prepare tables tm).source
  let p := policy.localAdmission w receipt admission p {flat := tab}
  let p := Mochi.Remote.ResolveReplyEffect.annotate cmd p
  let p := Mochi.Remote.LandBase.move cmd p
  let msgs := p.localActs cmd
  if busy && (p.batch.isSome || !printsOnly msgs) then return ← fail busyWrite
  return ← runProcA (fun _ _ => (p.batch, msgs, [])) ob lb

/-- The mapped reads of a local store, as `agent` opens them: recovered under the
lock, or read lock-free while another process holds it. That process is a daemon,
which leaves tables covering a prefix of the log. -/
def localReads : IO (Except String (ByteArray × ByteArray × Mochi.Foot.Rd)) := do
  let busy ← storeBusy.get
  let some (ob, lb) ← (if busy then readLockFreeA 200 else Mochi.Shell.PullStore.boot)
    | return .error "error: cannot read the store\n"
  let some S ← Mochi.Shell.FootRead.snapshot busy ob lb
    | return .error "error: cannot open the store tables\n"
  match S.rd with
  | .ok D => return .ok (ob, lb, D.reads)
  | .error e => return .error (e ++ "\n")

/-- `mochi log` and `mochi show [PATH]` on the mapped reads: `log` reads the
change list and `show` the head's tree and one file's lines, which the mapped
reader answers (`Foot.showLogRd_eq`, `Foot.showRd_eq`) without loading the
store. `show --at N` keeps the loaded path: it needs a past change's snapshot,
which is what `Fast.needsFull` already loads by full replay for. -/
def readMapped (cmd : Mochi.Impl.Cli.Cmd) : IO (List Action) := do
  match ← localReads with
  | .error e => return [.err e]
  | .ok (ob, lb, R) =>
    match cmd with
    | .log => return Mochi.Foot.showLogRd R
    | .show none p =>
      -- the head's live files from the table beside the store, so a path is
      -- resolved to an inode without flattening the head's tree
      -- (`Foot.showRdTab_eq`); 1.5 GB of the 2.0 GB `show` used to cost
      let tab ← Mochi.Shell.FootRead.headFiles (← storeBusy.get) ob lb R
      return Mochi.Foot.showRdTab tab R p
    | _ => return [.err "error: not a read of main\n"]

/-! ## Remote commands (C18)

`--remote URL` agent commands, `clone` and `pull` talk to `mochid` over
HTTPS with `curl`. Nothing curl returns is trusted: the core decodes the reply
(`Remote.decodeResp`) and checks it (`Remote.clientActs`, `Remote.pullApply`). -/

/-- Did the server answer with a refusal of its own, rather than not answering?

`--fail-with-body` keeps the body, and every 503 this daemon emits is a REFUSAL issued
before the request was applied: store-not-loaded, the admission refusals
(`land-queue-full`, `read-slots-full`), too-many-connections, and the read cap paths in
`readFailureBytes`. None of them can follow a partial landing, so for those the agent
must be told plainly that nothing was applied -- the opposite advice wastes its time and,
worse, invites the resend that landed change 848 twice.

A 503 from a PROXY is the dangerous case: nginx will answer 503 for an upstream that
accepted the request and is still working on it, and that one may well have been applied.
The daemon's refusals are short `text/plain`; a proxy's is an HTML page. So an HTML body
is NOT treated as a refusal and keeps the cautious wording. The test is deliberately
one-sided: anything that is not recognisably one of our own plain refusals falls back to
"may have been applied". -/
def refusedWithReason (err body : String) : Bool :=
  (err.splitOn "returned error: 503").length > 1 &&
  !body.trimAscii.isEmpty &&
  (body.splitOn "<html").length == 1 && (body.splitOn "<!DOCTYPE").length == 1

#guard refusedWithReason "curl: (22) The requested URL returned error: 503" "the read exceeded its time cap\n" == true
#guard refusedWithReason "curl: (22) The requested URL returned error: 503" "" == false
#guard refusedWithReason "curl: (22) The requested URL returned error: 503" "   \n" == false
#guard refusedWithReason "curl: (22) The requested URL returned error: 503" "<html><head><title>503</title></head></html>" == false
#guard refusedWithReason "curl: (22) The requested URL returned error: 502" "upstream is unwell" == false
#guard refusedWithReason "curl: (28) Operation timed out" "" == false
#guard refusedWithReason "curl: (22) The requested URL returned error: 503" "land queue full; retry\n" == true

/-- C31: what to do after the remote could not answer -- the error agents hit most
(26 mentions across the fleet's notes on 2026-12-13, against 6 for the body refusal
this replaced the hint of). The old hint sent them to `workspace status` and
`conflicts` to work out whether a landing had gone through, and that is what they
then did, by hand, every time; one set of notes even warns "do NOT blindly retry
land". The protocol answers it only in part, and C27-R-retry-trap is what the old wording
cost: what was lost is the reply, not the workspace, so its base marker and captured
reads are as they were, and a retry against a store that ALREADY HOLDS that landing
lands nothing and prints the original reply (`tools/remote/retry_test.sh`, and
`Remote/Idem.lean`'s `land_twice`, whose hypothesis is exactly that the store holds
it). That is not the same as being safe to send again while an attempt may still be
running, and the old hint said "almost certainly not applied" for a server that did
not answer -- which is false on a loaded box: six land attempts from one workspace
were all answered, taking 25 s to 25 minutes, long after the clients had given up,
and two of them became changes (1887 and 1895, same agent, same intent, same base).
So tell the agent to establish the outcome first, and never assert that nothing was
applied when that is not known. This is about a LOST REPLY only. A reply that arrived and said
`conflicted` or `stale` is settled with `mochi refresh` and `mochi resolve`, never
by sending the same request again -- that is the lead's rule, and it is how change
848 came to be landed twice. -/
def unreachableHint (err : String) (body : String := "") : String :=
  let gone := ["(7)", "returned error: 502", "returned error: 503", "returned error: 504"]
  -- A 503 carrying one of our own plain refusals is an ANSWER: the server said why and
  -- applied nothing. A 503 with no body, or an HTML one from a proxy, stays below.
  if refusedWithReason err body then
    "hint: the server refused this request and did not apply it -- the reason is above. \
Nothing was landed, planned or written, so there is nothing to check and nothing to undo. \
Act on the reason: wait and send it again if it is a busy or capacity refusal, or fix \
what it names if it is not. Do not treat this as a lost reply.\n"
  else
  -- (28) is curl's own timeout, which the client now sets: before it did, a server that
  -- accepted the request and then stopped answering left curl waiting for ever and the
  -- client blocked on it, so the hint below -- the thing the agent needs -- was never
  -- reached at all. (18) is a reply that stopped part-way.
  let dropped := ["(52)", "(56)", "(28)", "(18)"]
  let again :=
    "FIRST find out whether it landed -- `mochi log` will show your intent if it did, and " ++
    "`mochi workspace status WS` whether the edits are still yours. Only send it again once " ++
    "the first attempt has finished: a retry is idempotent against a store that already holds " ++
    "that landing (C18, tools/remote/retry_test.sh), which is not the same as being safe while " ++
    "an attempt may still be running. A reply that arrived and said conflicted or stale is not " ++
    "this: settle those with `mochi refresh` and `mochi resolve`, never by sending it again.\n"
  -- (28) is curl's own timeout, which the client now sets: before it did, a server that
  -- accepted the request and then stopped answering left curl waiting for ever and the
  -- client blocked on it, so the hint below -- the thing the agent needs -- was never
  -- reached at all. (18) is a reply that stopped part-way.
  let dropped := ["(52)", "(56)", "(28)", "(18)"]
  let again :=
    "FIRST find out whether it landed -- `mochi log` will show your intent if it did, and " ++
    "`mochi workspace status WS` whether the edits are still yours. Only send it again once " ++
    "the first attempt has finished: a retry is idempotent against a store that already holds " ++
    "that landing (C18, tools/remote/retry_test.sh), which is not the same as being safe while " ++
    "an attempt may still be running. A reply that arrived and said conflicted or stale is not " ++
    "this: settle those with `mochi refresh` and `mochi resolve`, never by sending it again.\n"
  if gone.any (fun k => (err.splitOn k).length > 1) then
    "hint: the server did not answer, so it is down, restarting, or still working on this " ++
    "request. It may have been applied: on a loaded box a landing has been answered after " ++
    "25 minutes, long after the client gave up. " ++ again
  else if dropped.any (fun k => (err.splitOn k).length > 1) then
    "hint: the connection dropped before the reply arrived, so this request may or may not have " ++
    "been applied. " ++ again
  else ""

/-- C31: the daemon refuses a request that is still being planned at its time or memory cap.
Planned in a child (C27-D-overcap) it keeps serving and says so; planned in-process it
restarts. Nothing was landed; the same request will most likely hit the cap again. -/
def timeCapHint (reply : ByteArray) : String :=
  match String.fromUTF8? reply with
  | some s => if (s.splitOn "exceeded the server's time cap").length > 1 ||
        (s.splitOn "exceeded the server's memory cap").length > 1 then
      let kept := (s.splitOn "the server kept running").length > 1
      "hint: nothing was landed and your workspace is unchanged. " ++
      (if kept then "" else "The server restarts after this (about a minute on a big store). ") ++
      "Sending the same request again will most likely hit the cap " ++
      "again: tell the lead (a request too big for the server) rather than retrying.\n"
    else ""
  | none => ""

/-- The client's backstop deadline in seconds, overridable with `MOCHI_MAX_TIME_S`.
curl is given no deadline by default, and a server that accepts a request and then stops
answering therefore leaves it waiting for ever (C31-R-client-hang: `mochi land` measured at
2 h 23 min blocked on a futex with curl still running; three agents lost about two hours
each). 2,400 s is the largest server hard cap (`--land-hard-ms 1800000`, 30 min) plus a
margin, so it never cuts short a request the server would still have answered; the server's
own caps, not this, bound honest work. NOT applied to the bulk transfers that share
`spawnGet` -- a clone or a checkpoint stream is long by nature and a wall-clock cap would
abort a healthy one; those want a stall check (`--speed-limit`/`--speed-time`) instead. -/
def maxTimeS : IO String := do
  return toString (((← IO.getEnv "MOCHI_MAX_TIME_S").bind String.toNat?).getD 2400)

/-- Curl emits its timing record on stderr, separately from arbitrary reply bytes. -/
private def curlTiming (info : String := "") : Array String :=
  #["--write-out", "%{stderr}\nmochi-timing %{time_pretransfer} %{time_starttransfer} %{time_total}\n" ++ info]

private def curlMs (s : String) : Option Nat := do
  let [secs, fraction] := s.splitOn "." | none
  let n ← secs.toNat?
  let ms ← ((fraction ++ "000").take 3).toString.toNat?
  return 1000 * n + ms

private def takeCurlTiming (stderr : String) : BaseIO (String × String) := do
  let [err, tail] := stderr.splitOn "\nmochi-timing " | return (stderr, "")
  let line :: info := tail.splitOn "\n" | return (stderr, "")
  if let [before, first, total] := line.splitOn " " then
    if let (some connect, some start, some endMs) := (curlMs before, curlMs first, curlMs total) then
      Telemetry.add "connect" connect
      Telemetry.add "download" (endMs - start)
  return (err, "\n".intercalate info)

/-- POST `body` to `url` with `curl`; the response body, or an error. The
token (`remoteToken`) is sent as a bearer token (through a private header
file, not the command line). -/
def httpPost (url : String) (body : ByteArray) (limit : Array String := #[]) : IO (Except String ByteArray) :=
    Mochi.Shell.Telemetry.timed "net" do
  let tok ← remoteToken url
  let hdr ← match tok with
    | some t =>
      let (h, p) ← IO.FS.createTempFile
      h.putStr s!"Authorization: Bearer {t.trimAscii}\n"; h.flush
      pure (some p)
    | none => pure none
  -- mochid reads the declared body before answering. Do not make curl wait
  -- for a 100-continue response that this HTTP server does not emit.
  let maxTime ← maxTimeS
  let args := #["-sS", "--compressed", "--fail-with-body", "-X", "POST", "-H", "Expect:", "-H", "Content-Type: application/octet-stream",
    "--connect-timeout", "30", "--max-time", maxTime,
    "--data-binary", "@-"] ++ limit ++ (match hdr with | some p => #["-H", s!"@{p}"] | none => #[]) ++ (← Telemetry.requestHeaders) ++ curlTiming "" ++ #[url]
  try
    let child ← IO.Process.spawn { cmd := ← Mochi.Shell.Tool.curl, args, stdin := .piped, stdout := .piped, stderr := .piped }
    child.stdin.write body; child.stdin.flush
    let (_, child) ← child.takeStdin
    let errTask ← IO.asTask child.stderr.readToEnd
    let out ← child.stdout.readBinToEnd
    let (err, _) ← takeCurlTiming (← IO.ofExcept errTask.get)
    let code ← child.wait
    if code = 0 then return .ok out
    let text := (String.fromUTF8? out).getD ""
    return .error (s!"error: the remote refused or could not be reached ({err.trimAscii}) {text.trimAscii}\n" ++
      unreachableHint err text)
  finally
    if let some p := hdr then try Fs.removeFile p catch _ => pure ()

/-- The GET arguments, with the caller's `limit` LAST.

Order is the whole point. curl takes the LAST occurrence of a repeated option, and
`statusLimit` passes `--max-time` for gc's status deadline. While `limit` came first the
default `--max-time 2400` that follows it won every time, so the deadline was accepted,
passed down and silently discarded, and a stalled server held the client for forty
minutes instead of the requested second. `httpPost` already had this right; these two
did not. Pure, so the ordering is checked and not merely described. -/
def getArgs (limit : Array String) (mt : String) : Array String :=
  #["-sS", "--compressed", "--fail-with-body", "--connect-timeout", "30", "--max-time", mt] ++ limit

-- a caller's deadline is the last --max-time, so it is the one curl obeys
#guard (getArgs #["--max-time", "1.000"] "2400").toList.reverse.take 2 == ["1.000", "--max-time"]
-- and with no caller limit the default still applies
#guard (getArgs #[] "2400").toList.reverse.take 2 == ["2400", "--max-time"]
#guard (getArgs #["--max-time", "1.000"] "2400").size == 9

/-- Keep curl's write-out metadata separate from arbitrary response bytes. -/
private def getWithInfo (url : String) (limit : Array String) (info : String := "") : IO (Except (String × String) (ByteArray × String)) :=
    Mochi.Shell.Telemetry.timed "net" do
  try
    let mt ← maxTimeS
    let child ← spawnGet (getArgs limit mt ++ curlTiming ("%{http_code}\n" ++ info)) url
    let errTask ← IO.asTask child.stderr.readToEnd
    let out ← child.stdout.readBinToEnd
    let (err, details) ← takeCurlTiming (← IO.ofExcept errTask.get)
    let code := (details.splitOn "\n").headD ""
    let info := "\n".intercalate ((details.splitOn "\n").drop 1)
    if (← child.wait) = 0 then return .ok (out, info)
    let text := (((String.fromUTF8? out).getD "").take 2000).trimAscii.toString
    return .error (code, s!"error: the remote refused or could not be reached ({err.trimAscii}) {text}\n" ++
      unreachableHint err text)
  catch e => return .error ("", s!"error: {e}\n")

/-- C31-G6: GET a forge read (`URL/api/forge/Q`) with curl; the body, or an error. -/
def forgeGet (url : String) (limit : Array String := #[]) : IO (Except String ByteArray) :=
  return ((← getWithInfo url limit).mapError Prod.snd).map Prod.fst

/-- A server's identity for as long as this process runs (C31-R-wsnew-span). A
`workspace new` asked for it twice -- once to guard the command against the wrong
project, once to record which project served the URL -- and each ask is a fresh
HTTPS connection: 0.42 s for a reply the daemon spends 4 ms on, nearly all of it
DNS, TCP and TLS. An identity does not change under a running command, so the
second ask is the same answer. Only an answer is kept: a failure may be transient
and is asked again, exactly as before. -/
initialize projectIdSeen : IO.Ref (List (String × String × Bool)) ← IO.mkRef []

/-- C27-R-project-id: ask a server for its own identity (`URL/api/project`). `none` from a
server too old to answer, which is why `ProjectGuard.mismatch` falls back to the URL. -/
def projectIdOf (url : String) (limit : Array String := #[]) : IO (Option String) := do
  if let some (v, _) := (← projectIdSeen.get).lookup url then return some v
  -- Missing header or old curl without %header support leaves the upload unchanged.
  match ← getWithInfo s!"{url}/api/project" limit "%header{mochi-upload}" with
  | .ok (b, infoText) =>
    let t := (String.fromUTF8? b).getD ""
    let t := t.trimAscii.toString
    if t.isEmpty then return none
    projectIdSeen.modify fun m => (url, t, infoText.trimAscii.toString == "mz1") :: m
    return some t
  | .error _ => return none

/-- A path for a URL: each segment percent-encoded except unreserved characters. -/
def urlPath (p : String) : String :=
  let enc (c : Char) : String :=
    if c.isAlphanum || "-._~/".contains c then c.toString
    else String.join ((c.toString.toUTF8.toList).map fun b =>
      "%" ++ (if b < 16 then "0" else "") ++ (String.mk (Nat.toDigits 16 b.toNat)).toUpper)
  String.join (p.toList.map enc)

namespace ForgeCli
-- The text functions live in `Mochi.Forge.CliText`, which also renders the local
-- reader's tables (`mread`), so both print the same bytes by construction.
export Mochi.Forge.CliText (field str arr who pad lpad changeLine blameText logLines historyText)
end ForgeCli

private initialize reportRemote : IO.Ref (Option String) ← IO.mkRef none
private initialize reportWorkspace : IO.Ref (Option String) ← IO.mkRef none
private initialize reportAgent : IO.Ref (Option String) ← IO.mkRef none
private initialize reportOwner : IO.Ref String ← IO.mkRef ""
private initialize reportProjectMark : IO.Ref String ← IO.mkRef ""

private def identity (kind value : String) : String :=
  Mochi.BuildCache.sha256Hex ((kind ++ ":" ++ value).toUTF8)

private def isDigest (id : String) : Bool :=
  id.length == 64 && id.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def readSmallText (p : System.FilePath) : IO String := do
  try
    return ((String.fromUTF8? (← Fs.readPrefix p 256)).getD "").trimAscii.toString
  catch _ => return ""

private def rememberWorkspace (ws : String) (dir : System.FilePath) : IO Unit := do
  reportWorkspace.set (some ws)
  reportOwner.set (← readSmallText (dir / mochiDir / "agent"))
  reportProjectMark.set (← readSmallText (dir / mochiDir / Mochi.Shell.ProjectGuard.projectFile))

private def rememberActor (cmd : Mochi.Impl.Agent.ACmd) : IO Unit := do
  if let some ws := (Mochi.Shell.ProjectGuard.wsDirOf cmd).bind (System.FilePath.fileName ∘ System.FilePath.mk) then
    rememberWorkspace ws (Mochi.Impl.Agent.wsDir ws)
  if let .land _ agent .. := cmd then reportAgent.set agent

/-- `mochi blame PATH | history PATH | log [-n N] | show N|PATH --remote URL` (each with `--json`):
the forge's read endpoints as commands, C31-G6 and C27-T-M2. -/
def remoteRead (url : String) (args : List String) : IO (Option UInt32) := do
  reportRemote.set (some url)
  let json := args.contains "--json"
  let args := args.filter fun a => a != "--json" && a != "--fresh"
  let base := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let q : Option (String × Nat) := match args with
    | ["blame", p] => some (s!"blame/{urlPath p}", 0)
    | ["history", p] => some (s!"history/{urlPath p}", 0)
    | ["log"] => some ("changes", 20)
    | ["log", "-n", n] => n.toNat?.map fun k => ("changes", k)
    | ["show", x] => match Mochi.Forge.CliText.showArg x with
      | .inl c => some (s!"change/{c}", 0)
      | .inr p => some (s!"raw/{urlPath p}", 0)
    | _ => none
  let some (path, n) := q | return none
  -- CLI JSON retains merge records and original dependency edges, while the
  -- forge's browser list deliberately folds them away.
  if args.head? == some "log" then
    -- `-n N` reaches the JSON log too. It used not to: the limit was parsed, the
    -- endpoint was the unlimited one, and the server rendered every change -- 1.4 MB
    -- and 3.4 s for `log -n 1 --json` on the Mochi store, against 182 bytes and 101 ms
    -- without `--json`. A BARE `mochi log --json` still asks for the whole log, which
    -- is what it has always meant and what tools/decl_measure reads; only an explicit
    -- `-n N` with N > 0 is sent as a limit.
    let jsonN : Nat := match args with
      | ["log", "-n", k] => k.toNat?.getD 0
      | _ => 0
    let endpoint :=
      if json then (if jsonN == 0 then "log-json" else s!"log-json/{jsonN}")
      else s!"log-all/{n}"
    match ← forgeGet s!"{base}/api/cli/{endpoint}" with
    | .ok b => (← IO.getStdout).write b; return some 0
    | .error e => (← IO.getStderr).putStr e; return some 1
  if let ["show", x] := args then
    unless json do
      match ← getWithInfo s!"{base}/api/cli/{path}" #[] with
      | .ok (b, _) => (← IO.getStdout).write b; return some 0
      | .error ("404", _) =>
        let msg := match Mochi.Forge.CliText.showArg x with
          | .inl c => s!"error: no change {c}\n"
          | .inr p => s!"error: no file {p} on main\n"
        (← IO.getStderr).putStr msg
        return some 1
      | .error (_, e) => (← IO.getStderr).putStr e; return some 1
  match ← forgeGet s!"{base}/api/forge/{path}" with
  | .error e => (← IO.getStderr).putStr e; return some 1
  | .ok b =>
    if json then (← IO.getStdout).write b; return some 0
    let some j := (String.fromUTF8? b).bind (fun text => Mochi.Forge.Json.parse text.trimAscii.toString.toList) | do
      (← IO.getStderr).putStr "error: the remote's answer is not JSON\n"; return some 1
    if let some (.str e) := ForgeCli.field j "error" then (← IO.getStderr).putStr s!"error: {e}\n"; return some 1
    if let some (.str f) := ForgeCli.field j "noFile" then
      (← IO.getStderr).putStr s!"error: no file {f} on main\n"; return some 1
    let out := match args with
      | "blame" :: _ => ForgeCli.blameText j
      | "history" :: _ => ForgeCli.historyText j
      | _ => String.join ((ForgeCli.logLines j).take n)
    (← IO.getStdout).putStr (if out.isEmpty then "no changes\n" else out)
    return some 0

/-- Local log shares the remote CLI's text and forge JSON bytes. -/
def localLog (n : Nat) (json : Bool) : IO UInt32 := do
  unless ← Fs.pathExists mochiDir do
    (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  match ← localReads with
  | .error e => (← IO.getStderr).putStr e; return 1
  | .ok (_, _, R) => (← IO.getStdout).putStr (Mochi.Foot.LogAll.bodyRd json n R); return 0

/-- A reply saying this client is older than the remote (`Remote.upgradeNeeded`):
print the remote's words and the exact command to upgrade. With
`MOCHI_AUTO_UPGRADE=1` (agent launchers set it), upgrade (`mochi upgrade`) and
run the same command again with the new client: the refused request changed
nothing (`main` runs it, after this command has cleaned up and let go of the
store). `MOCHI_UPGRADED` stops a second round. `none`: an ordinary reply. -/
def refusedOld (url : String) (b : ByteArray) : IO (Option UInt32) := do
  -- on the reply's bytes (C31-G5: `upgradeNeededB_eq`, `versionErrorB_eq`, `decodeRespB_eq`)
  unless Mochi.Remote.upgradeNeededB b do return none
  let why := match Mochi.Remote.versionErrorB b, Mochi.Remote.decodeRespB b with
    | some m, _ => m
    | none, some (.fail m) => m
    | none, _ => "the remote speaks a newer protocol: upgrade your mochi client\n"
  let err ← IO.getStderr
  err.putStr ("error: " ++ why)
  let auto := (← IO.getEnv "MOCHI_AUTO_UPGRADE") == some "1"
  -- An installed client already checked the canonical release before dispatch.
  -- A workspace server can refuse it, but cannot choose an executable for it.
  if (← Mochi.Shell.Upgrade.managedClient) != 0 || !auto || (← IO.getEnv "MOCHI_UPGRADED").isSome then
    err.putStr (Mochi.Remote.upgradeHint url); return some 1
  err.putStr "mochi: MOCHI_AUTO_UPGRADE=1, so upgrading this client and running the command again\n"
  match ← Mochi.Shell.Upgrade.upgrade { url } with
  | .error e => err.putStr s!"error: the upgrade failed: {e}\n"; return some 1
  | .ok exe => rerun.set (some exe); return some 1

/-- The text a reply prints. -/
def outText (acts : List Action) : String :=
  String.join (acts.filterMap fun a => match a with
    | .out b => String.fromUTF8? ⟨b.toArray⟩
    | _ => none)

/-- `perform` for a reply's actions with byte-array payloads (C31-G5): the same effects,
written from the slices of the reply instead of a list per file. -/
def performB : Mochi.Remote.ActionB → IO Bool
  | .out b => do (← IO.getStdout).write b; return true
  | .err m => do (← IO.getStderr).putStr m; return false
  | .mkdir d => do
    unless ← refreshMkdir d do Fs.createDirAll d
    return true
  | .append f b => do writeFileR f b 3; return true
  | .write f b => do
    refreshBeforeWrite f
    match ← symlinkKind f with
    | some .symlink => Fs.removeFile f
    | _ => pure ()
    if (f.splitOn "/").contains ".mochi" then writeFileR f b 2
    else Mochi.Shell.Cas.materialize f b
    return true
  | .appendAfter f b => do writeFileR f b 3; return true
  | .rmtree d => do
    if ← refreshRemoval d then return true
    match ← symlinkKind d with
    | some .dir => Fs.removeDirAll d
    | none => pure ()
    | _ => Fs.removeFile d
    return true
  | .exit _ => return true

def performAllB (acts : List Mochi.Remote.ActionB) : IO Bool := do
  checkRefreshNames acts fun
    | .write f _ | .rmtree f => some f
    | _ => none
  let mut ok := true
  for a in acts do ok := (← performB a) && ok
  return ok

/-- A canonical dictionary learned from the remote, never from hashes or the
working tree. It can outlive its base marker: numbered changes are immutable.
The URL prevents accidentally reusing another repository's dictionary. -/
def readStatusRoot (url ws : String) : IO (Option (Nat × Mochi.Impl.Fast.WorkspaceB)) := do
  let f : System.FilePath := Mochi.Impl.Agent.wsDir ws ++ "/.mochi/status-basis"
  try
    if (← Fs.metadata f).byteSize > 128 * 1024 * 1024 then return none
    let some (u, n, fs) := Mochi.Remote.StatusRefs.cacheB.decode (← Fs.readBinFile f) | return none
    if u != url then return none
    return some (n, fs)
  catch _ => return none

def readStatusBasis (url ws : String) : IO (Option (Nat × Mochi.Impl.Fast.WorkspaceB)) := do
  let some (origin, fs) ← readStatusRoot url ws | return none
  try
    let f : System.FilePath := Mochi.Impl.Agent.wsDir ws ++ "/.mochi/status-tip"
    if (← Fs.metadata f).byteSize > 1048576 then return some (origin, fs)
    let some (u, k, n, refs) := Mochi.Remote.StatusRefs.tipB.decode (← Fs.readBinFile f)
      | return some (origin, fs)
    if u != url || k != origin then return some (origin, fs)
    let some current := Mochi.Remote.StatusRefs.unpack fs refs | return some (origin, fs)
    return some (n, current)
  catch _ => return some (origin, fs)

def writeStatusBasis (url ws : String) (n : Nat) (fs : Mochi.Impl.Fast.WorkspaceB) : IO Unit := do
  let b := Mochi.Remote.StatusRefs.encode Mochi.Remote.StatusRefs.cacheB (url, n, fs)
  if b.size > 128 * 1024 * 1024 then return
  try Mochi.Shell.Cas.writeAtomic (Mochi.Impl.Agent.wsDir ws ++ "/.mochi/status-basis") b
  catch _ => pure () -- an optional helper; failure keeps the exact old fallback

/-- Keep the full dictionary immutable. A new numbered baseline normally
changes only a few files; persisting its small exact overlay avoids rewriting
21 MB on the first status after every land/refresh. -/
def writeStatusTip (url ws : String) (n : Nat) (fs : Mochi.Impl.Fast.WorkspaceB) : IO Unit := do
  let some (origin, base) ← readStatusRoot url ws | return
  let tip := (url, origin, n, Mochi.Remote.StatusRefs.pack base fs)
  let b := Mochi.Remote.StatusRefs.encode Mochi.Remote.StatusRefs.tipB tip
  if b.size > 1048576 then return
  try Mochi.Shell.Cas.writeAtomic (Mochi.Impl.Agent.wsDir ws ++ "/.mochi/status-tip") b
  catch _ => pure ()

private def curlLimitMs (ms : Nat) : Array String :=
  #["--max-time", s!"{ms / 1000}.{(toString (1000 + ms % 1000)).drop 1}"]

/-- Only GC's status subprocess (including the one spawned by guarded rm)
has a deadline. Refuse before starting another transfer on an exhausted budget.
In particular, curl treats a zero timeout as unlimited. -/
private def statusLimit (deadline : Option Nat) : IO (Array String) := do
  let some endMs := deadline | return #[]
  let ms := endMs - (← IO.monoMsNow)
  if ms == 0 then throw (IO.userError "workspace gc status timed out")
  return curlLimitMs ms

/-- New workspaces learn their dictionary from a canonical server read. We do
not infer canonicality from checkout filenames, timestamps or conflict output. -/
private def fetchStatusBasis (url : String) (n : Nat) (deadline : Option Nat) :
    IO (Option (Nat × Mochi.Impl.Fast.WorkspaceB)) := do
  let base := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let .ok b ← forgeGet s!"{base}/api/cli/basis/{n}" (← statusLimit deadline) | return none
  let some (k, fs) := Mochi.Remote.StatusRefs.basisB.decode b | return none
  return if k == n then some (k, fs) else none

/-- The dictionary a checkout just delivered, read off the reply's own write
actions. `workspace new` fetched the base twice: once as the checkout, and
again as `/api/cli/basis/N`, whose answer is the same bytes -- 11 MB and 2.4 s
of a 10.7 s command on production (2026-12-23). These bytes are still a
canonical server read, the reply the daemon built from its own snapshot, and
not an inference from the files on disk, a timestamp or conflict output, which
is what `fetchStatusBasis` refuses to do and still refuses.

A conflicted checkout is not this: for a file whose view has no lines it writes
one side's bytes at the file's own path and the sides under `.mochi/conflicts/`
(`fileActsV`), so what landed in the tree is not the base's content. Any write
under that directory sends this back to the canonical GET, because a dictionary
that says "unchanged" for a file whose base bytes it has wrong would make
`workspace status` miss a real edit. -/
def checkoutWrites (ws : String) (msB : List Mochi.Remote.ActionB) :
    Option Mochi.Impl.Fast.WorkspaceB :=
  let dir := Mochi.Impl.Agent.wsDir ws
  let under := dir ++ "/"
  let sides := dir ++ "/.mochi/conflicts/"
  let depth := (dir.splitOn "/").length
  if msB.any (fun a => match a with | .write f _ => f.startsWith sides | _ => false) then none
  else
    some <| msB.filterMap fun a => match a with
      | .write f b =>
        if f.startsWith under then
          let parts := (f.splitOn "/").drop depth
          if parts.isEmpty || parts.contains ".mochi" then none else some (parts, b)
        else none
      | _ => none

def basisOfCheckout (ws : String) (msB : List Mochi.Remote.ActionB) :
    Option Mochi.Impl.Fast.WorkspaceB :=
  (checkoutWrites ws msB).filter (!·.isEmpty)

/-- Keep the manifest of this workspace's base (C31-R-wsnew-delta): the paths and
text ids it holds, so a later checkout made from it can say what it already has
and be answered with only the files that differ. Absent against a server that
does not serve rows, or whose rows are for another change, which leaves the
ordinary whole-tree checkout exactly as it was. -/
def rowsFile (ws : String) : System.FilePath :=
  (Mochi.Impl.Agent.wsDir ws : System.FilePath) / mochiDir / "rows"

def primeRows (url ws : String) : IO Unit := do
  let b ← readArr (Mochi.Impl.Agent.baseFile (Mochi.Impl.Agent.wsDir ws))
  let some (.change n) := Mochi.Impl.Agent.Base.parse b.toList | return
  let base := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let .ok raw ← forgeGet s!"{base}/api/cli/rows/{n}" | return
  let some (k, rs) := Mochi.Remote.StatusRefs.rowsB.decode raw | return
  if k != n then return
  -- kept as the server sent it, so the change it is for is kept with it
  try Mochi.Shell.Cas.writeAtomic (rowsFile ws) raw
  catch _ => pure () -- an optional helper; failure keeps the whole-tree checkout

/-- The manifest a workspace kept, with the change it is for. -/
def readRows (ws : String) : IO (Option (Nat × Mochi.Remote.StatusRefs.Held)) := do
  try
    let raw ← Fs.readBinFile (rowsFile ws)
    let some (n, rs) := Mochi.Remote.StatusRefs.rowsB.decode raw | return none
    return some (n, rs.map fun r => (r.2.1, r.2.2))
  catch _ => return none

/-- C31-R-stale-base-tree: `main`'s head number, so that a workspace already at the head pays
one read before a land and never a refresh. Asked for change 1's manifest, the server refuses
in one line that names the head, without forking a child; a server that does not answer so is
asked for the newest line of the log. `none` always means "do not interfere". -/
def headNumberOf (url : String) (limit : Array String := #[]) : IO (Option Nat) := do
  let site := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let number (t : String) := (t.takeWhile Char.isDigit).toString.toNat?
  let refusal ← match ← forgeGet s!"{site}/api/cli/rows/1" limit with
    | .ok raw => return (Mochi.Remote.StatusRefs.rowsB.decode raw).map (·.1)
    | .error e => pure e
  if let some k := (refusal.splitOn "the published rows are at change ")[1]?.bind number then return some k
  match ← forgeGet s!"{site}/api/cli/log-all/1" limit with
  | .ok b => return number ((String.fromUTF8? b).getD "").trimAscii.toString
  | .error _ => return none

/-- Main's head and, unless that is `n`, the manifest the server publishes for it (2.6 MB for
Mochi, so not asked for at the head). -/
def headRows (url : String) (n : Nat) : IO (Option (Nat × Mochi.Remote.StatusRefs.Held)) := do
  let some k ← headNumberOf url | return none
  if k == n then return some (k, [])
  let site := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let .ok raw ← forgeGet s!"{site}/api/cli/rows/{k}" | return none
  return (Mochi.Remote.StatusRefs.rowsB.decode raw).map fun (k, rs) => (k, rs.map fun r => (r.2.1, r.2.2))

/-- Before a landing: how many files main changed since its base that it still holds at the
base's version without having edited them. Unknown (no fact, no note) when the workspace
kept no manifest or the server publishes none for main's head, as while main is forked. -/
def noteStaleCopies (url ws : String) (inp : Mochi.Remote.InputB)
    (headManifest : Option (Nat × Mochi.Remote.StatusRefs.Held)) : IO Unit := do
  let some (.change n) := Mochi.Impl.Agent.Base.parse inp.base.toList | return
  let some (k, head) := headManifest | return
  if k == n then Mochi.Shell.Telemetry.put "stale" 0; return
  let some (m, base) ← readRows ws | return
  if m != n then return
  let some (b, fs) ← readStatusBasis url ws | return
  if b != n then return
  let mine := Std.HashMap.ofList inp.files
  let was := Std.HashMap.ofList fs
  let stale := Mochi.Shell.Telemetry.staleCopies base head fun p => mine[p]? != was[p]?
  Mochi.Shell.Telemetry.put "stale" stale.length
  unless stale.isEmpty do
    let names := ", ".intercalate ((stale.take 5).map ("/".intercalate ·))
    let more := if stale.length > 5 then s!" and {stale.length - 5} more" else ""
    (← IO.getStderr).putStr
      s!"note: main changed {stale.length} file(s) since change {n} that you did not edit: {names}{more}. Run `mochi refresh {ws}` and review the updated files before submitting again.\n"

/-- Materialise a checkout from what a local workspace already holds
(C31-R-wsnew-delta): its base's dictionary, which is that base's canonical
content and NOT that workspace's working tree, so an agent's own edits can
never leak into a fresh checkout. Returns the manifest to send, so the reply
carries only the files whose text ids differ from it. Any mismatch -- no
manifest, no dictionary, a manifest for another change, an existing directory
-- returns `none` and leaves the ordinary whole-tree checkout. -/
def reuseFrom (url old new : String) :
    IO (Option (Mochi.Remote.StatusRefs.Held × Mochi.Impl.Fast.WorkspaceB)) := do
  let some (rn, held) ← readRows old | return none
  -- Earlier clients saved only the files a compact checkout sent as its base, and a tree
  -- laid down from that lacks the rest. The manifest names every file, so ask it.
  -- A workspace that has moved since keeps the base it was made with, which is the manifest's.
  let some fs := Mochi.Remote.WorkspaceDiff.heldBase rn (← readStatusRoot url old) (some (rn, held))
    | return none
  if fs.isEmpty then return none
  let dir := Mochi.Impl.Agent.wsDir new
  if ← Fs.pathExists dir then return none
  try
    for pb in fs do
      let f : System.FilePath := Mochi.Impl.Agent.underDir dir pb.1
      if let some d := f.parent then Fs.createDirAll d
      -- through the machine cache, as a delivered file is, so workspaces share their disk
      Mochi.Shell.Cas.materialize f pb.2
    return some (held, fs)
  catch _ =>
    -- a half-written tree is worse than none: take it back and use the whole checkout
    try Fs.removeDirAll dir catch _ => pure ()
    return none

/-- Make a checkout of main's head from a workspace beside it: of those that keep a manifest
from the same server, the one whose manifest is newest, or the next if its base no longer
matches. The manifest is sent with the request, so one over 1 MiB is not worth sending. A
poor choice only means a longer reply. -/
def reuseSibling (url new : String) :
    IO (Option (Mochi.Remote.StatusRefs.Held × Mochi.Impl.Fast.WorkspaceB)) := do
  let some root := (Mochi.Impl.Agent.wsDir new : System.FilePath).parent | return none
  let mut found : Array (Nat × String) := #[]
  try
    for e in ← Fs.readDir root do
      let d := e.path / mochiDir
      let n ← try
          if e.fileName == new || (← Fs.metadata (d / "rows")).byteSize > 1048576 then pure none
          else if (← Fs.readFile (d / "remote")).trimAscii.toString != url then pure none
          else pure ((← readRows e.fileName).map (·.1))
        catch _ => pure none
      if let some n := n then found := found.push (n, e.fileName)
  catch _ => pure ()
  for (_, old) in (found.qsort fun a b => a.1 > b.1).toList.take 3 do
    if let some r ← reuseFrom url old new then return some r
  return none

/-- Take away the staged files a reply cannot be written over: a file where it has a
directory, and a directory where it has a file. -/
def clearStaged (ws : String) (old delta : Mochi.Impl.Fast.WorkspaceB) : IO Unit := do
  let dir := Mochi.Impl.Agent.wsDir ws
  let files : Std.HashSet (List String) := old.foldl (fun s f => s.insert f.1) {}
  let above (p : List String) := (List.range p.length).drop 1 |>.map p.take
  let dirs : Std.HashSet (List String) := old.foldl (fun s f => (above f.1).foldl (·.insert ·) s) {}
  for (p, _) in delta do
    for q in above p do
      if files.contains q then
        try Fs.removeFile (Mochi.Impl.Agent.underDir dir q) catch _ => pure ()
    if dirs.contains p then
      try Fs.removeDirAll (Mochi.Impl.Agent.underDir dir p) catch _ => pure ()

/-- Take away the staged files the new base does not have. A whole-tree reply names no
deletions, so the base decides and not the reply. -/
def dropStaged (ws : String) (old : Mochi.Impl.Fast.WorkspaceB) (base : List (List String)) : IO Unit := do
  let keep : Std.HashSet (List String) := base.foldl (·.insert ·) {}
  for (p, _) in old do
    unless keep.contains p do
      try Fs.removeFile (Mochi.Impl.Agent.underDir (Mochi.Impl.Agent.wsDir ws) p) catch _ => pure ()

/-- Write a dictionary the checkout already delivered, under the base the
workspace records: the same file and the same encoding `primeStatusBasis`
writes, without its transfer. -/
def primeStatusBasisFrom (url ws : String) (fs : Mochi.Impl.Fast.WorkspaceB) : IO Unit := do
  let b ← readArr (Mochi.Impl.Agent.baseFile (Mochi.Impl.Agent.wsDir ws))
  let some (.change n) := Mochi.Impl.Agent.Base.parse b.toList | return
  writeStatusBasis url ws n fs

def primeStatusBasis (url ws : String) : IO Unit := do
  let b ← readArr (Mochi.Impl.Agent.baseFile (Mochi.Impl.Agent.wsDir ws))
  let some (.change n) := Mochi.Impl.Agent.Base.parse b.toList | return
  if let some (_, fs) ← fetchStatusBasis url n none then writeStatusBasis url ws n fs

/-- Unsupported transports, malformed metadata and unavailable canonical bases
fall back to the unchanged agent request. Status is read-only, so retrying
cannot duplicate a write. The returned body is the original response body. -/
def postStatusRefs (url ws : String) (j : Bool) (inp : Mochi.Remote.InputB)
    (deadline : Option Nat := none) :
    IO (Option ByteArray) := do
  let some (.change n) := Mochi.Impl.Agent.Base.parse inp.base.toList | return none
  -- Discover the feature with a bounded GET before uploading any file bytes.
  -- An older/mapped server can reject it cheaply; never send two full trees.
  let mut cached ← readStatusBasis url ws
  if cached.isNone then
    if deadline.isSome then
      -- GC must not manufacture activity in the tree it is rechecking.
      cached ← fetchStatusBasis url n deadline
    else
      primeStatusBasis url ws
      cached ← readStatusBasis url ws
  if cached.isNone then return none
  let (k, fs) := cached.getD (n, [])
  let req := (ws, j, n, k, Mochi.Remote.StatusRefs.pack fs inp.files)
  let base := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let .ok raw ← httpPost (base ++ "/api/cli/status")
      (Mochi.Remote.StatusRefs.encode Mochi.Remote.StatusRefs.requestB req) (← statusLimit deadline) | return none
  let some (body, hint) := Mochi.Remote.StatusRefs.envelopeB.decode raw | return none
  if let some (m, refs) := hint then
    if deadline.isNone && m == n && cached.map (·.1) != some n then
      if let some canonical := Mochi.Remote.StatusRefs.unpack inp.files refs then
        writeStatusTip url ws n canonical
  return some body

/-- `--from WS`, taken out of the arguments before `parseA` sees them. -/
def takeFrom : List String → Option String × List String
  | "--from" :: ws :: rest => (some ws, rest)
  | a :: rest => let (f, r) := takeFrom rest; (f, a :: r)
  | [] => (none, [])

/-- `--reuse WS`: materialise this checkout from a copy of WS rather than from
the whole tree over the wire (C31-R-wsnew-delta). Taken out before `parseA`. -/
def takeReuse : List String → Option String × List String
  | "--reuse" :: ws :: rest => (some ws, rest)
  | a :: rest => let (f, r) := takeReuse rest; (f, a :: r)
  | [] => (none, [])

/-! ## `--base green` (K-green-head)

Green is the newest revision whose statements the box checked against the last
green one: `mochi-statement-check` publishes it as `URL/statements/green.json`
(`{at, heads, context, checked}`), and `at` is the revision. A workspace based on
it is an ORDINARY `--base N` checkout -- the token is resolved to that number
here, before `parseA`, so the base marker, the store and every proof about them
are untouched. Main stays the record; green is a second, lagging pointer that
never advances past a landing the gate did not pass (the Kensa coordinator's
option (a), approved by Kiran).

It is a served read, so it needs `--remote`, and a green that cannot be read is a
refusal rather than a silent fall back to head: checking out the wrong revision is
worse than not checking one out. -/

/-- Does this command ask for `--base green`? -/
def wantsGreen : List String → Bool
  | "--base" :: "green" :: _ => true
  | _ :: rest => wantsGreen rest
  | [] => false

/-- `--base green` replaced by `--base N`, so `parseA` sees the command it knows. -/
def withGreenBase (n : Nat) : List String → List String
  | "--base" :: "green" :: rest => "--base" :: toString n :: rest
  | a :: rest => a :: withGreenBase n rest
  | [] => []

/-- The green revision a remote publishes, or why it could not be read. -/
def greenAt (url : String) : IO (Except String Nat) := do
  let base := if url.endsWith "/" then (url.dropEnd 1).toString else url
  match ← forgeGet s!"{base}/statements/green.json" with
  | .error e => return .error e
  | .ok b =>
    let some s := String.fromUTF8? b
      | return .error "error: this remote's green pointer is not text; nothing was checked out\n"
    -- trimmed, as the client's other JSON reads are: the file is written with a
    -- trailing newline and `Json.parse` does not tolerate one
    let some j := Mochi.Forge.Json.parse s.trimAscii.toString.toList
      | return .error "error: this remote's green pointer is not JSON; nothing was checked out\n"
    match Mochi.Impl.Agent.Workspaces.field j "at" with
    | some (.num n) => return .ok n
    | _ => return .error "error: this remote's green pointer names no revision (no `at`); nothing was checked out\n"

/-- The numbered checkout is authoritative for both diff and carry. -/
def workspaceBasis (url : Option String) (n : Nat) : IO (Except String Mochi.Impl.Fast.WorkspaceB) := do
  match url with
  | some u =>
    let u := if u.endsWith "/" then (u.dropEnd 1).toString else u
    let .ok b ← forgeGet s!"{u}/api/cli/diff-basis/{n}"
      | return .error "the remote cannot supply this workspace base\n"
    let some (k, fs) := Mochi.Remote.StatusRefs.basisB.decode b
      | return .error "invalid workspace base\n"
    if k != n then return .error "the remote returned a different workspace base\n"
    return .ok fs
  | none =>
    let some (ob, lb) ← readLockFreeA 200 | return .error "cannot read a stable local store\n"
    let .ok st := Mochi.Impl.Fast.FState.loadB ob lb | return .error "unreadable local store\n"
    if !st.mainSet.contains n then return .error s!"change {n} has not landed\n"
    return .ok (Mochi.Foot.RefreshRd.viewFilesAnyB (Mochi.Foot.Rd.ofState st) (some n))

namespace Carry
open Mochi.Impl.Agent Mochi.Impl.Agent.RefreshModePolicy Mochi.Impl.Fast

/-- Only replace a path if it still has its original value. Absence, bytes
and mode participate in the same comparison. -/
def select {α : Type} [DecidableEq α] (base mine dest : α) : Option α :=
  if mine = base ∨ mine = dest then some dest else if dest = base then some mine else none

theorem select_spec {α : Type} [DecidableEq α] {base mine dest result : α}
    (h : select base mine dest = some result) :
    (dest ≠ base → result = dest) ∧ (mine ≠ base → result = mine) := by
  unfold select at h
  split at h
  · rename_i eq
    cases h
    exact ⟨fun _ => rfl, fun ne => (eq.resolve_left ne).symm⟩
  · split at h
    · rename_i eq
      cases h
      exact ⟨fun ne => False.elim (ne eq),fun _ => rfl⟩
    · contradiction

def index (files : WorkspaceB) (modes : List (String × Mode)) :=
  let m := firstMap modes
  firstMap (files.map fun (p,b) => (p,(b,m[pathStr p]?.getD .plain)))

def run (url : Option String) (oldWs newWs : String) (json : Bool) : IO UInt32 := do
  let fail (reason : String) : IO UInt32 := do
    (← IO.getStderr).putStr s!"refused: --from {oldWs}: {reason}. Review the original edits in {oldWs}.\n"
    return 1
  unless validWsName oldWs && oldWs != newWs do return ← fail "invalid source workspace"
  let src := wsDir oldWs
  let dir := wsDir newWs
  let old ← Mochi.Shell.ProjectGuard.readMark src
  let dst ← Mochi.Shell.ProjectGuard.readMark dir
  unless old.project.isSome && old.project == dst.project do return ← fail "project identity mismatch"
  let input ← statusInputB oldWs
  let some (.change n) := Base.parse input.base.toList | return ← fail "no numbered source base"
  let .ok files ← workspaceBasis url n | return ← fail "cannot verify source base"
  let base := index files (decodeModes (parseModes (← readModes src)))
  let mine := index input.files (observed (← walkModes src true))
  let dest := index (← walkB dir []) (observed (← walkModes dir true))
  let mut writes : List (String × File) := []
  let mut drops : List String := []
  -- Validate the complete overlay before touching any destination file.
  for p in (Std.HashSet.ofList (files.map Prod.fst ++ input.files.map Prod.fst)).toList do
    let rel := pathStr p
    let some wanted := select base[p]? mine[p]? dest[p]?
      | return ← fail s!"both workspaces changed {rel}"
    if wanted == dest[p]? then continue
    if p.any (fun q => ["", ".", "..", ".mochi"].contains q || q.contains '/' || q.contains '\n') ||
        (← modeParentsBlocked dir rel) then return ← fail s!"obstructed path {rel}"
    match ← symlinkKind (dir ++ "/" ++ rel) with
    | some .dir | some .other => return ← fail s!"obstructed path {rel}"
    | _ => pure ()
    match wanted with
    | some (b,m) => writes := (rel,⟨b,m⟩) :: writes
    | none => drops := rel :: drops
  for rel in drops do Fs.removeFile (dir ++ "/" ++ rel)
  for (rel,file) in writes do
    let path := (dir : System.FilePath) / rel
    if let some parent := path.parent then Fs.createDirAll parent
    if let some .symlink ← symlinkKind path.toString then Fs.removeFile path
    writeFileR path file.bytes 2
  -- `select` has already settled every mode.
  applyModeEdits dir [] (writes.map fun (p,f) => (p,f.mode)) [] {}
  unless json do
    (← IO.getStdout).putStr s!"carried {writes.length} changed or added and {drops.length} removed path(s) from {oldWs} into {newWs}\n"
  return 0
end Carry


def remoteAgent (url : String) (cmd : Mochi.Impl.Agent.ACmd) (showAll : Bool := false)
    (adoptWorkspace : Bool := false) (projectOverride : Bool := false)
    (reuseWs : Option String := none) : IO UInt32 := do
  reportRemote.set (some url)
  let short := ConflictView.brief showAll cmd
  let cmd := if short then Mochi.Impl.Agent.ACmd.conflicts true else cmd
  -- C27-R-cross-project-land: a workspace recorded against one project, given another
  -- project's --remote, used to land its whole tree into that project with exit 0. The
  -- comparison is proved (`Impl.Agent.ProjectGuard`); this is the only place every
  -- remote agent command passes through, and the check is before the request is built,
  -- so a refusal cannot have planned anything.
  let deadline ← match cmd with
    | .status .. => do
      let secs := (← IO.getEnv "MOCHI_GC_STATUS_SECONDS").bind String.toNat?
      let start ← IO.monoMsNow
      pure (secs.map fun n => start + n * 1000)
    | _ => pure none
  -- asked for beside the project check and the reading of the workspace, so a land hardly waits
  let headManifest ← match cmd with
    | .land ws .. => do
      match Mochi.Impl.Agent.Base.parse (← readOrEmpty (Mochi.Impl.Agent.baseFile (Mochi.Impl.Agent.wsDir ws))) with
      | some (.change n) => some <$> IO.asTask (prio := .dedicated) (headRows url n)
      | _ => pure none
    | _ => pure none
  let project ← if (Mochi.Shell.ProjectGuard.wsDirOf cmd).isSome then
      projectIdOf url (← statusLimit deadline)
    else pure none
  if let some acts ← Mochi.Shell.ProjectGuard.check cmd url project projectOverride then
    return codeOf acts (← performAll acts)
  -- the modes file as it stands before the command, for the drop half
  -- (C27-R-refresh-cannot-drop-modes): a mode it names and the reply's does not was dropped
  let beforeModes ← match cmd with
    | .wsNew ws .. | .wsView ws _ | .refresh ws .. => readModes (Mochi.Impl.Agent.wsDir ws)
    | _ => pure ""
  -- C31-G5: files as byte arrays and the request written into one buffer
  -- (`encodeAgentB_eq`: the bytes of `encodeReq (.agent cmd inp.toInput)`)
  let inp ← match cmd with
    | .status ws _ => statusInputB ws
    | _ => agentInputB cmd
  PrivateProposal.remember cmd (Thunk.mk fun _ => Mochi.Remote.encodeAgentB cmd inp)
  if let (.land ws .., some t) := (cmd, headManifest) then
    if let .ok r := t.get then noteStaleCopies url ws inp r
  -- C31-R-wsnew-delta: the input is read first -- a fresh checkout sends an
  -- empty one, and `agentInputB` reads the workspace directory, so staging the
  -- tree before this would make the daemon answer "workspace already exists"
  -- from our own staged files.
  let reuseHeld ← match cmd, reuseWs with
    | .wsNew nm _ _, some old => reuseFrom url old nm
    | .wsNew nm none _, none => reuseSibling url nm
    | _, _ => pure none
  let unstage : IO Unit := do
    if let (some _, .wsNew nm _ _) := (reuseHeld, cmd) then
      -- refused or unanswered: take back the tree this run laid down, rather
      -- than leaving a directory that looks like a checkout and is not one
      try Fs.removeDirAll (Mochi.Impl.Agent.wsDir nm) catch _ => pure ()
  let compact ← match cmd with
    | .status ws j => postStatusRefs url ws j inp deadline
    | _ => pure none
  let reply ← match compact with
    | some b => pure (.ok b)
    | none =>
      let lease ← CoordIO.tokenFor cmd
      -- MOCHI_AUTOMATION=1 marks one of OUR OWN automation jobs -- the statement checker,
      -- the build-cache fill, auto-check, auto-join -- so the daemon can hold it to one
      -- planning slot and answer its checkout off the commit lane (board SPEED). An env
      -- var rather than a flag, because `headws` already sets the environment and every
      -- automation caller goes through it. It is only ever a request to be DEPRIORITISED:
      -- the daemon still tests the plan before it acts on it, so a client that sets this
      -- when it should not gets a slower request, never a skipped check.
      let auto ← IO.getEnv "MOCHI_AUTOMATION"
      let qs := lease.toList.map Mochi.Coord.leaseParam ++ (if adoptWorkspace then ["mochi-adopt=1"] else []) ++
        (if auto == some "1" then ["mochi-auto=1"] else [])
      let endpoint := Mochi.Remote.endpoint url ++
        (if qs.isEmpty then "" else "?" ++ "&".intercalate qs)
      let body := Mochi.Remote.encodeAgentB cmd inp
      match reuseHeld with
      | some (held, _) =>
        -- C31-R-wsnew-delta: the same request with the manifest of what this
        -- client already holds beside it. The daemon plans, reserves and audits
        -- the inner request exactly as `/api/v1` does and subtracts the files
        -- whose text ids match, so the query (adoption, automation, the lease,
        -- the project identity) travels with it unchanged.
        let site := if url.endsWith "/" then (url.dropEnd 1).toString else url
        httpPost (site ++ "/api/cli/checkout" ++ (if qs.isEmpty then "" else "?" ++ "&".intercalate qs))
          (Mochi.Remote.StatusRefs.encode Mochi.Remote.StatusRefs.checkoutB (held, body))
          (← statusLimit deadline)
      | none =>
        let supported := ((← projectIdSeen.get).lookup url).any Prod.snd
        let wire ← if supported then
            Mochi.Shell.Telemetry.timed "pack_ms" (Mochi.Shell.Upload.encode body)
          else pure body
        Mochi.Shell.Telemetry.put "input_bytes" body.size
        Mochi.Shell.Telemetry.put "upload_bytes" wire.size
        httpPost endpoint wire (← statusLimit deadline)
  if let some endMs := deadline then
    if (← IO.monoMsNow) >= endMs then return 1
  match reply with
  | .error e => unstage; (← IO.getStderr).putStr e; return 1
  | .ok b =>
    if let some c ← refusedOld url b then return c
    if let some m := Mochi.Remote.versionErrorB b then (← IO.getStderr).putStr ("error: " ++ m); return 1
    -- C31-G5 step 2: the reply decoded in place, payloads as slices of it
    -- (`decodeRespB_eq`, `clientActsB_eq`: the actions of `clientActs cmd (decodeResp b.toList)`)
    let msB := Mochi.Remote.clientActsB cmd (Mochi.Remote.decodeRespB b)
    if short then
      let acts := ConflictView.present true (msB.map Mochi.Remote.ActionB.toAction)
      return codeOf acts (← performAll acts)
    -- Over staged files the reply's own deletions are left out: one may name a path that is
    -- now a directory. `dropStaged` makes them below, from the new base.
    let msB ← match reuseHeld, cmd with
      | some (_, old), .wsNew ws .. => do
        clearStaged ws old ((checkoutWrites ws msB).getD [])
        pure (msB.filter fun a => match a with | .rmtree _ => false | _ => true)
      | _, _ => pure msB
    let ok ← Telemetry.timed "apply" (performAllB msB)
    let codeA : UInt32 := match Mochi.Remote.exitOfB msB with
      | some n => n.toUInt32
      | none => if ok then 0 else 1
    if ok && codeA == 0 then
      -- A large checkout may exceed the 128 MiB dictionary limit. Skip
      -- speculative transfer. Status still has its usual uncached path.
      if let .wsNew ws .. := cmd then
        -- the manifest of this base, so a checkout made from this workspace
        -- can say what it already holds
        primeRows url ws
        if b.size ≤ 128 * 1024 * 1024 then
          -- the bytes just delivered, or the canonical GET when they are not the base's.
          -- A compact checkout delivers only what differs: the rest is the base it was laid
          -- down from, and the new manifest says which files there are.
          let whole ← match reuseHeld with
            | none => pure (basisOfCheckout ws msB)
            | some (_, old) => do
              let some delta := checkoutWrites ws msB | pure none
              let some (_, rows) ← readRows ws | pure none
              pure (Mochi.Remote.WorkspaceDiff.ofRows
                (Mochi.Remote.WorkspaceDiff.overlay delta old) rows)
          match whole with
          | some fs => primeStatusBasisFrom url ws fs
          | none => primeStatusBasis url ws
        if let some (_, old) := reuseHeld then
          let now ← readArr (Mochi.Impl.Agent.baseFile (Mochi.Impl.Agent.wsDir ws))
          let some (.change n) := Mochi.Impl.Agent.Base.parse now.toList | do
            unstage
            (← IO.getStderr).putStr "error: the checkout has no base\n"
            return 1
          -- which files change `n` has: from its base, else from its manifest
          let known ← match ← readStatusBasis url ws with
            | some (k, fs) => pure (if k == n then some (fs.map (·.1)) else none)
            | none => pure none
          let known ← match known with
            | some ps => pure (some ps)
            | none => pure ((← readRows ws).bind fun (k, rows) => if k == n then some (rows.map (·.1)) else none)
          match known with
          | some ps => dropStaged ws old ps
          | none =>
            -- neither is served, as for a base with a conflicted file just landed: take the
            -- tree again whole, at the change the reply named
            unstage
            let again : Mochi.Impl.Agent.ACmd := .wsNew ws (some n) cmd.json
            let reply ← httpPost (Mochi.Remote.endpoint url) (Mochi.Remote.encodeAgentB again inp)
              (← statusLimit deadline)
            let written ← match reply with
              | .ok b2 => performAllB ((Mochi.Remote.clientActsB again (Mochi.Remote.decodeRespB b2)).filter
                  fun a => match a with | .write .. => true | _ => false)
              | .error e => do (← IO.getStderr).putStr e; pure false
            if !written || !(← Fs.pathExists (Mochi.Impl.Agent.baseFile (Mochi.Impl.Agent.wsDir ws))) then
              unstage
              (← IO.getStderr).putStr "error: the checkout is incomplete; run the command again\n"
              return 1
      -- C27-R-modes: the bits and symlinks the checkout could only write down
      match cmd with
      | .wsNew ws .. | .wsView ws _ | .refresh ws .. =>
        Telemetry.timed "apply" (applyModes (Mochi.Impl.Agent.wsDir ws) beforeModes)
      | _ => pure ()
    let h := timeCapHint b
    unless h.isEmpty do (← IO.getStderr).putStr h
    -- C31-G9: a resolve whose items stay open (exit 5) said only "flags: clean" in text
    if let .resolve _ ws .. := cmd then
      if !cmd.json && codeA == 5 && !(outText (msB.map Mochi.Remote.ActionB.toAction)).startsWith "already_resolved" then
        (← IO.getStderr).putStr (s!"hint: the requested resolution is incomplete (exit 5; " ++
          "`mochi conflicts --remote URL` says why). Most often the workspace is behind them: run " ++
          s!"`mochi refresh {ws} --remote URL`, check the files, rerun the tests, then resolve again.\n")
    return codeA

/-- Only a fresh clone receives raw history. -/
private def populateClone (url : String) : IO UInt32 := do
  reportRemote.set (some url)
  let co := ByteArray.empty
  let cl := ByteArray.empty
  match ← httpPost (Mochi.Remote.readEndpoint url) (Mochi.Remote.PullClientB.request co) with
  | .error e => (← IO.getStderr).putStr e; return 1
  | .ok b =>
    let decoded := Mochi.Remote.decodeRespB b
    if Mochi.Remote.PullClientB.upgradeDecoded b decoded then
      if let some c ← refusedOld url b then return c
    if let some m := Mochi.Remote.versionErrorB b then (← IO.getStderr).putStr ("error: " ++ m); return 1
    let some r := decoded | do
      (← IO.getStderr).putStr "error: malformed reply from the remote\n"; return 1
    let r := Mochi.Remote.PullClientB.finish cl r
    let some (co', cl') ← Mochi.Shell.PullStore.boot | do
      (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"; return 1
    match Mochi.Remote.PullClientB.checkedStore co cl co' cl' with
    | .error msgs => return codeOf msgs (← performAll msgs)
    | .ok _ =>
      let (batch, msgs) := Mochi.Remote.PullClientB.apply co cl r
      match batch with
      | none => return codeOf msgs (← performAll msgs)
      | some batch =>
        -- The transport cannot append to an existing WAL. Recheck the
        -- empty origin and lock after planning, immediately before commit.
        unless ← stillLocked "clone" do return 1
        let some (co'', cl'') ← Mochi.Shell.PullStore.boot | do
          (← IO.getStderr).putStr "error: a system call failed; the next mochi command will recover the store\n"; return 1
        match Mochi.Remote.PullClientB.checkedStore co cl co'' cl'' with
        | .error msgs => return codeOf msgs (← performAll msgs)
        | .ok (objectSize, logSize) =>
          let code ← Mochi.Shell.PullStore.commit (.serve objectSize logSize) batch msgs
          let (o1, l1) ← Mochi.Shell.storeSizes
          if o1 == objectSize && l1 == logSize then return code
          unless ← Mochi.Shell.appendedIsB objectSize logSize batch do
            unless ← Mochi.Shell.loadsOrRollback objectSize logSize "this clone's own append" do return 1
          return code

/-- `mochi clone URL [DIR]`: a new store in `DIR` holding the remote's. -/
def clone (url dir : String) : IO UInt32 := do
  reportRemote.set (some url)
  if ← Fs.pathExists ((dir : System.FilePath) / mochiDir) then
    (← IO.getStderr).putStr s!"error: {dir} already has a store\n"; return 1
  let made := !(← Fs.pathExists dir)
  Fs.createDirAll dir
  let top ← IO.currentDir
  IO.Process.setCurrentDir dir
  heldLock.set none; storeBusy.set false
  Fs.createDir mochiDir
  storeBusy.set true
  unless ← waitLock do (← IO.getStderr).putStr busyWrite; return 1
  let code ← populateClone url
  if code = 0 then writeFileR Mochi.Remote.remoteFile (url ++ "\n").toUTF8 2
  else
    -- a clone that failed leaves nothing behind (so running it again works)
    if let some h ← heldLock.get then unlockStore h
    heldLock.set none
    try Fs.removeDirAll mochiDir catch _ => pure ()
    IO.Process.setCurrentDir top
    if made then try Fs.removeDirAll dir catch _ => pure ()
  return code

/-- Read exactly `n` bytes (fewer only at the end of the stream), copying them to `keep`. -/
def readExact (src keep : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  while out.size < n do
    let chunk ← src.read (min (n - out.size) 262144).toUSize
    if chunk.isEmpty then break
    keep.write chunk
    out := out ++ chunk
  return out

/-- Copy `n` bytes to `keep` without holding them; whether all came. -/
def skipExact (src keep : IO.FS.Handle) (n : Nat) : IO Bool := do
  let mut left := n
  while left > 0 do
    let chunk ← src.read (min left 262144).toUSize
    if chunk.isEmpty then return false
    keep.write chunk
    left := left - chunk.size
  return true

/-- A frame's length (`encNat`, ended by a byte below 128), read a byte at a time;
`none` at the end of the stream, `some none` if it ends inside the length. -/
def readLen (src keep : IO.FS.Handle) : IO (Option (Option Nat)) := do
  let mut bs := ByteArray.empty
  repeat
    let b ← src.read 1
    if b.isEmpty then return if bs.isEmpty then none else some none
    keep.write b
    bs := bs ++ b
    if b[0]! < 128 then break
  return some ((Mochi.Impl.BCodec.decNatB bs 0).bind fun (n, j) => if j == bs.size then some n else none)

/-- The frames of a stream (`HeadCk.unframes`), as they arrive: frame `i` goes to `k i`, or is
only copied to `keep` when `skip i`. Every byte read is copied to `keep`. The count of frames. -/
def eachFrame (src keep : IO.FS.Handle) (skip : Nat → Bool) (k : Nat → ByteArray → IO (Except String Unit)) :
    IO (Except String Nat) := do
  let mut i := 0
  repeat
    match ← readLen src keep with
    | none => break
    | some none => return .error "the stream ended inside a frame's length"
    | some (some n) =>
      if skip i then
        unless ← skipExact src keep n do return .error "the stream ended inside a frame"
      else
        let p ← readExact src keep n
        if p.size != n then return .error "the stream ended inside a frame"
        match ← k i p with
        | .error e => return .error e
        | .ok () => pure ()
      i := i + 1
  return .ok i

/-- `mochi clone --head URL DIR`: main's files, streamed one file at a time, and the stream kept as
`.mochi/headck` (C27-R-clone). Each file is `fileOfRec` of its frame: for the remote's state,
main's bytes (`streamFiles_eq`, `cloneFiles_eq`). -/
def cloneHead (url dir : String) : IO UInt32 := do
  reportRemote.set (some url)
  let err ← IO.getStderr
  let d : System.FilePath := dir
  if ← Fs.pathExists (d / mochiDir) then err.putStr s!"error: {dir} already has a store\n"; return 1
  let made := !(← Fs.pathExists d)
  Fs.createDirAll d
  Fs.createDir (d / mochiDir)
  let child ← spawnGet #["-sS", "--fail-with-body"] (Mochi.Remote.HeadCk.ckStreamEndpoint url)
  let errTask ← IO.asTask child.stderr.readToEnd
  let hdr ← IO.mkRef (none : Option Mochi.Remote.HeadCk.Hdr)
  let written ← IO.mkRef 0
  let conflicted ← IO.mkRef ([] : List String)
  let r ← IO.FS.withFile (d / Mochi.Remote.HeadCk.headckFile) .write fun keep =>
    -- frame 1, the tree, is kept in `.mochi/headck` and not decoded (the files do not need it)
    eachFrame child.stdout keep (· == 1) fun _ p => do
      match ← hdr.get with
      | none =>
        match Mochi.Remote.HeadCk.hdrB.decode p with
        | none => return .error "malformed checkpoint header"
        | some h => hdr.set (some h); return .ok ()
      | some _ =>
        match Mochi.Remote.HeadCk.recB.decode p with
        | none => return .error "malformed file record"
        | some rc =>
          let (path, ob) := Mochi.Remote.HeadCk.fileOfRecB rc
          if !Mochi.Remote.HeadCk.safePath path then
            return .error s!"unsafe path {String.intercalate "/" path}"
          match ob with
          | some bytes =>
            let f := path.foldl (fun (acc : System.FilePath) (c : String) => acc / c) d
            if let some par := f.parent then Fs.createDirAll par
            Fs.writeBinFile f bytes
            written.modify (· + 1)
          | none => conflicted.modify (String.intercalate "/" path :: ·)
          return .ok ()
  let code ← child.wait
  let e ← IO.ofExcept errTask.get
  let fail (m : String) : IO UInt32 := do
    err.putStr m
    try Fs.removeDirAll (d / mochiDir) catch _ => pure ()
    if made then try Fs.removeDirAll d catch _ => pure ()
    return 1
  if code != 0 then
    return ← fail s!"error: the remote refused or could not be reached ({e.trimAscii})\n"
  match r, ← hdr.get with
  | .error m, _ => fail s!"error: refusing the remote's checkpoint: {m}\n"
  | .ok _, none => fail "error: the remote sent no checkpoint\n"
  | .ok n, some h =>
    if n != h.count + 2 then
      return ← fail s!"error: the checkpoint was cut short ({n - 2} of {h.count} files)\n"
    Fs.writeFile (d / Mochi.Remote.remoteFile) (url ++ "\n")
    (← IO.getStdout).putStr s!"cloned main from {url}: {← written.get} files, change {h.fp.changes}, history on the remote\n"
    let cs ← conflicted.get
    unless cs.isEmpty do
      let l := String.intercalate ", " cs.reverse
      (← IO.getStdout).putStr s!"conflicted on main (not written): {l}\n"
    return 0

/-- The remote a store was cloned from. -/
def savedRemote : IO (Option String) := do
  let f : System.FilePath := Mochi.Remote.remoteFile
  if ← Fs.pathExists f then return some (← Fs.readFile f).trimAscii.toString else return none

/-- The workspace `mochi` was started in, when it was started inside `ws/NAME`
(`main` then runs from the store's directory, so `.mochi` there is the store's,
never the workspace's own `.mochi`). -/
initialize startWs : IO.Ref (Option String) ← IO.mkRef none

/-- The remote a workspace was made from (`ws/NAME/.mochi/remote`, written by
`workspace new --remote`), for an agent command given without `--remote` where
there is no local store: the named workspace's, else the starting workspace's,
else `MOCHI_REMOTE`. -/
def workspaceRemote (cmd : Mochi.Impl.Agent.ACmd) : IO (Option String) := do
  let read (d : String) : IO (Option String) := do
    let f : System.FilePath := (d : System.FilePath) / mochiDir / "remote"
    if ← Fs.pathExists f then
      let u := (← Fs.readFile f).trimAscii.toString
      if !u.isEmpty then return some u
    return none
  if let some d := cmd.dir? then
    if let some u ← read d then return some u
  if let some n ← startWs.get then
    if let some u ← read (Mochi.Impl.Agent.wsDir n) then return some u
  return (← IO.getEnv "MOCHI_REMOTE").filter (!·.isEmpty)

/-- The numbered base of a diff, without fetching the whole tree: the server-sent copy
the workspace already holds when it is that very change (`WorkspaceDiff.heldBase`), else
the base's differing files from the compact status reply (`hintBase`). `none` sends the
caller to the full download. Writes nothing: a diff changes neither side. -/
def diffBaseHeld (url ws : String) (n : Nat) (inp : Mochi.Remote.InputB) :
    IO (Option Mochi.Impl.Fast.WorkspaceB) := do
  let held ← readStatusBasis url ws
  if let some fs := Mochi.Remote.WorkspaceDiff.heldBase n held (← readRows ws) then return some fs
  let some (k, fs) := held | return none
  let req := (ws, false, n, k, Mochi.Remote.StatusRefs.pack fs inp.files)
  let base := if url.endsWith "/" then (url.dropEnd 1).toString else url
  let .ok raw ← httpPost (base ++ "/api/cli/status")
      (Mochi.Remote.StatusRefs.encode Mochi.Remote.StatusRefs.requestB req) #[] | return none
  let some (_, hint) := Mochi.Remote.StatusRefs.envelopeB.decode raw | return none
  return Mochi.Remote.WorkspaceDiff.hintBase n inp.files hint

/-- A read-only workspace comparison. The remote returns the numbered base's
checkout bytes; local stores use that same proved checkout reader. -/
def workspaceDiff (remote : Option String) (ws : String) (json : Bool)
    (projectOverride : Bool := false) : IO UInt32 := do
  let inp ← statusInputB ws
  let some (.change n) := Mochi.Impl.Agent.Base.parse inp.base.toList | do
    (← IO.getStderr).putStr s!"error: {ws} is not a workspace with a numbered base\n"; return 1
  let url ← match remote with
    | some u => pure (some u)
    | none =>
      if ← Fs.pathExists Mochi.Impl.Cli.objFile then pure none
      else do
        match ← workspaceRemote (.status ws json) with
        | some u => pure (some u)
        | none => savedRemote
  -- C27-R-cross-project-land: `mochi diff` fetches the base checkout itself and never
  -- reaches `remoteAgent`, so the guard is repeated here. A diff of one project's tree
  -- against another's main is a confident wrong answer, which is how someone is talked
  -- into the wrong land, so it refuses before the baseline is fetched.
  let mut near : Option Mochi.Impl.Fast.WorkspaceB := none
  if let some u := url then
    reportRemote.set (some u)
    let pid ← projectIdOf u
    if let some acts ← Mochi.Shell.ProjectGuard.checkDir (Mochi.Impl.Agent.wsDir ws) json u
        pid projectOverride then
      return codeOf acts (← performAll acts)
    -- Only a server that answered this client (so, with a private project's token) lets
    -- a held copy stand in for its reply: an unreachable or refusing one refuses below.
    if pid.isSome then near ← diffBaseHeld u ws n inp
  let baseline ← match near with
    | some fs => pure (.ok fs)
    | none => workspaceBasis url n
  let .ok base := baseline | do
    if let .error e := baseline then
      let e := if e.startsWith "error:" then e else "error: " ++ e
      (← IO.getStderr).putStr (if e.endsWith "\n" then e else e ++ "\n")
    return 1
  let mine := Mochi.Impl.Agent.mkWorkspaceB (inp.files.filter fun (p,_) => !p.contains ".mochi")
  let es := Mochi.Remote.WorkspaceDiff.entriesA mine base
  (← IO.getStdout).putStr (Mochi.Remote.WorkspaceDiff.output json ws n es)
  return 0

/-! Coordination commands share the authenticated agent endpoint. They never
walk a workspace or execute actions returned by a server as filesystem edits. -/
namespace Coordination
open Mochi.Coord Mochi.Impl.Agent Mochi.Remote

def output (r : Reply) : IO UInt32 := do
  (← IO.getStdout).putStrLn r.body
  return r.code.toUInt32

/-- Bound both network calls of a waiting poll by the remaining monotonic
budget. Zero is unlimited to curl, so a spent budget gets one millisecond. -/
def pollLimit : IO (Array String) := do
  let some endMs := (← IO.getEnv "MOCHI_WAIT_DEADLINE").bind String.toNat? | return #[]
  let ms := max 1 (endMs - (← IO.monoMsNow))
  return curlLimitMs ms

/-- Each sample runs in its own process so no store lock spans a sleep. -/
partial def waitFor (q : Request) (args : List String) (deadline : Nat) : IO UInt32 := do
  let timedOut := reply q "timeout" 6 "wait timed out. Check conflict status." q.ids q.ids
  let now ← IO.monoMsNow
  if now >= deadline then return ← output timedOut
  let env := #[("MOCHI_WAIT_DEADLINE", some (toString deadline)), ("MOCHI_LOCK_WAIT", some "0"),
               ("MOCHI_AUTO_UPGRADE", some "0")]
  let p ← IO.Process.output { cmd := (← IO.appPath).toString, args := args.toArray, env }
  if (← IO.monoMsNow) >= deadline then return ← output timedOut
  let some e := Mochi.Forge.Json.parse p.stdout.trimAscii.toString.toList |
    return ← output (failure q s!"could not read conflict status: {p.stderr}")
  let status := (Workspaces.strF e "status").getD "error"
  let busy := Workspaces.strF e "error" == some busyWrite
  if busy || status == "contended" || (status == "open" && (Workspaces.strF e "owner").isSome) then
    let now ← IO.monoMsNow
    if now >= deadline then
      return ← output (reply q "timeout" 6 "wait timed out. Check conflict status." q.ids (idsOf e "remaining"))
    IO.sleep (min 1000 (deadline-now)).toUInt32
    return ← waitFor q args deadline
  if q.json then (← IO.getStdout).putStr p.stdout
  else (← IO.getStdout).putStrLn (status ++ ": " ++ (Workspaces.strF e "message").getD p.stdout)
  return p.exitCode

def run (args : List String) (override : Bool) : IO UInt32 := do
  let (url,rest) := takeRemote args
  let some q := parseCli rest | (← IO.getStderr).putStr Mochi.Coord.usage; return 2
  if q.op == "wait" then
    let flags := (← mainArgs.get).filter fun a =>
      a == "--project-override"
    let poll := ["conflict","status","--json"] ++ flags ++ rest.drop 2 ++
      (url.toList.flatMap fun u => ["--remote",u])
    return ← waitFor q poll ((← IO.monoMsNow) + q.timeout*1000)
  unless ← Fs.pathExists (baseFile (wsDir q.ws)) do return ← output (failure q "workspace not found")
  let cmd := control {q with json := true}
  let token ← CoordIO.tokenFor cmd
  let some req := request cmd token | return ← output (failure q "invalid request")
  let mut dest := url
  if dest.isNone && !(← Fs.pathExists objFile) then
    dest ← workspaceRemote cmd
    if dest.isNone then dest ← savedRemote
  let acts ← match dest with
    | some u => do
      if let some acts ← Mochi.Shell.ProjectGuard.check cmd u (← projectIdOf u (← pollLimit)) override then
        return codeOf acts (← performAll acts)
      let endpoint := Mochi.Remote.endpoint u ++ (token.elim "" fun n => "?" ++ leaseParam n)
      match ← httpPost endpoint (encodeAgentB cmd {}) (← pollLimit) with
      | .error e => return ← output (failure q e)
      | .ok raw => pure (clientActsB cmd (decodeRespB raw) |>.map ActionB.toAction)
    | none => do
      unless ← Fs.pathExists objFile do return ← output (failure q "no store or remote")
      unless ← waitLock do return ← output (failure q busyWrite)
      unless ← stillLocked "conflict" do return ← output (failure q "store lock changed")
      let some (ob, lb) ← Mochi.Shell.PullStore.boot | return ← output (failure q "cannot read the store")
      let some tables ← Mochi.Shell.FootRead.tables false ob lb
        | return ← output (failure q "cannot open the store tables")
      let some acts ← admission req "" {} tables lb | return ← output (failure q "coordination refused")
      pure acts
  let body := outText acts
  let some e := Mochi.Forge.Json.parse body.trimAscii.toString.toList |
    let error := acts.findSome? fun | .err s => some s | _ => none
    return ← output (failure q (error.getD "server failed to return a coordination reply. Check client and server versions."))
  let some status := Workspaces.strF e "status" |
    return ← output (failure q ((Workspaces.strF e "error").getD "coordination unsupported"))
  if status == "claimed" || status == "released" then
    try CoordIO.remember q.ws body catch _ =>
      return ← output (failure q "could not record lease. Retry the same claim to recover it.")
  if q.json then (← IO.getStdout).putStr body
  else
    (← IO.getStdout).putStrLn (status ++ ": " ++ (Workspaces.strF e "message").getD "")
    let left := idsOf e "remaining"
    unless left.isEmpty do (← IO.getStdout).putStrLn ("remaining: " ++ " ".intercalate left)
  return codeOf acts true

end Coordination

def run (args : List String) : IO UInt32 := do
  -- `--from OLD` on `workspace new`: carry OLD's edits into the new workspace
  -- (C27-R-land-on-conflicted-base, option D). Taken out here so that `parseA`
  -- sees the command it already knows.
  let (fromWs, args) := takeFrom args
  let (reuseWs, args) := takeReuse args
  -- `--base green`: the green revision is a served read, resolved to its change
  -- number here so that everything after this point is an ordinary `--base N`.
  let args ← if !wantsGreen args then pure args else
    match (Mochi.Remote.takeRemote args).1 with
    | none => do
      (← IO.getStderr).putStr
        "error: --base green needs --remote: green is a revision the server publishes\n"
      return 1
    | some url => do
      match ← greenAt url with
      | .error e => do
        (← IO.getStderr).putStr (if e.endsWith "\n" then e else e ++ "\n")
        return 1
      | .ok n => pure (withGreenBase n args)
  -- C27-R-cross-project-land: the escape hatch for one project reached two ways, taken
  -- out here so `parse`/`parseA` see the command they already know
  let projectOverride := args.contains "--project-override"
  let args := args.filter (· != "--project-override")
  if (Mochi.Remote.takeRemote args).2.head? == some "conflict" then return ← Coordination.run args projectOverride
  let newArgs := args.filter (· != "--adopt")
  let isNew := match Mochi.Impl.Agent.parseA (Mochi.Remote.takeRemote newArgs).2 with
    | some (.wsNew ..) => true
    | _ => false
  let adoptWorkspace := isNew && (args.contains "--adopt" || fromWs.isSome)
  let args := if isNew then newArgs else args
  let rmArgs := args.filter (· != "--discard-unlanded")
  let isRm := match Mochi.Impl.Agent.parseA (Mochi.Remote.takeRemote rmArgs).2 with
    | some (.wsRm ..) => true
    | _ => false
  let discardUnlanded := isRm && args.contains "--discard-unlanded"
  let args := if isRm then rmArgs else args
  if let some cmd := Mochi.Impl.Agent.parseA (Mochi.Remote.takeRemote args).2 then
    rememberActor cmd
  -- Removal admission is local to the client: remote workspaces live here,
  -- and a refusal must happen before dispatching the destructive command.
  if let (url, "diff" :: rest) := Mochi.Remote.takeRemote args then
    let json := rest.contains "--json"
    let rest := rest.filter (· != "--json")
    let ws ← match rest with
      | [] => startWs.get
      | [w] => pure (if w.startsWith "--" then none else some w)
      | _ => pure none
    let some ws := ws | do
      (← IO.getStderr).putStr (Mochi.Shell.Help.forArgs ["diff"])
      return 2
    rememberWorkspace ws (Mochi.Impl.Agent.wsDir ws)
    return ← workspaceDiff url ws json projectOverride
  -- remote commands (C18)
  match args with
  | ["clone", "--head", url] => return ← cloneHead url "."
  | ["clone", "--head", url, dir] => return ← cloneHead url dir
  | ["clone", url] => return ← clone url "."
  | ["clone", url, dir] => return ← clone url dir
  | "build-cache" :: rest =>
    if ← Mochi.Shell.Build.enabled then
      (← IO.getStderr).putStrLn "error: use mochi build"
      return 2
    return ← Mochi.Shell.BuildCache.main rest
  | "toolchain" :: rest => return ← Mochi.Shell.Toolchains.main rest
  | ["version"] | ["--version"] => (← IO.getStdout).putStr Mochi.Remote.versionLine; return 0
  | ["version", "--build"] => (← IO.getStdout).putStr Mochi.Remote.buildLine; return 0
  | "upgrade" :: rest =>
    -- the remote: --remote URL, else the store's (a clone), else MOCHI_REMOTE, else the canonical one
    let dflt := (← savedRemote).getD ((← IO.getEnv "MOCHI_REMOTE").getD Mochi.Shell.Upgrade.defaultUrl)
    let some o := Mochi.Shell.Upgrade.parseOpts dflt rest { url := dflt } | do
      (← IO.getStderr).putStr Mochi.Shell.Upgrade.usage; return 2
    match ← Mochi.Shell.Upgrade.upgrade o with
    | .ok _ => return 0
    | .error e => (← IO.getStderr).putStr s!"error: {e}\n"; return 1
  -- disk for parallel fleets (docs/disk.md)
  | "workspace" :: "gc" :: rest => return ← Mochi.Shell.Disk.gc rest
  | "workspace" :: "list" :: rest => return ← Mochi.Shell.Disk.list rest
  | ["status"] => return ← Mochi.Shell.Disk.status
  | _ => pure ()
  -- `workspace new` refuses below the disk floor, before anything is written
  if let some cmd := Mochi.Impl.Agent.parseA (Mochi.Remote.takeRemote args).2 then
    if let .wsRm ws json := cmd then
      let status ← if discardUnlanded then pure none else do
        let remoteArgs := match (Mochi.Remote.takeRemote args).1 with
          | some u => #["--remote", u]
          | none => #[]
        -- Forward the explicit target assertion to status; edit-loss admission stays active.
        let projectArgs := if projectOverride then #["--project-override"] else #[]
        let statusArgs := #["workspace", "status", ws, "--json"] ++ projectArgs ++ remoteArgs
        let r ← IO.Process.output { cmd := (← IO.appPath).toString, args := statusArgs }
        pure (if r.exitCode == 0 then Mochi.Forge.Json.parse r.stdout.trimAscii.toString.toList else none)
      if let some acts := Mochi.Impl.Agent.WsRemove.refusal discardUnlanded json ws status then
        return codeOf acts (← performAll acts)
      if let some expected ← IO.getEnv "MOCHI_GC_EXPECT" then
        let target := Mochi.Impl.Agent.wsDir ws
        Mochi.Shell.Disk.checkRemoval target expected
        gcTreeRemoval.set (some (Mochi.Shell.Disk.removeWorkspace target expected))
    if let .wsNew .. := cmd then
      if let some m ← Mochi.Shell.Disk.floorCheck then (← IO.getStderr).putStr m; return 1
  if let (some url, rest) := Mochi.Remote.takeRemote args then
    if let some c ← remoteRead url rest then return c
  let logArgs := args.filter fun a => a != "--json" && a != "--fresh"
  match logArgs with
  -- A bare `mochi log` prints the newest 20 lines; a bare `mochi log --json` has always
  -- been the WHOLE log, and tools/decl_measure and the crash tests read it that way, so
  -- it keeps asking for all of it. Only an explicit `-n N` bounds the JSON -- which it
  -- now does (`LogAll.logRows`), local and remote alike.
  | ["log"] =>
    let json := args.contains "--json"
    return ← localLog (if json then 0 else 20) json
  | ["log", "-n", n] =>
    if let some n := n.toNat? then return ← localLog n (args.contains "--json")
  | _ => pure ()
  -- These valid read forms belong to the remote reader, not Cli.parse.
  -- In particular, `show N` means a change; `show PATH` remains local.
  let readArgs := args.filter fun a => a != "--json" && a != "--fresh"
  let remoteForm : Option String := match readArgs with
    | ["blame", _] => some "blame PATH"
    | ["history", _] => some "history PATH"
    | ["show", x] => match Mochi.Forge.CliText.showArg x with
      | .inl _ => some "show N"
      | .inr _ => none
    | _ => none
  if let some form := remoteForm then
    (← IO.getStderr).putStr s!"error: mochi {form} needs --remote URL; run: mochi {form} --remote URL\n"
    return 2
  if let (some url, "search" :: q) := Mochi.Remote.takeRemote args then
    match ← httpPost (Mochi.Remote.readEndpoint url) (Mochi.Remote.encodeReq (.search q)).toByteArray with
    | .error e => (← IO.getStderr).putStr e; return 1
    | .ok b =>
      if let some c ← refusedOld url b then return c
      if let some m := Mochi.Remote.versionError b.toList then (← IO.getStderr).putStr ("error: " ++ m); return 1
      let acts := Mochi.Remote.readActs (Mochi.Remote.decodeResp b.toList)
      return codeOf acts (← performAll acts)
  -- Request the original detailed text only for --all.
  let showAll := args.head? == some "conflicts" && args.contains "--all"
  let args := if showAll then args.filter (· != "--all") else args
  if let (some url, rest) := Mochi.Remote.takeRemote args then
    let some cmd := Mochi.Impl.Agent.parseA rest | do
      (← IO.getStderr).putStr (Mochi.Shell.Help.forArgs rest); return 2
    -- C31-R-wsnew-delta: lay the new checkout down from what a local workspace
    -- already holds, and tell the daemon so, so the reply carries only what
    -- differs. Any mismatch leaves `reuseHeld` none and the whole-tree checkout.
    let code ← remoteAgent url cmd showAll adoptWorkspace projectOverride reuseWs
    -- a workspace remembers its remote, so later commands need no --remote
    if let .wsNew n .. := cmd then
      let d : System.FilePath := (Mochi.Impl.Agent.wsDir n : System.FilePath) / mochiDir
      if code == 0 && (← Fs.isDir d) then
        try Fs.writeFile (d / "remote") (url ++ "\n") catch _ => pure ()
        -- C27-R-project-id: and WHICH project that URL served, so a later command can
        -- tell one project from another even if the URL changes or is reused. Absent
        -- against a server too old to answer, which `ProjectGuard.mismatch` handles by
        -- falling back to the URL.
        if let some pid ← projectIdOf url then
          try Fs.writeFile (d / Mochi.Shell.ProjectGuard.projectFile) (pid ++ "\n") catch _ => pure ()
        if let some old := fromWs then
          return ← Carry.run (some url) old n cmd.json
    return code
  -- agent workflow commands (C13)
  if let some cmd := Mochi.Impl.Agent.parseA args then
    unless ← Fs.pathExists mochiDir do
      if let some url ← workspaceRemote cmd then return ← remoteAgent url cmd showAll adoptWorkspace projectOverride
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`, or give --remote URL for a remote store)\n"; return 1
    -- Serialize the registry sample with the checkout's event append. A lock-free
    -- preflight would allow two clients to acquire the same workspace ID.
    if let .wsNew .. := cmd then
      unless ← waitLock do (← IO.getStderr).putStr busyWrite; return 1
      if let some acts ← Mochi.Shell.WsNewGuard.check adoptWorkspace cmd then
        return codeOf acts (← performAll acts)
    -- the modes file before the command, for the drop half (C27-R-refresh-cannot-drop-modes)
    let beforeModes ← match cmd with
      | .wsNew ws .. | .wsView ws _ | .refresh ws .. => readModes (Mochi.Impl.Agent.wsDir ws)
      | _ => pure ""
    let code ← agent cmd showAll
    if code == 0 then
      match cmd with
      | .wsNew ws .. | .wsView ws _ | .refresh ws .. =>
        applyModes (Mochi.Impl.Agent.wsDir ws) beforeModes
      | _ => pure ()
    if let .wsNew n .. := cmd then
      if code == 0 then
        -- C27-R-project-id: a LOCAL workspace records the project it belongs to as well.
        -- The client has the log here, so the id needs no server. Doing it on both paths
        -- is what keeps `remote_test`'s remote/local workspace parity true, and it means a
        -- workspace made locally is protected too when it is later given a `--remote`.
        let d : System.FilePath := (Mochi.Impl.Agent.wsDir n : System.FilePath) / mochiDir
        if ← Fs.isDir d then
          let lb ← try readArr Mochi.Impl.Cli.logFile catch _ => pure ByteArray.empty
          if let some pid := Mochi.Impl.Agent.ProjectGuard.projectId lb.toList then
            try Fs.writeFile (d / Mochi.Shell.ProjectGuard.projectFile) (pid ++ "\n") catch _ => pure ()
        if let some old := fromWs then
          return ← Carry.run none old n cmd.json
    return code
  -- `mochi search`: read-only, one process of the protocol with no batch
  if let "search" :: rest := args then
    unless ← Fs.pathExists mochiDir do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
    return ← runStore (fun co cl => (none, Mochi.Search.run rest co cl, []))
  if let "forge" :: qs := args then return ← forge qs
  let some cmd := parse args | do
    (← IO.getStderr).putStr (Mochi.Shell.Help.forArgs args); return 2
  match cmd with
  | .init | .recover | .log | .show .. => pure ()
  | _ => (← IO.getStderr).putStr (Mochi.Shell.Help.forArgs args); return 2
  match cmd with
  | .init => pure ()
  | .recover => pure ()
  | _ =>
    unless ← Fs.pathExists mochiDir do
      (← IO.getStderr).putStr "error: no .mochi here (run `mochi init`)\n"; return 1
  match cmd with
  | .log | .show none _ =>
    let acts ← readMapped cmd
    return codeOf acts (← performAll acts)
  | _ => pure ()
  let ck ← readArr (inStore Mochi.Crash.headF)
  let guardCore (b : Option Mochi.Crash.Batch) (msgs : List Action) (hs : List ByteArray) :=
    match b with
    | some _ => (none, [Mochi.Impl.Cli.Action.err "refused: use a checked workspace landing. Nothing written.\n"], [])
    | none => (b,msgs,hs)
  let make : Bytes → Bytes → Option Mochi.Crash.Batch × List Action × List ByteArray := fun co cl =>
    match cmd with
    | .init => (none, [say "initialised .mochi\n"], [])
    | .recover => (none, [say "recovered\n"], [])
    | cmd => Id.run do
      -- as `shellRun`: without the objects first, with them only if asked
      let acts := match Mochi.Impl.Fast.runCB cmd ck cl none [] with
        | [.needObjects] => Mochi.Impl.Fast.runCB cmd ck cl (some co) []
        | acts => acts
      let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
      let hs := acts.filterMap fun a => match a with | .writeHead b => some b | _ => none
      let (b, msgs) := Mochi.Crash.batchOf plain
      return guardCore b msgs hs
  -- the same, with the two files as byte arrays (`runCA_eq`): `mochi log` and
  -- `mochi show` on a clone no longer build a list of its objects file
  let makeA : ByteArray → ByteArray → Option Mochi.Crash.Batch × List Action × List ByteArray :=
    fun ob lb =>
    match cmd with
    | .init => (none, [say "initialised .mochi\n"], [])
    | .recover => (none, [say "recovered\n"], [])
    | cmd => Id.run do
      let acts := match Mochi.Impl.Fast.runCA cmd ck lb none [] with
        | [.needObjects] => Mochi.Impl.Fast.runCA cmd ck lb (some ob) []
        | acts => acts
      let plain := acts.filterMap fun a => match a with | .act x => some x | _ => none
      let hs := acts.filterMap fun a => match a with | .writeHead b => some b | _ => none
      let (b, msgs) := Mochi.Crash.batchOf plain
      return guardCore b msgs hs
  runStoreA makeA make

/-- Read-only status uses the workspace's OWN base. Fail closed before any
refresh writes if that classification cannot be obtained. Capture is the indexed
implementation proved equal by `RefreshModePolicy.captureFast_eq`. -/
def captureRefreshModes (args : List String) : IO (Option String) := do
  let projectArgs := if args.contains "--project-override" then #["--project-override"] else #[]
  let plain := (takeFrom (args.filter (· != "--project-override"))).2
  let (remote, rest) := Mochi.Remote.takeRemote plain
  let some (.refresh ws _) := Mochi.Impl.Agent.parseA rest | return none
  let dir := Mochi.Impl.Agent.wsDir ws
  unless ← Fs.isDir dir do return none -- retain the command's existing unknown-workspace error
  let base ← readArr (Mochi.Impl.Agent.baseFile dir)
  let old ← readModes dir
  let remoteArgs := match remote with | some u => #["--remote", u] | none => #[]
  let exe ← IO.appPath
  let status := IO.Process.output
    { cmd := exe.toString, args := #["workspace", "status", ws, "--json"] ++
        projectArgs ++ remoteArgs,
      env := #[("MOCHI_REFRESH_MODE_STATUS", some "1")] }
  let r ← status
  -- WHY EACH REFUSAL SAYS WHAT IT IS (C27-R-refresh-mode-check-diagnosis). Every one of
  -- these checks failing used to print the same line, "cannot verify workspace byte edits
  -- for mode preservation; run workspace status and retry", including the case where the
  -- status could not be obtained AT ALL -- the daemon down or restarting, which is what a
  -- redeploy looks like. That reads as a mode-preservation defect in a workspace whose
  -- edits are plain text, sends the reader to `workspace status` (which then prints the
  -- real reason, a transport error), and cost a day's misdiagnosis on this very item. The
  -- behaviour is unchanged -- refresh still refuses, before any write, whenever the
  -- classification it needs is not in hand -- but the reason is now named, and the status
  -- command's own diagnosis is passed through rather than discarded.
  let firstLine (s : String) : String :=
    let l := (s.trimAscii.toString.splitOn "\n").headD ""
    if l.length ≤ 200 then l else (l.toList.take 200).asString ++ "..."
  let fail (why : String) : Option String :=
    some s!"refusing refresh: {why}; nothing was written.\n"
  unless r.exitCode == 0 do
    -- The status command already says whether the server is down, capped or refusing.
    return fail s!"could not read this workspace's status, so its byte edits cannot be \
      classified for mode preservation. `mochi workspace status {ws}` exited \
      {r.exitCode} saying: {firstLine (if r.stderr.trimAscii.isEmpty then r.stdout else r.stderr)}"
  let some j := Mochi.Forge.Json.parse r.stdout.trimAscii.toString.toList
    | return fail s!"this workspace's status was not the JSON this check reads: \
      {firstLine r.stdout}"
  let field := Mochi.Impl.Agent.Workspaces.field j
  let some (.bool true) := field "ok"
    | return fail "this workspace's status reported an error rather than a classification"
  let some (.str name) := field "workspace"
    | return fail "this workspace's status does not name a workspace"
  unless name == Mochi.Impl.Agent.wsId ws do
    return fail s!"this workspace's status is for workspace {name}, not {Mochi.Impl.Agent.wsId ws}"
  let some (.num n) := field "base"
    | return fail "this workspace's status does not give a numbered base"
  unless Mochi.Impl.Agent.Base.parse base.toList == some (.change n) do
    return fail s!"this workspace's status is for base {n}, which is not the base marker in \
      {Mochi.Impl.Agent.baseFile dir}; run `mochi workspace status {ws}` and retry"
  for key in ["changed", "added", "removed"] do
    let some (.arr xs) := field key
      | return fail s!"this workspace's status does not list its {key} paths"
    unless xs.all (fun x => match x with | .str _ => true | _ => false) do
      return fail s!"this workspace's status lists a {key} path that is not a name"
  -- A folded checkout can appear to delete a path and add it under
  -- another spelling. This is indistinguishable from an intentional
  -- case-only rename. Warn once, even if the planner emits no writes.
  let mut aliases := #[]
  for key in Mochi.Impl.Agent.WsRemove.paths (some j) "removed" do
    let some rel := refreshStructureRel dir (dir ++ "/" ++ key) | continue
    if rel.any skipDir then continue
    if ← refreshLeafExists dir rel then aliases := aliases.push key
  unless aliases.isEmpty do
    let names := ", ".intercalate (aliases.toList.take 3)
    (← IO.getStderr).putStrLn s!"warning: {aliases.size} path(s) reported removed still name files here ({names}). Landing from this checkout can revert edits on main. Do not land until you verify these paths on a case-sensitive volume."
  -- The same workspace is observed before status and before refresh; concurrent
  -- edits to a single workspace are outside the existing shell execution model.
  unless (← readArr (Mochi.Impl.Agent.baseFile dir)) == base do
    return fail s!"this workspace's base marker changed while its status was being read; \
      run `mochi workspace status {ws}` and retry"
  let modes := Mochi.Impl.Agent.RefreshModePolicy.observed (← walkModes dir)
  let baseline := Mochi.Impl.Agent.RefreshModePolicy.decodeModes (parseModes old)
  let files := (← walkB dir []).map fun (p,b) => (Mochi.Impl.Cli.pathStr p,b)
  let kept := Mochi.Impl.Agent.RefreshModePolicy.captureFast files baseline modes
    (Mochi.Impl.Agent.RefreshModePolicy.dirtyPaths (some j))
  refreshModeContext.set (some (baseline, kept, status))
  beginRefreshStructure dir
    (if kept.isEmpty then none else some (Std.HashSet.ofList (files.map Prod.fst)))
  return none

private def cliMain (args : List String) : IO UInt32 := do
  let cwd ← IO.currentDir
  if (← Telemetry.trace.get).isSome && cwd.parent.bind (·.fileName) == some "ws" then
    if (← Fs.pathExists (cwd / mochiDir / "base")) then
      if let some ws := cwd.fileName then rememberWorkspace ws cwd
  if let "build" :: rest := args then
    return ← Telemetry.timed "build_ms" (Mochi.Shell.Build.invoke "build" rest)
  -- a local copy of the store's files (C27-T-D1); touches nothing else, takes no lock
  if let "mirror" :: rest := args then return ← Mochi.Disk.mirrorMain rest
  ReadHook.registerPid   -- Linux read-set capture: mochi's own reads are not the agent's (docs/linux.md)
  -- started inside a workspace `ws/NAME` (it has `.mochi/base`): run from the store's
  -- directory, as if started there, so `.mochi` is never the workspace's own
  if (Mochi.Impl.Agent.parseA (Mochi.Remote.takeRemote
      (takeFrom (args.filter fun a => a != "--discard-unlanded" && a != "--adopt")).2).2).isSome ||
      (Mochi.Remote.takeRemote args).2.head? == some "diff" ||
      (Mochi.Remote.takeRemote args).2.head? == some "conflict" then
    if (← Fs.pathExists (cwd / mochiDir / "base")) && cwd.parent.bind (·.fileName) == some "ws" then
      if let some root := cwd.parent.bind (·.parent) then
        startWs.set cwd.fileName
        IO.Process.setCurrentDir root
  if let some error ← captureRefreshModes args then
    let acts := Mochi.Impl.Agent.failA (args.contains "--json") error
    return codeOf acts (← performAll acts)
  -- never wait for the lock here: a command that only reads runs without it while another
  -- process (the mochid daemon) holds it; one that writes waits a little, then says why not
  -- `workspace gc`/`list` and `status` take no lock: gc runs `mochi workspace status`
  -- and `workspace rm` as their own processes, which lock as usual
  let waitArgs := (Mochi.Remote.takeRemote (args.filter (· != "--project-override"))).2
  let unlocked := match waitArgs with
    | "conflict" :: "wait" :: _ | "workspace" :: "gc" :: _ | "workspace" :: "list" :: _ | ["status"] => true
    | _ => false
  unless unlocked do
    match ← tryLockStore with
    | .ok h =>
      heldLock.set h
      if let some l := h then
        let mark ← lockMark l
        writeLockMark mark
        lockMarked.set (some mark)
    | .error () => storeBusy.set true
  mainArgs.set args
  -- A workspace alias is a refusal at the client boundary. Report it in
  -- the requested format and release the lock normally. Propagate all
  -- other I/O errors, in particular failures after effects have started.
  let code ← try run args catch e =>
    if let .userError msg := e then
      if msg.startsWith "refresh refused: " && (← refreshStructureContext.get).isSome then
        let acts := Mochi.Impl.Agent.failA (args.contains "--json") msg
        pure (codeOf acts (← performAll acts))
      else throw e
    else throw e
  -- the handle is used here, so it stays open (and locked) until now
  if let some h ← heldLock.get then unlockStore h
  -- after an automatic upgrade: the same command, by the new client, where it was started
  if let some exe ← rerun.get then
    let env := #[("MOCHI_UPGRADED", some "1")]
    let child ← IO.Process.spawn { cmd := exe.toString, args := args.toArray, cwd := some cwd, env }
    return ← child.wait
  -- No network or build work under the writer lock. Preserve the original
  -- landing verdict even if a workspace cache operation fails.
  if code == 0 || code == 3 then
    let filtered := waitArgs.filter fun a => a != "--adopt" && a != "--discard-unlanded"
    let clean := (takeReuse (takeFrom filtered).2).2
    let clean := if wantsGreen clean then withGreenBase 0 clean else clean
    match Mochi.Impl.Agent.parseA clean with
    | some (.wsNew ws ..) | some (.refresh ws ..) | some (.land ws ..) =>
      if ← Mochi.Shell.Build.enabled then
        Telemetry.timed "build_ms" (Mochi.Shell.Build.after "prefetch" (Mochi.Impl.Agent.wsDir ws))
    | some (.wsRm ws ..) =>
      if code == 0 && (← Mochi.Shell.Build.enabled) then
        Telemetry.timed "build_ms" (Mochi.Shell.Build.after "release" (Mochi.Impl.Agent.wsDir ws))
    | _ => pure ()
  return code

@[extern "mochi_cli_peak_mb"] private opaque cliPeakMB : BaseIO UInt64

private def projectEndpoint (url : String) : String :=
  let url := ((url.splitOn "?").headD "").splitOn "#" |>.headD ""
  let site := "https://mochi.kirancodes.me"
  if url == site || url == site ++ "/" then "mochi"
  else if url.startsWith (site ++ "/") then
    (Mochi.Remote.Projects.projectOfUrl url).getD ("endpoint-" ++ identity "endpoint" url)
  else
    let url := if url.endsWith "/" then (url.dropEnd 1).toString else url
    "endpoint-" ++ identity "endpoint" url

private def reportProject (url : Option String) (ws : Option String) : IO String := do
  let seen ← projectIdSeen.get
  let id ← match (url.bind fun u => (seen.lookup u).map Prod.fst) with
    | some id => pure id
    | none => match ws with
      | some name => readSmallText ((Mochi.Impl.Agent.wsDir name : System.FilePath) / mochiDir /
          Mochi.Shell.ProjectGuard.projectFile)
      | none => pure ""
  if isDigest id then return id
  let mark ← reportProjectMark.get
  if isDigest mark then return mark
  if let some u := url then return projectEndpoint u
  let project ← try
    let log ← IO.FS.Handle.mk logFile .read
    pure (Mochi.Impl.Agent.ProjectGuard.projectId (← log.read 256).toList)
  catch _ => pure none
  if let some p := project then return p
  let location ← IO.currentDir
  return "local-" ++ identity "local-project" location.toString

-- Forward the original streams unchanged. Only retain a bounded diagnostic,
-- never arbitrary stdout (which can be file contents).
private initialize failureLine : IO.Ref String ← IO.mkRef ""

private def observeCli (run : IO UInt32) : IO UInt32 := do
  let err ← IO.getStderr
  let out ← IO.getStdout
  let stderr := { err with putStr := fun s => do
    err.putStr s
    for line in (s.take 512).toString.splitOn "\n" do
      if !line.isEmpty && !line.startsWith "note:" && !line.startsWith "warning:" then
        failureLine.set line
        break }
  let stdout := { out with putStr := fun s => do
    out.putStr s
    let jsonStart := "{\"ok\":false,\"error\":\""
    if s.startsWith jsonStart then
      failureLine.set (((s.drop jsonStart.length).take 512).takeWhile (· != '"')).toString
    -- a landing's verdict ("flags: stale") is on stdout; it says why the exit is not 0
    for line in (s.take 512).toString.splitOn "\n" do
      if line.startsWith "flags: " then
        failureLine.set line
        break }
  IO.withStderr stderr (IO.withStdout stdout run)

private def errorClass (op : String) (code : UInt32) (detail : String) : String := Id.run do
  let detail := detail.toLower
  if code == 0 then return "ok"
  if detail.startsWith "flags: " then
    if detail.contains "conflict" then return "conflict"
    if detail.contains "stale" then return "stale"
  if (op == "conflicts" && code == 4) || (op == "resolve" && code == 5) then return "open-items"
  if code == 2 then return "usage"
  for (pattern, kind) in [
      ("uncaught client exception", "exception"), ("workspace already exists", "workspace-exists"), ("project mismatch", "project-mismatch"),
      ("statement check", "statement-check"),
      ("time cap", "time-limit"), ("memory cap", "memory-limit"),
      ("too many landings", "queue-full"), ("busy", "busy"),
      ("401", "unauthorized"), ("curl: (28)", "transport-timeout"),
      ("could not be reached", "transport"), ("protocol", "protocol")] do
    if detail.contains pattern then return kind
  return "exit-" ++ toString code

private def reportTiming (args : List String) (elapsed : Nat) (code : UInt32) : IO Unit := do
  let op := if (Mochi.Shell.Help.asked args).isSome then "help" else match args with
    | "--version" :: _ => "version"
    | "workspace" :: sub :: _ =>
        if ["new","rm","status","list","gc"].contains sub then "workspace-" ++ sub else "workspace"
    | "conflict" :: op :: _ => if op == "claim" || op == "release" then op else "conflicts"
    | cmd :: _ =>
        if ["init","land","refresh","resolve","conflicts","diff","log","history",
            "blame","show","search","status","mirror","build","build-cache","obligations",
            "claim","release","upgrade","clone","forge",
            "version","next","proposal"].contains cmd
        then cmd else "other"
    | [] => "other"
  let some trace ← Telemetry.trace.get | return
  let peak ← cliPeakMB
  let build := Mochi.buildChange
  let ws := (← reportWorkspace.get) <|> (← startWs.get)
  let url := (← reportRemote.get) <|> (Mochi.Remote.takeRemote args).1 <|> (← savedRemote)
  let project ← reportProject url ws
  let kernelHost ← readSmallText "/proc/sys/kernel/hostname"
  let host ← if !kernelHost.isEmpty then pure kernelHost else do
    let r ← IO.Process.output { cmd := "/bin/hostname" }
    pure r.stdout.trimAscii.toString
  let hostId := identity "host" host.toLower
  let owner ← reportOwner.get
  let actor ← reportAgent.get
  let agent ← match actor with
    | some a => pure (identity "agent" a)
    | none => if isDigest owner then pure owner else
      match ws with
      | some a => pure (identity "agent" a)
      | none => do
        if (← IO.getEnv "MOCHI_AUTOMATION") == some "1" then
          pure (identity "agent" "mochi-automation")
        else if let some session ← IO.getEnv "COVE_SESSION" then
          pure (identity "cove-session" session)
        else pure ("host-" ++ hostId)
  let facts := Lean.Json.mkObj ((← Telemetry.facts.get).map fun (k, n) => (k, Lean.toJson n))
  let error := errorClass op code (← failureLine.get)
  let body := "v2 " ++ (Lean.Json.mkObj [
    ("op", Lean.toJson op), ("ms", Lean.toJson elapsed), ("rss", Lean.toJson peak.toNat),
    ("code", Lean.toJson code.toNat), ("build", Lean.toJson build),
    ("project", Lean.toJson project), ("agent", Lean.toJson agent), ("host", Lean.toJson hostId),
    ("trace", Lean.toJson trace), ("sent", Lean.toJson (← Telemetry.sent.get)),
    ("error", Lean.toJson error), ("facts", facts)]).compress
  let curl := if ← Fs.pathExists (System.FilePath.mk "/usr/bin/curl") then
    "/usr/bin/curl" else "/run/current-system/sw/bin/curl"
  -- No shell, user curl configuration, authentication, redirects or inherited stdio.
  let _ ← IO.Process.spawn {
    cmd := curl
    args := #["-q", "-fsS", "--max-time", "4", "--data-raw", body,
              "https://mochi.kirancodes.me/telemetry/v1/cli"]
    stdin := .null, stdout := .null, stderr := .null }
  return ()

/-- The launcher waits for this worker before dispatch. No command arguments,
workspace state, caller PATH, token, or file descriptors for stdio enter it. -/
private def checkRelease : IO UInt32 := do
  if (← Mochi.Shell.Upgrade.managedClient) == 0 || (← IO.getEnv "MOCHI_RELEASE_WORKER") != some "1" then return 1
  IO.Process.setCurrentDir "/"
  match ← Mochi.Shell.Upgrade.upgrade {url := Mochi.Shell.Upgrade.defaultUrl, automatic := true} with
  | .ok _ => return 0
  | .error reason =>
    IO.eprintln s!"mochi: release check failed: {reason}"
    return 1

private def userCommand (args : List String) : IO UInt32 := do
  if let some ws := Mochi.Shell.Help.asked args then return ← Mochi.Shell.Help.answer ws
  if let "proposal" :: rest := args then
    try
      match rest with
      | ["show",id] => return ← PrivateProposal.showOne id none
      | ["file",id,path] => return ← PrivateProposal.showOne id (some path)
      | _ => IO.eprintln "usage: mochi proposal show ID | proposal file ID PATH"; return 1
    catch e => IO.eprintln e.toString; return 1
  if let "next" :: rest := args then return ← Mochi.Shell.NextAction.main rest
  cliMain args

def main (args : List String) : IO UInt32 := do
  if args == ["--check-release"] then
    try return ← checkRelease catch e => IO.eprintln e.toString; return 1
  let start ← IO.monoMsNow
  if Mochi.buildChange != 0 then
    try Telemetry.start catch _ => pure ()
  let command := observeCli (userCommand args)
  let code ← try
    if args.contains "land" || args.contains "resolve" then
      PrivateProposal.capture command
    else command
  catch e =>
    failureLine.set "uncaught client exception"
    try reportTiming args ((← IO.monoMsNow) - start) 1 catch _ => pure ()
    throw e
  if code != 0 && (← rerun.get).isNone then
    if let some req ← PrivateProposal.pending.get then
      let detail ← PrivateProposal.evidence.get
      let message ← if detail.isEmpty then failureLine.get else pure detail
      let reason := if message.isEmpty then s!"command exited {code}, no acknowledgement"
        else if code == 5 then s!"outcome unknown, check main before retrying. {message}"
        else message
      try
        let id ← PrivateProposal.save req.get reason
        IO.eprintln s!"private proposal {id}  (mochi proposal show {id})"
      catch e =>
        IO.eprintln s!"private proposal NOT saved, keep this workspace: {e}"
  try
    if (← rerun.get).isNone then
      if code == 0 && (← Telemetry.trace.get).isSome then
        if let (some ws, some agent) := ((← reportWorkspace.get), (← reportAgent.get)) then
          let metadata := (Mochi.Impl.Agent.wsDir ws : System.FilePath) / mochiDir
          if ← Fs.isDir metadata then
            try Mochi.Shell.BuildCache.writeAtomic (metadata / "agent") (identity "agent" agent ++ "\n").toUTF8
            catch _ => pure ()
      reportTiming args ((← IO.monoMsNow) - start) code
  catch _ => pure ()
  return code
