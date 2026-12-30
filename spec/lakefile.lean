import Lake
open Lake DSL

package mochi

/-- Check the mmap machine proofs and covered bytes in the built Linux daemon. -/
script «kraken-check» (args) do
  if args.length > 1 then
    (← IO.getStderr).putStrLn "usage: lake script run kraken-check [LINKED_ELF]"
    return 2
  let pkg ← getRootPackage
  let elf := args.head?.getD (pkg.buildDir / "bin" / "mochid").toString
  let child ← IO.Process.spawn {
    cmd := "bash"
    args := #[(pkg.dir / ".." / "machine" / "kraken" / "check.sh").toString, elf]
  }
  child.wait


@[default_target]
lean_lib Mochi

/-- C17's Lean facts (`docs/proof-plan-c17.md`). Its own library, because it
imports Lean as a library and `mochi` should not link Lean's elaborator to
run `mochi log`. `leanfacts` is the command that does. -/
@[default_target]
lean_lib MochiFacts where
  roots := #[`Mochi.Facts.Main]

/-- The C shim for `fsync` (`F_FULLFSYNC` on macOS), `truncate`, the store lock and
store writes (each retried on `EINTR`), which Lean's runtime does not expose or not safely. Trusted; listed in `docs/TCB.md`. -/
target mochiFs pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochi_fs.c"
  let obj ← buildO (pkg.buildDir / "c" / "mochi_fs.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mochifs") #[obj]

/-- C27 S1: read-only file mappings for the on-disk index (`c/mochi_mmap.c`,
`Mochi/Disk/Mmap.lean`). Trusted; its contract is in `docs/TCB.md`. -/
target mochiMmap pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochi_mmap.c"
  let obj ← buildO (pkg.buildDir / "c" / "mochi_mmap.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mochimmap") #[obj]

/-- C27-D-overcap: a plan computed in a forked child under its own memory and time
caps (`c/mochid_fork.c`, `Mochi/Remote/PlanChild.lean`). Trusted; in `docs/TCB.md`. -/
target mochidFork pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochid_fork.c"
  let obj ← buildO (pkg.buildDir / "c" / "mochid_fork.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mochidfork") #[obj]

/-- C27-T-M2: `mochi log|history|blame|show --remote URL` answered by `mread` from a
current local mirror, chosen before the Lean runtime starts (`c/mochi_dispatch.c`, a
constructor; linked as an object so it is kept). Trusted; in `docs/TCB.md`. -/
target mochiDispatch pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochi_dispatch.c"
  buildO (pkg.buildDir / "c" / "mochi_dispatch.o") src
    (traceArgs := #["-O2", "-fPIC", "-Wall"])

/-- The mmap-backed index (C27 S1). Its own library: a module with `@[extern]`
accessors needs `mochiMmap` linked, so `Mochi` (imported by every executable)
does not import it until the daemon does. -/
@[default_target]
lean_lib MochiDisk where
  roots := #[`Mochi.Disk.Mmap, `Mochi.Disk.IxFmt, `Mochi.Disk.ObjB, `Mochi.Disk.IxSearch, `Mochi.Disk.DepsTab, `Mochi.Disk.KeyTab, `Mochi.Disk.TabCrash, `Mochi.Disk.IxWrite, `Mochi.Disk.KeyLsm, `Mochi.Disk.KeyWrite, `Mochi.Disk.Mirror, `Mochi.Disk.HeadAt, `Mochi.Forge.DiffDiskM, `Mochi.Disk.MirrorH, `Mochi.Disk.MirrorCli, `Mochi.Disk.Guard, `Mochi.Disk.RTab, `Mochi.Disk.RTabBuild, `Mochi.Disk.CellsA, `Mochi.Disk.RTab2, `Mochi.Disk.RTab2Run, `Mochi.Disk.RdDisk, `Mochi.Disk.StoreRd]

/-- The mmap shim's differential test (test driver, not shipped). -/
lean_lib MmapCheckLib where
  roots := #[`MmapCheck]

lean_exe mmapcheck where
  root := `MmapCheckMain
  moreLinkObjs := #[mochiMmap, mochiFs]

target mochiUpload pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochi_upload.c"
  buildO (pkg.buildDir / "c" / "mochi_upload.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])

/-- Lean's Darwin sysroot omits zlib. Ask the active SDK for just its
link stub, leaving the remaining Lean library search order unchanged. -/
target macZlib _pkg : System.FilePath := do
  let r ← IO.Process.output {cmd := "xcrun", args := #["--sdk", "macosx", "--show-sdk-path"]}
  unless r.exitCode == 0 do error s!"cannot locate macOS SDK: {r.stderr}"
  inputTextFile (System.FilePath.mk r.stdout.trimAscii.toString / "usr/lib/libz.tbd")

def uploadObjects : TargetArray System.FilePath :=
  if System.Platform.isOSX then #[mochiUpload, macZlib] else #[mochiUpload]

lean_exe mochi where
  root := `Main
  moreLinkObjs := (#[mochiFs, mochiMmap, mochiDispatch] : TargetArray System.FilePath) ++ uploadObjects
  moreLinkArgs := if System.Platform.isOSX then #[] else #["-lz"]

target mochidSocket pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochid_socket.c"
  buildO (pkg.buildDir / "c" / "mochid_socket.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])

/-- The long-lived HTTP server behind Caddy. -/
lean_exe mochid where
  root := `Mochid
  moreLinkObjs := (#[mochiFs, mochiMmap, mochidFork, mochidSocket] : TargetArray System.FilePath) ++ uploadObjects
  moreLinkArgs := if System.Platform.isOSX then #[] else #["-lz"]

lean_exe readcheck where
  root := `ReadCheck

lean_exe impl_check where
  root := `ImplCheck

lean_exe mogi where
  root := `Mogi
  moreLinkObjs := #[mochiFs]

lean_exe gittest where
  root := `GitTest

lean_exe prof where
  root := `Prof

/-- Development profiler for the history import; not shipped (TCB.md, test drivers). -/
lean_exe mogiprof where
  root := `MogiProf

/-- Development profiler for `mogi export`; not shipped (TCB.md, test drivers). -/
lean_exe exportprof where
  root := `ExportProf

/-- Development driver for C17's Lean facts; not shipped (TCB.md, test drivers). -/
lean_exe factscheck where
  root := `FactsCheck
  supportInterpreter := true

/-- C28: a store's history regrouped for the compression benchmark (`HistDump.lean`,
docs/history-compression.md). Reads only. -/
lean_exe histdump where
  root := `HistDump

/-- `leanfacts`: the elaborated facts of a Mochi store (C17). Linked against
Lean's own libraries, which is why it is its own executable and not a
subcommand of `mochi`. -/
lean_exe leanfacts where
  root := `LeanFacts
  supportInterpreter := true

/-- Wasm spike glue (`docs/wasm-spike.md`): memory probes and the JS entry points. -/
target mochiWasmC pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochi_wasm.c"
  let obj ← buildO (pkg.buildDir / "c" / "mochi_wasm.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mochiwasmc") #[obj]

/-- Wasm spike: the read side's benchmark driver, built natively for comparison. -/
lean_exe mochiwasm where
  root := `MochiWasm
  moreLinkObjs := #[mochiWasmC]

/-- Development profiler for `mochi land`; not shipped (TCB.md, test drivers). -/
lean_exe landprof where
  root := `LandProf
  moreLinkObjs := #[mochiFs]

/-- Retain the old compiled declaration reader for the profiler's comparison. -/
lean_lib LandCostBaseline where
  roots := #[`C27LandReadsBaseline]

lean_exe landcost where
  root := `LandCost
  moreLinkObjs := #[mochiFs]

/-- C27-R-clone-ckpt: the checkpoint a clone receives, sized and timed on a store
(`CkptProf.lean`). Reads only; not shipped (TCB.md, test drivers). -/
lean_exe ckptprof where
  root := `CkptProf

/-- The Cove link's model, statements and proofs (`docs/link-protocol.md`).
Not imported by `Mochi`: the link is its own program. `lake build MochiLinkSpec`. -/
lean_lib MochiLinkSpec where
  roots := #[`Mochi.Link.Spec, `Mochi.Link.Adapter, `Mochi.Link.Wire, `Mochi.Link.WireBytes, `Mochi.Link.Impl, `Mochi.Link.Ring, `Mochi.Link.Reasm]

/-- The Cove link's C shim (D6; `docs/TCB.md`, "cove-link"): pty creation, raw
termios, Unix sockets. -/
target coveLinkC pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "cove_link.c"
  let obj ← buildO (pkg.buildDir / "c" / "cove_link.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "covelink") #[obj]

/-- `cove-link`'s modules outside the proofs (the Codex app-server client, UDP, the shim's Lean side). -/
lean_lib CoveLinkIO where
  roots := #[`CoveLink.Rpc, `CoveLink.Udp, `CoveLink.Sys, `CoveLink.Predict, `CoveLink.Hold, `CoveLink.TestRelay, `CoveLink.Link, `CoveLink.Xfer]

/-- Tests of every function in the C shim (`docs/TCB.md`, "cove-link"). -/
lean_exe linkshim_test where
  root := `LinkShimTest
  moreLinkObjs := #[coveLinkC]

/-- The Cove link's program (`docs/link-protocol.md` §7): L2, the agent layer. -/
lean_exe «cove-link» where
  root := `CoveLink
  moreLinkObjs := #[mochiFs, coveLinkC]

/-- Development profiler for `mochi conflicts`; not shipped (TCB.md, test drivers). -/
lean_exe confprof where
  root := `ConfProf

/-- C27-S4-P1's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p1 where
  root := `Mochi.Foot.Check.P1
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P2's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p2 where
  root := `Mochi.Foot.Check.P2
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P3's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p3 where
  root := `Mochi.Foot.Check.P3
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P4's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p4 where
  root := `Mochi.Foot.Check.P4
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P5's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p5 where
  root := `Mochi.Foot.Check.P5
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P6's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p6 where
  root := `Mochi.Foot.Check.P6
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P7's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p7 where
  root := `Mochi.Foot.Check.P7
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- C27-S4-P8's check on a Cove copy (test driver, not shipped). -/
lean_exe footcheck_p8 where
  root := `Mochi.Foot.Check.P8
  moreLinkObjs := #[mochiFs, mochiMmap]

/-- Resolve cost and array planner differential driver, not shipped. -/
lean_exe resolvecostcheck where
  root := `ResolveCostCheck

lean_exe footcheck_p7b where
  root := `Mochi.Foot.Check.P7b

/-- Path-cache native differential driver, not shipped. -/
lean_exe pathcachecheck where
  root := `PathCacheCheck

/-- Fixed production-copy requests and response verification, not shipped. -/
lean_exe pathcacherequests where
  root := `PathCacheRequests

/-- C27-R-itemscost: the terms of `itemsC` timed on a loaded state (test driver, not shipped). -/
lean_exe itemsprof where
  root := `ItemsProf
  moreLinkObjs := #[mochiFs, mochiMmap]

lean_exe replancheck where
  root := `ReplanCheck

/-- Loaded everyday-read phase profiler; forces complete outputs. Not shipped. -/
lean_exe loadedreadcost where
  root := `LoadedReadCost

lean_exe clonecost where
  root := `CloneCost

/-- Forced private-copy resolve phase profiler, not shipped. -/
lean_exe resolveprofile where
  root := `ResolveProfile

/-- Forced private-copy small-land phase profiler, not shipped. -/
lean_exe smalllandprofile where
  root := `SmallLandProfile

/-- Private compact historical-root differential, not shipped. -/
lean_exe localrr_readercheck where
  root := `Mochi.Foot.Check.LocalRR
  moreLinkObjs := #[mochiFs, mochiMmap]
