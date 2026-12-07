import Lake
open Lake DSL

package mochi

@[default_target]
lean_lib Mochi

/-- The C shim for `fsync` (`F_FULLFSYNC` on macOS) and `truncate`, which Lean's
runtime does not expose. Trusted; listed in `docs/TCB.md`. -/
target mochiFs pkg : System.FilePath := do
  let src ← inputTextFile <| pkg.dir / "c" / "mochi_fs.c"
  let obj ← buildO (pkg.buildDir / "c" / "mochi_fs.o") src
    (weakArgs := #["-I", (← getLeanIncludeDir).toString])
    (traceArgs := #["-O2", "-fPIC", "-Wall"])
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "mochifs") #[obj]

lean_exe mochi where
  root := `Main
  moreLinkObjs := #[mochiFs]

/-- The server (C18): one HTTP request per process, behind Caddy. -/
lean_exe mochid where
  root := `Mochid
  moreLinkObjs := #[mochiFs]

lean_exe readcheck where
  root := `ReadCheck

lean_exe impl_check where
  root := `ImplCheck

lean_exe mogi where
  root := `Mogi

lean_exe gittest where
  root := `GitTest

lean_exe prof where
  root := `Prof

/-- Development profiler for the history import; not shipped (TCB.md, test drivers). -/
lean_exe mogiprof where
  root := `MogiProf

/-- Development profiler for `mochi land`; not shipped (TCB.md, test drivers). -/
lean_exe landprof where
  root := `LandProf
  moreLinkObjs := #[mochiFs]
