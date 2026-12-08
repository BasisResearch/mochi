/-
Minimal reproduction of the memory behaviour C17 is bounded by
(`docs/proof-plan-c17.md`). Run from `spec/`:

  lake env lean --run ../tools/lean/import_leak.lean 6 keep
  lake env lean --run ../tools/lean/import_leak.lean 6 free

`keep`: each `importModules` of one module's closure adds about 570 MB of
*anonymous* resident memory, which is not returned when the `Environment` is
dropped. Six imports reach about 3.4 GB and it grows without bound.

`free`: `Environment.freeRegions` after each import reclaims all of it and
the process stays flat at about 560 MB.

The figure is the same with `loadExts := false`, so it is neither the
environment extensions nor the module initializers: it is the compacted
region read.

Why this still bounds Mochi's fact extractor: `freeRegions` is unusable once
anything has elaborated in the process. After `Lean.Elab.runFrontend` it
reclaims nothing and the next module segfaults, with or without
`Elab.async := false`. Sharing one environment across modules instead (so
that there is only one import) costs 3.5 MB per module, but Lean panics in
`AsyncConsts.add` with "duplicate normalized declaration name" once two
modules' generated declarations coexist: it assumes one module per
environment.
-/
import Lean
open Lean

def anonMB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  match (s.splitOn "\n").find? (·.startsWith "RssAnon:") with
  | some l => return (((l.splitOn " ").filter (!·.isEmpty))[1]?.bind (·.toNat?)).getD 0 / 1024
  | none => return 0

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let n := (args[0]?.bind (·.toNat?)).getD 6
  let free := (args[1]?).getD "keep" == "free"
  let m := (args[2]?).getD "Mochi.Impl.Fast.Store"
  let mod := (m.splitOn ".").foldl (fun a s => Name.str a s) Name.anonymous
  IO.println s!"module={m} imports={n} freeRegions={free} start anon={← anonMB} MB"
  for i in [0:n] do
    enableInitializersExecution
    let env ← importModules #[{module := mod}] {} (loadExts := true)
    let k := env.constants.map₁.toList.length
    if free then env.freeRegions
    IO.println s!"  after {i + 1}: anon={← anonMB} MB (constants {k})"
