import Mochi.Facts.FromEnv
import Mochi.Facts.Incr
import Mochi.Facts.Modules
import Lean

/-!
# The in-process elaborator (trusted)

Mochi is written in Lean, so it imports Lean as a library and runs the
elaborator on a repository's Lean files inside its own process. This file is
the only part that does, and it is the only unverified part of C17
(`docs/TCB.md`). It makes no decisions about the facts: it elaborates, and
for every constant in the resulting environment it calls the proved
`Facts.ofConst`.

* `elabMod` elaborates one module's *text* (not a file on disk) with
  `Lean.Elab.runFrontend`, with its imports resolved from the olean cache
  that earlier modules wrote. The order comes from the core
  (`Facts.order`, checked by `Facts.ordered`).
* `project` reads the constants off an environment: the name, kind, type and
  value go to `Facts.ofConst`, the source range to the file and line it
  reports, and the module a constant came from decides whether it is a
  repository declaration (a file) or an import (none).
* `rawOfFiles` is the oracle the core is parameterised over
  (`Facts.Oracle`): repository files in, `Facts.Raw` out.
* `rawIncr` is the incremental one: it re-elaborates only the modules the
  core's `Facts.stale` asks for and reuses the oleans of the rest.

Trusted about Lean: that `runFrontend` elaborates a module as `lean` would,
that `Environment.constants` holds exactly the constants it elaborated, and
that `declRangeExt` reports where each was written.
-/

namespace Mochi.Shell.LeanFacts

open Lean Mochi.Facts

/-- A `Name` from its components. -/
def nameOfComps (cs : List String) : Name := cs.foldl (fun n s => Name.str n s) Name.anonymous

/-- A module name from a path's components. -/
def modNameOf (p : List String) : Name := nameOfComps (Facts.modName p)

/-- Where this module's olean goes under the cache directory. -/
def oleanPath (dir : System.FilePath) (p : List String) : System.FilePath :=
  let cs := Facts.modName p
  (cs.dropLast.foldl (fun (d : System.FilePath) (s : String) => d / (s : System.FilePath)) dir) /
    (((cs.getLast?.getD "Main") ++ ".olean") : System.FilePath)

/-- Elaborate one module's text. The olean is written so later modules can
import it. Returns `none` if elaboration reported an error that stopped it. -/
unsafe def elabMod (dir : System.FilePath) (f : Facts.SrcFile) : IO (Option Environment) := do
  -- `withImporting` clears the flag when it returns, so set it before every module.
  enableInitializersExecution
  let olean := oleanPath dir f.1
  if let some parent := olean.parent then IO.FS.createDirAll parent
  let src := String.fromUTF8! f.2.toByteArray
  let name := "/".intercalate f.1
  Lean.Elab.runFrontend src {} name (modNameOf f.1) (oleanFileName? := some olean)

/-- The names a constant refers to, without duplicates. Trusted as a
performance measure only: the fact graph reads references by membership
(`Facts.uses_congr_refs`), so no answer depends on it. -/
def refNames (ci : ConstantInfo) : List Name :=
  ((Facts.refsOf ci).foldl (fun s n => s.insert n) ({} : NameSet)).toList

/-- The path a constant was written at, if it is one of the repository's. -/
def declPath (env : Environment) (paths : Std.HashMap Name (List String)) (n : Name) :
    Option (List String) := do
  let idx ← env.getModuleIdxFor? n
  let m ← env.header.moduleNames[idx.toNat]?
  paths[m]?

/-- The module a constant came from, if the environment knows. -/
def declMod (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- Every constant of an environment as a `RawDecl`, keeping only those whose
module `keep` accepts. Repository constants carry their file and source
range; imported ones carry neither, so they are in the graph but not in the
facts. -/
def projectWhere (env : Environment) (paths : Std.HashMap Name (List String))
    (keep : Option Name → Bool) : Array RawDecl :=
  let step (acc : Array RawDecl) (n : Name) (ci : ConstantInfo) : Array RawDecl :=
    let m := declMod env n
    if !keep m then acc else
    match m.bind (paths[·]?) with
    | some p =>
      match declRangeExt.find? (level := .private) env n with
      | some r =>
        acc.push (Facts.ofConstWith p r.range.pos.line r.range.endPos.line (refNames ci) n ci)
      | none => acc.push (Facts.ofGeneratedWith p (refNames ci) n ci)
    | none => acc.push (Facts.ofImportedWith (refNames ci) n ci)
  let acc := env.constants.map₁.toList.foldl (fun acc (n, ci) => step acc n ci) #[]
  env.constants.map₂.toList.foldl (fun acc (n, ci) => step acc n ci) acc

def project (env : Environment) (paths : Std.HashMap Name (List String)) : Array RawDecl :=
  projectWhere env paths (fun _ => true)

/-- Put the olean cache on the search path, and check the elaboration order. -/
def prepare (dir : System.FilePath) (fs : List Facts.SrcFile) : IO (List Facts.SrcFile) := do
  let os := Facts.order fs
  unless Facts.ordered fs os do
    throw (IO.userError "import order check failed (a cycle, or a missing file)")
  IO.FS.createDirAll dir
  let sp ← Lean.searchPathRef.get
  unless sp.contains dir do Lean.searchPathRef.set (dir :: sp)
  return os

/-- Elaborate the modules `from…from+count` of the repository's order, writing
their oleans. One slice per process keeps the global state a repeated import
leaves behind bounded; the modules before the slice must already have their
oleans in `dir`. -/
unsafe def elabSlice (dir : System.FilePath) (fs : List Facts.SrcFile) (from_ count : Nat)
    (log : String → IO Unit := fun _ => pure ()) : IO Nat := do
  let os ← prepare dir fs
  let slice := (os.drop from_).take count
  for f in slice do
    log s!"elaborating {"/".intercalate f.1}"
    if (← elabMod dir f).isNone then
      throw (IO.userError s!"elaboration failed: {"/".intercalate f.1}")
  return slice.length

/-- Import a group of modules and project the constants of the modules
`keep` accepts.

Each `importModules` maps its modules' regions afresh and never frees them
when the environment is dropped: about 570 MB per import of
`Mochi.Impl.Fast.Store`'s closure, the same with `loadExts := false`, so
reading the 14 programs of `spec/` costs about 8 GB.
`Environment.freeRegions` reclaims it in isolation but is **not** safe here,
however carefully the projection is forced first: freeing and then importing
or elaborating again segfaults, because a module's initializers leave global
state holding region objects. Measured both ways; see
`docs/proof-plan-c17.md`. So nothing is freed, and a repository large enough
to matter is read one program at a time, in its own process. -/
unsafe def readGroup (mods : List Facts.SrcFile) (paths : Std.HashMap Name (List String))
    (keep : Option Name → Bool) : IO (Array RawDecl) := do
  let imports := mods.toArray.map fun f => ({ module := modNameOf f.1 } : Import)
  enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  return projectWhere env paths keep

/-- The repository's **programs**, each as its own report.

A repository with several `lean_exe` roots is not one Lean program:
`Main.lean` and `Mogi.lean` both declare `main`, and neither imports the
other, so Lean never has both in one environment and the two constants are
different things with the same name. A single merged report would not be
`Facts.Keyed`, and every membership law of `Facts/Proof/Graph.lean` needs
that. So the report is per program: first the library (every module some
other module imports, with the toolchain), then each root module's own
closure. The first component names the program: `[]` for the library, the
root's path otherwise. Every report is one environment Lean really builds, so
every one is `Facts.Keyed`: two modules that neither imports can declare the
same name (`Mogi.lean` and `Mochi.Shell.Store` both declare `lockStore`,
`perform` and `walk`), and a report mixing them would be no environment at
all. -/
unsafe def readRaws (dir : System.FilePath) (fs : List Facts.SrcFile) :
    IO (List (List String × Facts.Raw)) := do
  let os ← prepare dir fs
  let paths : Std.HashMap Name (List String) :=
    os.foldl (fun m f => m.insert (modNameOf f.1) f.1) {}
  let inner := Facts.innerModules os
  let roots := Facts.rootModules os
  let innerNames : Std.HashSet Name := inner.foldl (fun s f => s.insert (modNameOf f.1)) {}
  let lib ← readGroup inner paths fun m =>
    match m with
    | none => true
    | some m => !(paths.contains m) || innerNames.contains m
  let mut out : List (List String × Facts.Raw) := [([], lib.toList)]
  for r in roots do
    -- the root's own closure, whole: the program Lean elaborates. Not the
    -- library plus the root's own constants, which is no environment at all
    -- — `Mogi.lean` declares `lockStore`, `perform` and `walk`, and so does
    -- `Mochi.Shell.Store`, which the library contains and `Mogi` does not
    -- import, so merging the two is not `Keyed`.
    out := out ++ [(r.1, (← readGroup [r] paths fun _ => true).toList)]
  return out

/-- The library's report alone: the program every other one extends, and the
one the proofs live in. -/
unsafe def readRaw (dir : System.FilePath) (fs : List Facts.SrcFile) : IO Facts.Raw := do
  let os ← prepare dir fs
  let paths : Std.HashMap Name (List String) :=
    os.foldl (fun m f => m.insert (modNameOf f.1) f.1) {}
  let inner := Facts.innerModules os
  let innerNames : Std.HashSet Name := inner.foldl (fun s f => s.insert (modNameOf f.1)) {}
  let lib ← readGroup inner paths fun m =>
    match m with
    | none => true
    | some m => !(paths.contains m) || innerNames.contains m
  return lib.toList

/-- Elaborate every Lean file of a repository, in the core's checked order,
and read the whole environment off the oleans. For a repository of more than
a few dozen modules, drive `elabSlice` from separate processes instead. -/
unsafe def rawOfFiles (dir : System.FilePath) (fs : List Facts.SrcFile)
    (log : String → IO Unit := fun _ => pure ()) : IO Facts.Raw := do
  let _ ← elabSlice dir fs 0 fs.length log
  readRaw dir fs

/-- The declarations the module just elaborated added: the environment's own
constants, not its imports. -/
def ownDecls (env : Environment) (path : List String) : List RawDecl :=
  (env.constants.map₂.toList.foldl (init := #[]) fun acc (n, ci) =>
    match declRangeExt.find? (level := .private) env n with
    | some r =>
      acc.push (Facts.ofConstWith path r.range.pos.line r.range.endPos.line (refNames ci) n ci)
    | none => acc.push (Facts.ofGeneratedWith path (refNames ci) n ci)).toList

/-- Elaborate one module and read its own declarations off the result: the
shell's half of the core's `Facts.ModOracle`.

Each call imports the module's dependencies afresh and runs their
initializers, which leaves global state behind that cannot be freed, so one
process can elaborate tens of modules and not hundreds. That is what
`elabSlice` is for: a full extraction of a large repository elaborates it in
slices, and `readRaw` then reads the whole report off the oleans in a single
import. The incremental path needs only the handful of modules an edit
touches, so it stays in one process. -/
unsafe def elabOwn (dir : System.FilePath) (f : Facts.SrcFile) : IO (List RawDecl) := do
  match ← elabMod dir f with
  | none => throw (IO.userError s!"elaboration failed: {"/".intercalate f.1}")
  | some env => return ownDecls env f.1

/-- One incremental pass, following `Facts.incrStep` exactly: a module whose
cache entry is `Facts.ModCache.fresh` is not elaborated at all, and every
other module is. Returns the report, the new cache, and how many modules were
elaborated. -/
unsafe def rawIncr (dir : System.FilePath) (base : Facts.Raw) (cache : Facts.Cache)
    (fs : List Facts.SrcFile) (log : String → IO Unit := fun _ => pure ()) :
    IO (Facts.Raw × Facts.Cache × Nat) := do
  let os := Facts.order fs
  unless Facts.ordered fs os do
    throw (IO.userError "import order check failed (a cycle, or a missing file)")
  IO.FS.createDirAll dir
  let sp ← Lean.searchPathRef.get
  unless sp.contains dir do Lean.searchPathRef.set (dir :: sp)
  let mut G := base
  let mut ix := Facts.ifaceIx base
  let mut out : Facts.Cache := []
  let mut n := 0
  for f in os do
    -- `freshIx` and `depsOfDeclsIx` are the index forms of the core's rule,
    -- proved equal to it (`ModCache.freshIx_eq`, `depsOfDeclsIx_eq`).
    let reuse := match cache.find? (fun c => c.path == f.1) with
      | some c => if c.freshIx f ix then some c else none
      | none => none
    match reuse with
    | some c =>
      G := G ++ c.decls
      out := out ++ [c]
    | none =>
      log s!"elaborating {"/".intercalate f.1}"
      let ds ← elabOwn dir f
      n := n + 1
      out := out ++ [⟨f.1, f.2, ds, Facts.depsOfDeclsIx ix ds⟩]
      G := G ++ ds
    ix := Facts.ifaceIx G
  return (G, out, n)

/-- The constants the repository imports from the toolchain. Projected once:
no edit of the repository changes them, and they are what the axiom closure
needs in order to see `sorryAx`, `propext` and the rest. -/
unsafe def importedBase (fs : List Facts.SrcFile) : IO Facts.Raw := do
  let imports := (Facts.externalImports fs).toArray.map fun m =>
    ({ module := nameOfComps m } : Import)
  enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  return (project env {}).toList

end Mochi.Shell.LeanFacts
