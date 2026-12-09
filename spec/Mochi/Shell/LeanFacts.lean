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

/-- Anonymous resident memory, in MB. What an `importModules` leaks: the
compacted regions it reads are never returned when the environment is
dropped, and `Environment.freeRegions` cannot be used once anything has
elaborated in the process (`docs/proof-plan-c17.md` has the measurements). -/
def rssAnonMB : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  match (s.splitOn "\n").find? (·.startsWith "RssAnon:") with
  | some l => return (((l.splitOn " ").filter (!·.isEmpty))[1]?.bind (·.toNat?)).getD 0 / 1024
  | none => return 0

/-- Elaborate modules from `from_` on, stopping once anonymous memory passes
`budgetMB`, and writing each one's olean. Returns how many it elaborated, so
the caller resumes at `from_ + n`.

This is the bound on a full extraction. One import costs about 570 MB of
anonymous memory that Lean does not return, so a single process can only
elaborate so many modules; the budget makes that limit explicit and
configured instead of a guessed module count, and a driver that loops until
`from_` reaches the end always makes progress. A module is never half
elaborated: the check happens between modules. -/
unsafe def elabUntil (dir : System.FilePath) (fs : List Facts.SrcFile) (from_ budgetMB : Nat)
    (log : String → IO Unit := fun _ => pure ()) : IO Nat := do
  let os ← prepare dir fs
  let mut n := 0
  for f in (os.drop from_) do
    let used ← rssAnonMB
    if used > budgetMB && n > 0 then
      log s!"stopping at {from_ + n} of {os.length}: {used} MB of {budgetMB} MB used"
      return n
    log s!"elaborating {"/".intercalate f.1}"
    if (← elabMod dir f).isNone then
      throw (IO.userError s!"elaboration failed: {"/".intercalate f.1}")
    n := n + 1
  return n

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

/-! ## One process, one import

`elabMod` imports each module's dependencies afresh, and an import costs
about 570 MB of *anonymous* memory that is never returned when the
environment is dropped (measured: `docs/proof-plan-c17.md`). That is
per-module, whatever the module contains, so a repository of a few hundred
modules cannot be elaborated in one process that way.

`rawShared` does it in one: the toolchain is imported **once**, and each
module's commands run on top of the accumulating environment, its own header
skipped (`Parser.parseHeader` consumes the `import` lines, and
`Elab.IO.processCommands` continues from there). The cost per module becomes
the module's own elaboration — about 3.5 MB here instead of 570 MB.

The trade: a module sees every constant elaborated before it, not only the
ones it imports. Two things make that detectable rather than assumed. A
module that redeclares a name an earlier one defined fails loudly with a
duplicate declaration (`rawShared` counts and reports modules whose
elaboration produced errors), and `factscheck shared` diffs the facts against
`elabSlice`'s faithful per-module imports. A repository that is more than one
program (`Facts.rootModules`) must be elaborated one program at a time, since
`Main.lean` and `Mogi.lean` both declare `main`. -/

/-- Elaborate one module's commands on top of `st`, with its header skipped.
Returns the new state and whether elaboration reported errors. -/
unsafe def elabOn (st : Elab.Command.State) (f : Facts.SrcFile) :
    IO (Elab.Command.State × Bool) := do
  let src := String.fromUTF8! f.2.toByteArray
  let inputCtx := Parser.mkInputContext src ("/".intercalate f.1)
  let (_, parserState, msgs) ← Parser.parseHeader inputCtx
  let st := { st with env := st.env.setMainModule (modNameOf f.1), messages := msgs }
  let s' ← Elab.IO.processCommands inputCtx parserState st
  let st := s'.commandState
  return ({ st with messages := {} }, st.messages.hasErrors)

/-- The constants of `env` that `seen` does not have yet: the ones the module
just elaborated added. -/
def freshDecls (env : Environment) (path : List String) (seen : Std.HashSet Name) :
    List RawDecl × Std.HashSet Name :=
  env.constants.map₂.toList.foldl
    (fun (acc, seen) (n, ci) =>
      if seen.contains n then (acc, seen) else
      let d := match declRangeExt.find? (level := .private) env n with
        | some r => Facts.ofConstWith path r.range.pos.line r.range.endPos.line (refNames ci) n ci
        | none => Facts.ofGeneratedWith path (refNames ci) n ci
      (d :: acc, seen.insert n))
    ([], seen)

/-- Elaborate a whole repository in one process, with one import: the report,
the number of modules elaborated, and the modules whose elaboration reported
errors. -/
unsafe def rawShared (fs : List Facts.SrcFile) (log : String → IO Unit := fun _ => pure ()) :
    IO (Facts.Raw × Nat × List (List String)) := do
  let os := Facts.order fs
  unless Facts.ordered fs os do
    throw (IO.userError "import order check failed (a cycle, or a missing file)")
  let opts := Options.empty.setBool `Elab.async false
  enableInitializersExecution
  let imports := (Facts.externalImports fs).toArray.map fun m =>
    ({ module := nameOfComps m } : Import)
  let baseEnv ← importModules imports opts (loadExts := true)
  let base := (project baseEnv {}).toList
  let mut st := Elab.Command.mkState baseEnv {} opts
  let mut seen : Std.HashSet Name := {}
  let mut acc : Facts.Raw := base
  let mut bad : List (List String) := []
  let mut n := 0
  for f in os do
    log s!"elaborating {"/".intercalate f.1}"
    let (st', err) ← elabOn st f
    st := st'
    if err then bad := bad ++ [f.1]
    let (ds, seen') := freshDecls st.env f.1 seen
    seen := seen'
    acc := acc ++ ds
    n := n + 1
  return (acc, n, bad)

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

/-- One incremental pass, following `Facts.incrStep` exactly: the first cache
entry that is `Facts.ModCache.fresh` for a module is reused and the module is
not elaborated at all; a module with no fresh entry is elaborated. The cache
may hold several versions of a file (main's and a workspace's), so a landing
elaborates a changed module once, not once per side. Returns the report, the
entries this pass used or made (one per module, in order), and how many
modules were elaborated.

The index `ix` answers as `Facts.ifaceIx` of the report so far does: it starts
as `ifaceIx base` (or `baseIx`, the same index built once by the caller) and
grows by `Facts.ixAppend` (`ixAppend_get`), so `freshIx` and `depsOfDeclsIx`
on it are the core's `fresh` and `depsOfDecls` (`ModCache.freshIx_of`,
`depsOfDeclsIx_of`). The report is `base` followed by each module's
declarations in order, as `incrFrom` folds it, built once at the end rather
than by appending to a list of half a million constants per module.

`save` and `over` bound a cold pass on a large repository (one import of a
Mathlib-sized closure leaks gigabytes, see `elabSlice`): after each module it
elaborates, the pass hands `save` the entries so far, every one a real
elaboration or an old entry, and stops with an error once `over` says the
memory budget is spent. A rerun reuses what was saved, so a driver that
reruns until success always makes progress (one module per run at least). The
defaults keep the pass whole. -/
unsafe def rawIncr (dir : System.FilePath) (base : Facts.Raw) (cache : Facts.Cache)
    (fs : List Facts.SrcFile) (log : String → IO Unit := fun _ => pure ())
    (save : Facts.Cache → IO Unit := fun _ => pure ()) (over : IO Bool := pure false)
    (baseIx : Option (Std.HashMap String (String × Option String)) := none) :
    IO (Facts.Raw × Facts.Cache × Nat) := do
  let os := Facts.order fs
  unless Facts.ordered fs os do
    throw (IO.userError "import order check failed (a cycle, or a missing file)")
  IO.FS.createDirAll dir
  let sp ← Lean.searchPathRef.get
  unless sp.contains dir do Lean.searchPathRef.set (dir :: sp)
  let timing := (← IO.getEnv "LEANFACTS_TIME").isSome
  let mut ix := baseIx.getD (Facts.ifaceIx base)
  let mut parts : Array (List RawDecl) := #[]
  let mut out : Facts.Cache := []
  let mut n := 0
  for f in os do
    match cache.find? (fun c => c.freshIx f ix) with
    | some c =>
      parts := parts.push c.decls
      out := out ++ [c]
      ix := Facts.ixAppend ix c.decls
    | none =>
      log s!"elaborating {"/".intercalate f.1}"
      let t0 ← IO.monoMsNow
      let ds ← elabOwn dir f
      if timing then
        IO.eprintln s!"leanfacts time: elaborate {"/".intercalate f.1}: {(← IO.monoMsNow) - t0} ms"
      n := n + 1
      out := out ++ [⟨f.1, f.2, ds, Facts.depsOfDeclsIx ix ds⟩]
      parts := parts.push ds
      ix := Facts.ixAppend ix ds
      if ← over then
        save (out ++ cache)
        throw (IO.userError s!"leanfacts: memory budget reached after {n} modules; run again to continue")
  return (base ++ parts.toList.flatten, out, n)

/-- The cache to keep after a pass: the entries it used or made, then the old
ones, without repeats and with at most `keep` versions of each file (the most
recent first). Any sublist of an honest cache is honest, so this is a
choice of what to remember and never of what is reported. -/
def mergeCache (out old : Facts.Cache) (keep : Nat := 4) : Facts.Cache := Id.run do
  let mut acc : Array Facts.ModCache := #[]
  let mut count : Std.HashMap (List String) Nat := {}
  for c in out ++ old do
    let k := count.getD c.path 0
    if k < keep && !acc.any (fun e => e.path == c.path && e.src == c.src && e.deps == c.deps) then
      acc := acc.push c
      count := count.insert c.path (k + 1)
  return acc.toList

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
