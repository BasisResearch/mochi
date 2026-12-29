import Mochi.Facts.Fingerprint
import Mochi.Facts.Modules
import Mochi.Shell.FactsBase
import Lean

/-!
# Statement nodes from `.olean` files (trusted)

The fingerprint check (`Facts/Fingerprint.lean`) needs, for every constant of
the repository, its node: kind, universe parameters, type hash, body hash
where Lean may unfold it, and what it mentions. Those are read straight off
the `.olean` files the workspace's Lake build wrote, with
`Lean.readModuleData`: no import, no elaboration. A module that uses the
module system keeps its full constants (theorems with their real kind,
definitions with their bodies, private declarations) in `.olean.private`;
its public `.olean` shows theorems as axioms and may hide bodies. So the
private file is read when there is one.

Only the repository's modules are read. A constant they mention from an
import (Mathlib, the toolchain) has no node on either side, so it never
counts as changed: the check is relative to the environment, and the
environment must be the same before and after (the shell checks the imports'
`.olean` files with `FactsBase`'s key, and falls back to `leanfacts`
otherwise).

Trusted (`docs/TCB.md`): that the `.olean` files are what Lean wrote for the
current sources. `freshBuild` asks Lake (`lake build --no-build`, which exits
3 when anything would be rebuilt); a workspace whose build is not fresh, or
missing, is checked by `leanfacts` instead. And, as for every artefact in the
workspace, that whoever wrote the build did not forge it: the `.olean` files
are the agent's (the decision record is in the landspeed report).
-/

namespace Mochi.Shell.Olean

open Lean Mochi.Facts Mochi.Facts.Fp

/-- Where Lake puts a module's `.olean` files under a package directory. -/
def oleanBase (pkg : System.FilePath) (mod : List String) : System.FilePath :=
  let cs := Facts.modName mod
  (cs.dropLast.foldl (fun (d : System.FilePath) (s : String) => d / (s : System.FilePath))
    (pkg / ".lake" / "build" / "lib" / "lean")) / ((cs.getLast?.getD "Main") : System.FilePath)

/-- A module's full data. Under the module system the parts are saved
together, sharing objects (`saveModuleDataParts`), so they are read together:
the public `.olean`, `.olean.server`, then `.olean.private`, whose constants
are all of them, with theorems as theorems and every body, and whose entries
are all of them. Without the module system the `.olean` alone. `none` when the
build has no `.olean`. -/
unsafe def moduleData (pkg : System.FilePath) (mod : List String) : IO (Option ModuleData) := do
  let b := oleanBase pkg mod
  let pub : System.FilePath := b.toString ++ ".olean"
  let srv : System.FilePath := b.toString ++ ".olean.server"
  let priv : System.FilePath := b.toString ++ ".olean.private"
  if !(← pub.pathExists) then return none
  let (main, _) ← readModuleData pub
  if !main.isModule then return some main
  let parts ← readModuleDataParts #[pub, srv, priv]
  return parts.back?.map (·.1)

/-- A module's full constants (`moduleData`). -/
unsafe def moduleConstants (pkg : System.FilePath) (mod : List String) :
    IO (Option (Array ConstantInfo)) :=
  return (← moduleData pkg mod).map (·.constants)

/-- The source lines of the declarations a module wrote: its entries for
`declRangeExt`, which Lean saves for every declaration with a source range
(server and private levels; the only level without the module system). A
constant without one was generated (a recursor, an auxiliary lemma). -/
unsafe def declLines (md : ModuleData) : Std.HashMap Name (Nat × Nat) :=
  match md.entries.find? (fun e => e.1 == `Lean.declRangeExt || e.1 == `declRangeExt) with
  | some (_, es) => es.foldl (init := {}) fun m e =>
      let (n, r) : Name × DeclarationRanges := unsafeCast e
      m.insert n (r.range.pos.line, r.range.endPos.line)
  | none => {}

/-- The repository's declarations as the elaborator reports them
(`LeanFacts.ownDecls`), read off the `.olean` files instead: each module's
constants, with its source range when it has one. `factscheck olean` checks
the two agree. `none` when a module has no `.olean`. -/
unsafe def repoRaw (pkg : System.FilePath) (fs : List SrcFile) : IO (Option (List RawDecl)) := do
  let mut out : Array RawDecl := #[]
  for f in fs do
    let some md ← moduleData pkg f.1 | return none
    let lines := declLines md
    for c in md.constants do
      let refs := ((Facts.refsOf c).foldl (fun s n => s.insert n) ({} : NameSet)).toList
      out := out.push <| match lines[c.name]? with
        | some (l, e) => Facts.ofConstWith f.1 l e refs c.name c
        | none => Facts.ofGeneratedWith f.1 refs c.name c
  return some out.toList

/-- Every constant of the repository's modules, as nodes. `none` when a
module has no `.olean`. The regions stay mapped for the life of the process,
which is short. -/
unsafe def repoNodes (pkg : System.FilePath) (fs : List SrcFile) : IO (Option Nodes) := do
  let mut E : Nodes := {}
  for f in fs do
    let some cs ← moduleConstants pkg f.1 | return none
    for c in cs do
      E := E.insertIfNew (nameStr c.name) (nodeOf c)
  return some E

/-- The written declarations of the repository's modules as **kind, name and
file only** -- what `tree-nodes` records beside the nodes, and nothing else.

`repoRaw` carries each constant's `refs` as well: every constant its statement
and value mention, as strings, which is what the facts graph is built from. On
`spec/Mochi` that is tens of thousands of constants each with its own list, and
it was 25 GB of anonymous memory -- the statement check's unit was OOM-killed at
its 24 GB cap by `leanfacts`, about 51 s in, three times, after the build itself
had been bounded. `tree-nodes` then used the result for one `kind\tname\tfile`
line per written declaration and threw the rest away.

A declaration is written exactly when the module records a line for it, which is
what `ofConstWith` (`written := true`) and `ofGeneratedWith` (`false`) turn on.
One module's data is live at a time here, as in `repoRaw`; it is the accumulated
`refs` that this drops, not the per-module streaming. -/
unsafe def repoWritten (pkg : System.FilePath) (fs : List SrcFile) :
    IO (Option (List (Facts.Kind × String × List String))) := do
  let mut out : Array (Facts.Kind × String × List String) := #[]
  for f in fs do
    let some md ← moduleData pkg f.1 | return none
    let lines := declLines md
    for c in md.constants do
      if (lines[c.name]?).isSome then
        out := out.push (Facts.kindOf c, Facts.nameStr c.name, f.1)
  return some out.toList

/-- The written declarations of `fs` that depend on `sorryAx`, through any of the repository's
constants: file, line, kind and name. This is Lean's elaborated term, not the text, so the word
in a comment or a string is nothing. A name two programs both define (`main`) is each file's own. -/
unsafe def repoSorries (pkg : System.FilePath) (fs : List SrcFile) :
    IO (Option (List (List String × Nat × Facts.Kind × String))) := do
  let mut cs : Array (Nat × ConstantInfo × Option Nat) := #[]
  let mut ids : Std.HashMap Name (List Nat) := {}
  let mut files : Array (List String) := #[]
  for f in fs do
    let some md ← moduleData pkg f.1 | return none
    let lines := declLines md
    for c in md.constants do
      ids := ids.insert c.name (cs.size :: ids.getD c.name [])
      cs := cs.push (files.size, c, (lines[c.name]?).map (·.1))
    files := files.push f.1
  let mut users : Std.HashMap Nat (List Nat) := {}
  let mut todo : List Nat := []
  let mut bad : Std.HashSet Nat := {}
  for i in [0:cs.size] do
    let (m, c, _) := cs[i]!
    -- each constant once: `refsOf` repeats one per occurrence, which is tens of GB here
    for r in c.getUsedConstantsAsSet do
      if r == ``sorryAx then
        unless bad.contains i do bad := bad.insert i; todo := i :: todo
      let js := ids.getD r []
      let own := js.filter fun j => cs[j]!.1 == m
      for j in (if own.isEmpty then js else own) do users := users.insert j (i :: users.getD j [])
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail!
    for u in users.getD i [] do
      unless bad.contains u do bad := bad.insert u; todo := u :: todo
  let mut out := #[]
  for i in [0:cs.size] do
    if bad.contains i then
      if let (m, c, some l) := cs[i]! then
        out := out.push (files[m]!, l, Facts.kindOf c, Facts.nameStr ((privateToUserName? c.name).getD c.name))
  return some out.toList

/-- Lake's own verdict on the build: `lake build --no-build` exits 0 when
nothing would be rebuilt, 3 when something would. -/
def freshBuild (pkg : System.FilePath) : IO Bool := do
  if (← IO.getEnv "LEANFACTS_TRUST_BUILD").isSome then return true
  let out ← IO.Process.output { cmd := "lake", args := #["build", "--no-build"], cwd := pkg }
  return out.exitCode == 0

/-! ## The nodes file -/

open Mochi.Shell.FactsBase in
def encodeNodes (E : Nodes) : ByteArray := Id.run do
  let es := E.toList.mergeSort fun a b => decide (a.1 ≤ b.1)
  let mut b := putU32 ByteArray.empty es.length
  for (n, nd) in es do
    b := putStr b n
    b := b.push (kindByte nd.kind)
    b := putU32 b nd.levels.length
    for l in nd.levels do b := putStr b l
    b := putStr b nd.stmt
    match nd.body with
    | some v => b := putStr (b.push 1) v
    | none => b := b.push 0
    b := putU32 b nd.deps.length
    for d in nd.deps do b := putStr b d
  return b

open Mochi.Shell.FactsBase in
def decodeNodes (b : ByteArray) : Rd Nodes := do
  let n ← getU32 b
  let mut E : Nodes := {}
  for _ in [0:n] do
    let name ← getStr b
    let some kind := byteKind (← getU8 b) | throw "bad kind"
    let nl ← getU32 b
    let mut levels : Array String := #[]
    for _ in [0:nl] do levels := levels.push (← getStr b)
    let stmt ← getStr b
    let body ← match ← getU8 b with
      | 0 => pure none
      | 1 => some <$> getStr b
      | _ => throw "bad body tag"
    let nd ← getU32 b
    let mut deps : Array String := #[]
    for _ in [0:nd] do deps := deps.push (← getStr b)
    E := E.insert name ⟨kind, levels.toList, stmt, body, deps.toList⟩
  return E

/-- A nodes file: magic, the change or base it is for, the environment key,
then the nodes. -/
def nodesMagic : String := "mochi statement nodes v1\n"

def renderNodes (label : String) (envKey : String) (E : Nodes) : ByteArray :=
  let b := Mochi.Shell.FactsBase.putStr nodesMagic.toUTF8 label
  let b := Mochi.Shell.FactsBase.putStr b envKey
  b.append (encodeNodes E)

/-- Read a nodes file: (label, environment key, nodes). -/
def readNodes (p : System.FilePath) : IO (Option (String × String × Nodes)) := do
  if !(← p.pathExists) then return none
  let b ← IO.FS.readBinFile p
  let m := nodesMagic.toUTF8
  if b.size < m.size || b.extract 0 m.size != m then return none
  let rd : Mochi.Shell.FactsBase.Rd (String × String × Nodes) := do
    let l ← Mochi.Shell.FactsBase.getStr b
    let k ← Mochi.Shell.FactsBase.getStr b
    let E ← decodeNodes b
    return (l, k, E)
  match rd.run m.size |>.run with
  | .ok (r, p) => return if p == b.size then some r else none
  | .error _ => return none

/-- Write a nodes file, and read it back before keeping it. -/
def writeNodes (p : System.FilePath) (label envKey : String) (E : Nodes) : IO Unit := do
  if let some d := p.parent then IO.FS.createDirAll d
  let tmp := p.withExtension s!"tmp{← IO.monoNanosNow}"
  IO.FS.writeBinFile tmp (renderNodes label envKey E)
  match ← readNodes tmp with
  | some (l, k, E') =>
    if l == label && k == envKey && E'.toList.all (fun (n, nd) => E[n]? == some nd) &&
        E'.size == E.size then
      IO.FS.rename tmp p
      return
  | none => pure ()
  IO.FS.removeFile tmp
  throw (IO.userError "leanfacts: the nodes file did not read back equal")

/-- The environment a repository's nodes are relative to: `FactsBase`'s key
of its imports (this executable, the imports, and every `.olean` of their
closure with its size and modification time), when the base file that records
the closure is current; `none` otherwise. -/
def envKey (cacheDir : System.FilePath) (fs : List SrcFile) : IO (Option String) := do
  let imports := (Mochi.Shell.FactsBase.canonImports fs).toArray.map fun m =>
    ({ module := LeanFacts.nameOfComps m } : Import)
  Mochi.Shell.FactsBase.envKeyOf cacheDir imports

end Mochi.Shell.Olean
