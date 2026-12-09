import Mochi.Shell.LeanFacts
import Mochi.Shell.Olean
import Mochi.Facts.Proof.Graph
import Mochi.Search.Lean

/-!
# `factscheck`: the evidence for C17 (not shipped)

A test driver (`docs/TCB.md`, test drivers). It elaborates a repository's
Lean files in process and reports the facts, compares them with C9's text
reader, compares the axiom closure with Lean's own `collectAxioms`, and
measures incremental re-extraction.

```
factscheck shared DIR             elaborate the library in ONE process, and diff the facts
factscheck slice DIR FROM COUNT   elaborate modules FROM… of DIR (writes oleans)
factscheck budget DIR FROM MB     elaborate from FROM while anonymous memory < MB
factscheck read DIR               read the facts off the oleans and summarise
factscheck axioms DIR             compare axiomsOf with Lean's collectAxioms
factscheck diff DIR               compare with C9's text reader
factscheck extract DIR            elaborate everything in this process, then read
factscheck incr DIR FILE OLD NEW  edit FILE, re-extract incrementally, time it
```

`slice` exists because each in-process elaboration imports its dependencies
afresh and runs their initializers, which leaves global state behind; one
process elaborates tens of modules comfortably and not hundreds. `read` then
takes the whole report in a single import, so a full extraction of a large
repository is a loop of `slice` followed by one `read`. `extract` does both in
one process, which is what the incremental path does too and what fits a
repository of a few dozen modules.
-/

open Lean Mochi.Impl Mochi.Facts Mochi.Shell.LeanFacts

/-- List every `.lean` file under a directory, as (path components, bytes). -/
partial def walk (root : System.FilePath) (pre : List String) : IO (List SrcFile) := do
  let mut out : List SrcFile := []
  for e in ← root.readDir do
    let p := pre ++ [e.fileName]
    if (← e.path.isDir) then
      if e.fileName != ".lake" && e.fileName != ".git" then
        out := out ++ (← walk e.path p)
    else if isFactsFile p then
      let b ← IO.FS.readBinFile e.path
      out := out ++ [(p, b.toList)]
  return out

def ms (a b : Nat) : String := s!"{b - a} ms"

/-- Anonymous resident memory in MB: what an import leaks and what the shared
environment avoids. -/
def rssAnon : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  match (s.splitOn "\n").find? (·.startsWith "RssAnon:") with
  | some l => return (((l.splitOn " ").filter (!·.isEmpty))[1]?.bind (·.toNat?)).getD 0 / 1024
  | none => return 0

/-- The least monad `Lean.collectAxioms` needs. -/
abbrev EnvM := StateM Environment

instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv f := modify f

def cacheDirOf (dir : System.FilePath) : System.FilePath := dir / ".lake" / "facts-cache"

/-- Read the whole report off the oleans an elaboration pass wrote. -/
unsafe def readAll (dir : System.FilePath) (fs : List SrcFile) : IO Raw := do
  let t0 ← IO.monoMsNow
  let G ← readRaw (cacheDirOf dir) fs
  let t1 ← IO.monoMsNow
  IO.println s!"read: {G.length} constants in {ms t0 t1}"
  return G

/-- Elaborate a repository in this process: the toolchain's constants, then
every module. -/
unsafe def extractAll (dir : System.FilePath) (fs : List SrcFile) (verbose : Bool := false) :
    IO (Raw × Cache × Nat × Nat) := do
  let t0 ← IO.monoMsNow
  let base ← importedBase fs
  let t1 ← IO.monoMsNow
  let (G, cache, n) ← rawIncr (cacheDirOf dir) base []
    fs (log := fun s => if verbose then IO.println s!"  {s}" else pure ())
  let t2 ← IO.monoMsNow
  IO.println s!"toolchain: {base.length} constants in {ms t0 t1}"
  IO.println s!"repository: {n} modules elaborated in {ms t1 t2}; {G.length} constants"
  return (G, cache, t1 - t0, t2 - t1)

/-- `Keyed G`, the hypothesis of every membership law, checked: no name twice.
`List.Nodup` on a hundred thousand names is quadratic, so count the distinct
ones instead. -/
def keyedCheck (G : Raw) : String :=
  let seen : Std.HashSet String := G.foldl (fun s d => s.insert d.name) {}
  if seen.size == G.length then s!"Keyed: {G.length} names, all distinct"
  else
    let counts : Std.HashMap String Nat :=
      G.foldl (fun m d => m.insert d.name ((m.getD d.name 0) + 1)) {}
    let dups := (counts.toList.filter (·.2 > 1)).map (·.1)
    s!"NOT Keyed: {G.length} constants but {seen.size} distinct names; \
repeated: {(dups.mergeSort (· < ·)).take 25}"

/-- The facts of a report, summarised. -/
def summary (G : Raw) : String :=
  let F := factsOf G
  let sorries := F.filter fun d => d.axioms.contains Mochi.LeanFacts.sorryAx
  let thms := F.filter (·.isTheorem)
  s!"{F.length} declarations, {thms.length} theorems, {sorries.length} unfinished; axioms \
{(F.flatMap (·.axioms)).eraseDups.mergeSort (· < ·)}"

/-! ## Our axiom closure against Lean's -/

unsafe def axiomsCheck (dir : System.FilePath) (fs : List SrcFile) (limit : Nat := 3000) :
    IO Unit := do
  let G ← readAll dir fs
  IO.println (keyedCheck G)
  IO.println s!"elaborated: {summary G}"
  let g := Graph.of G
  -- The library program, as `readRaw` reads it: importing the executables'
  -- roots as well would be a duplicate `main`.
  let inner := innerModules (order fs)
  let paths : Std.HashMap Name (List String) :=
    inner.foldl (fun m f => m.insert (modNameOf f.1) f.1) {}
  let imports := inner.toArray.map fun f => ({ module := modNameOf f.1 } : Import)
  enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  let t0 ← IO.monoMsNow
  let mut checked := 0
  let mut bad := 0
  let mut over := 0
  let mut under := 0
  for n in env.constants.map₁.fold (fun acc n _ => acc.push n) (#[] : Array Lean.Name) do
    let mod := ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous
    if (paths[mod]?).isSome && checked < limit then
      let ours := (g.axiomsOf (nameStr n)).mergeSort (· < ·)
      let theirs := (((Lean.collectAxioms (m := EnvM) n).run' env).map nameStr).toList.mergeSort
        (· < ·)
      checked := checked + 1
      if ours != theirs then
        bad := bad + 1
        if theirs.all (ours.contains ·) then over := over + 1 else under := under + 1
        if bad ≤ 6 then IO.println s!"MISMATCH {n}: ours={ours} lean={theirs}"
  let t1 ← IO.monoMsNow
  IO.println s!"axioms: {checked} declarations checked against Lean.collectAxioms, \
{bad} mismatches ({ms t0 t1})"
  IO.println s!"  of those, {over} where ours ⊇ Lean's (Lean's cache dropped an axiom; see \
docs/proof-plan-c17.md) and {under} where ours misses one Lean found"
  if under == 0 then
    IO.println "  so the closure never misses an axiom Lean reports"

/-! ## The elaborated facts against C9's text reader -/

/-- The text reader's declarations of one file, with line ids 1, 2, 3, … -/
def textDecls (f : SrcFile) : List Mochi.Search.Decl :=
  let ls := splitLines f.2
  Mochi.Search.fileDecls f.1 ((List.range ls.length).zip ls |>.map fun (i, t) => (i + 1, t))

unsafe def diffCheck (dir : System.FilePath) (fs : List SrcFile) : IO Unit := do
  let G ← readAll dir fs
  let g := Graph.of G
  let F := factsOf G
  IO.println s!"elaborated: {summary G}"
  let leanFs := fs.filter fun f => isFactsFile f.1
  let tds := leanFs.flatMap textDecls
  IO.println s!"text reader: {tds.length} declarations"
  -- names
  let elabNames := (F.map (·.name)).eraseDups
  let textNames := (tds.map fun d => nameStrOf d.name).eraseDups
  let both := textNames.filter (elabNames.contains ·)
  let textOnly := textNames.filter fun n => !elabNames.contains n
  let elabOnly := elabNames.filter fun n => !textNames.contains n
  IO.println s!"names: {both.length} in both, {textOnly.length} text only, \
{elabOnly.length} elaborated only"
  for n in textOnly.take 8 do IO.println s!"  text only: {n}"
  for n in elabOnly.take 8 do IO.println s!"  elaborated only: {n}"
  -- sorry
  let textSorry := (tds.filter fun d => decide (Mochi.Search.HasSorry d)).map fun d =>
    nameStrOf d.name
  let elabSorry := (F.filter fun d => d.axioms.contains Mochi.LeanFacts.sorryAx).map (·.name)
  let missed := elabSorry.filter fun n => !textSorry.contains n && both.contains n
  let spurious := textSorry.filter fun n => !elabSorry.contains n && both.contains n
  IO.println s!"sorry: text {textSorry.length}, elaborated {elabSorry.length}; \
on shared declarations the text reader misses {missed.length} and reports \
{spurious.length} that are proved"
  for n in missed.take 8 do IO.println s!"  missed by the text reader: {n}"
  for n in spurious.take 8 do IO.println s!"  text reader false alarm: {n}"
  -- uses
  let src : Mochi.Search.Source := ⟨[], leanFs.map fun f =>
    let ls := splitLines f.2
    (f.1, (List.range ls.length).zip ls |>.map fun (i, t) => (i + 1, t))⟩
  let ix := Mochi.Search.Index.build src
  let mut tEdges := 0
  let mut tReal := 0
  let mut eEdges := 0
  let mut eSeen := 0
  for i in [0:ix.decls.size] do
    match ix.decls[i]? with
    | none => pure ()
    | some d =>
      let n := nameStrOf d.name
      if both.contains n then
        let theirs := ((ix.uses i).filterMap fun j =>
          (ix.decls[j]?).map fun e => nameStrOf e.name).eraseDups
        let ours := (g.uses n).filter fun r => both.contains r
        tEdges := tEdges + theirs.length
        tReal := tReal + (theirs.filter (ours.contains ·)).length
        eEdges := eEdges + ours.length
        eSeen := eSeen + (ours.filter (theirs.contains ·)).length
  IO.println s!"uses on shared declarations: text {tEdges} edges of which {tReal} elaborated; \
elaborated {eEdges} edges of which {eSeen} seen by the text reader"
  -- `defs`: the same suffix lookup on both sides
  let mut dSame := 0
  let mut dDiff := 0
  for n in both.take 400 do
    let q := (comps n).getLast?.getD ""
    let ours := (g.defs q).filter (both.contains ·) |>.mergeSort (· < ·)
    let theirs := ((ix.defs [q]).filterMap fun j =>
      (ix.decls[j]?).map fun e => nameStrOf e.name).filter (both.contains ·) |>.eraseDups
      |>.mergeSort (· < ·)
    if ours == theirs then dSame := dSame + 1 else dDiff := dDiff + 1
  IO.println s!"defs by last component, on 400 shared names: {dSame} agree, {dDiff} differ"
where
  nameStrOf (n : Mochi.Search.Name) : String := ".".intercalate n

/-! ## Incremental re-extraction -/

/-- Replace the first occurrence of `old` by `new` in `b`. -/
def replaceFirst (b old new : Bytes) : Option Bytes :=
  let rec go (pre : Bytes) : Bytes → Option Bytes
    | [] => none
    | c :: r =>
      if old.isPrefixOf (c :: r) then some (pre.reverse ++ new ++ (c :: r).drop old.length)
      else go (c :: pre) r
  go [] b

unsafe def incrCheck (dir : System.FilePath) (fs : List SrcFile) (file old new : String) :
    IO UInt32 := do
  let cacheDir := cacheDirOf dir
  let base ← importedBase fs
  let t0 ← IO.monoMsNow
  let (G0, cache, n0) ← rawIncr cacheDir base [] fs
  let t1 ← IO.monoMsNow
  IO.println s!"full: {n0} modules in {ms t0 t1}; {summary G0}"
  -- the edit
  let target := (file.splitOn "/").filter (!·.isEmpty)
  let some f := fs.find? (·.1 == target) | do
    IO.println s!"no such file: {file}"; return 1
  let some src' := replaceFirst f.2 old.toUTF8.toList new.toUTF8.toList | do
    IO.println s!"{file}: not found: {old}"; return 1
  let fs' := fs.map fun g => if g.1 == target then (g.1, src') else g
  -- incremental
  let t2 ← IO.monoMsNow
  let (G1, cache1, n1) ← rawIncr cacheDir base cache fs'
    (log := fun s => IO.println s!"  {s}")
  let t3 ← IO.monoMsNow
  IO.println s!"incremental: {n1} of {fs.length} modules in {ms t2 t3}; {summary G1}"
  -- which declarations' facts actually changed
  let F0 := factsOf G0
  let F1 := factsOf G1
  let changed := F1.filter fun d => !F0.contains d
  let gone := F0.filter fun d => !F1.contains d
  IO.println s!"facts changed: {changed.length} new or different, {gone.length} gone"
  for d in changed.take 8 do IO.println s!"  changed: {d.name}"
  for d in gone.take 8 do IO.println s!"  gone: {d.name}"
  -- and the same thing from scratch, to check incrRaw_eq on this repository
  let t4 ← IO.monoMsNow
  let (G2, _, n2) ← rawIncr cacheDir base [] fs'
  let t5 ← IO.monoMsNow
  IO.println s!"from scratch: {n2} modules in {ms t4 t5}"
  -- back to the original source, with both versions remembered (`mergeCache`):
  -- the first fresh entry of each module is the original's, so nothing is
  -- elaborated and the report is the original full one
  let (G3, _, n3) ← rawIncr cacheDir base (mergeCache cache1 cache) fs
  IO.println s!"back to the original with both versions cached: {n3} modules elaborated"
  if n3 != 0 || G3 != G0 then
    IO.println "MISMATCH: the multi-version cache did not give back the original report"
    return 1
  if G1 == G2 then
    IO.println "incremental report = full report"
    return 0
  else
    IO.println "MISMATCH: incremental report differs from the full report"
    let a := G1.filter fun d => !G2.contains d
    let b := G2.filter fun d => !G1.contains d
    IO.println s!"  only incremental: {(a.map (·.name)).take 10}"
    IO.println s!"  only full: {(b.map (·.name)).take 10}"
    return 1

/-- `factscheck olean DIR`: the nodes `leanfacts statements` reads off a Lake
build's `.olean` files, against the elaborator's report of the same sources:
for every declaration written in the repository, the same statement hash, the
same body hash for a definition, and a definition's mentions the same set.
The differential check for the part of the fingerprint check that is Lean
meta code (`Shell/Olean.lean`, `Facts.Fp.nodeOf` on `.olean` constants). -/
unsafe def oleanCheck (dir : System.FilePath) (fs : List SrcFile) : IO UInt32 := do
  let some E ← Mochi.Shell.Olean.repoNodes dir fs | do
    IO.println "a module has no .olean (run lake build first)"; return 1
  let base ← importedBase fs
  let (G, _, n) ← rawIncr (cacheDirOf dir) base [] fs
  IO.println s!"elaborated {n} modules; {E.size} constants read from .olean files"
  let mut bad := 0
  let mut seen := 0
  for d in G.filter (·.written) do
    seen := seen + 1
    match E[d.name]? with
    | none => bad := bad + 1; IO.println s!"  missing from the .olean files: {d.name}"
    | some nd =>
      let depsOk := d.kind != .defn ||
        (nd.deps.all (d.refs.contains ·) && d.refs.all (nd.deps.contains ·))
      if nd.stmt != d.stmt || nd.body != d.value || nd.kind != d.kind || !depsOk then
        bad := bad + 1
        if bad ≤ 10 then IO.println s!"  differs: {d.name}"
  IO.println s!"{seen} declarations compared, {bad} differ"
  -- the facts the gate reads (P1-P3), from the `.olean` files and from the elaborator
  let some raw ← Mochi.Shell.Olean.repoRaw dir (Mochi.Facts.order fs) | do
    IO.println "a module has no .olean"; return 1
  let Fo := factsOf (base ++ raw)
  let Fe := factsOf G
  let byName (F : Mochi.LeanFacts.Facts) := F.mergeSort fun a b => decide (a.name ≤ b.name)
  let (So, Se) := (byName Fo, byName Fe)
  let mut fbad := 0
  for d in Se do
    if !So.contains d then
      fbad := fbad + 1
      if fbad ≤ 10 then IO.println s!"  facts differ: {d.name}"
  if So.length != Se.length then fbad := fbad + 1
  IO.println s!"facts: {Se.length} from the elaborator, {So.length} from the .olean files, {fbad} differ"
  return (if bad == 0 && fbad == 0 then 0 else 1)

/-- `LEAN_SYSROOT` if set, else `lean --print-prefix` (see `leanfacts`). -/
unsafe def sysroot : IO System.FilePath := do
  match ← IO.getEnv "LEAN_SYSROOT" with
  | some p => return p
  | none => findSysroot

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← sysroot)
  match args with
  | ["extract", d] =>
    let fs ← walk d []
    IO.println s!"{fs.length} Lean files"
    let (G, _, _, _) ← extractAll d fs (verbose := true)
    IO.println s!"facts: {summary G}"
    return 0
  | ["shared", d] =>
    -- C17: the whole library program in one process, one import, and the
    -- facts diffed against `elabSlice`'s faithful per-module imports.
    let fs ← walk d []
    let inner := innerModules (order fs)
    let a0 ← rssAnon
    let t0 ← IO.monoMsNow
    let (G, n, bad) ← rawShared inner
    let t1 ← IO.monoMsNow
    let a1 ← rssAnon
    IO.println s!"shared: {n} modules in one process in {ms t0 t1}; anon {a0} -> {a1} MB \
({if n == 0 then 0 else (a1 - a0) / n} MB per module); {G.length} constants"
    IO.println (keyedCheck G)
    IO.println s!"facts: {summary G}"
    if bad.isEmpty then IO.println "every module elaborated without errors"
    else
      IO.println s!"{bad.length} modules reported errors:"
      for p in bad.take 8 do IO.println s!"  {"/".intercalate p}"
    -- the faithful report, off the oleans an `elabSlice` pass wrote
    let H ← readAll d fs
    let FG := (factsOf G).filter fun x => x.name != ""
    let FH := factsOf H
    let nameOf (l : List Mochi.LeanFacts.Decl) : Std.HashSet String :=
      l.foldl (fun s x => s.insert x.name) {}
    let ng := nameOf FG
    let nh := nameOf FH
    let onlyShared := (FG.filter fun x => !nh.contains x.name).map (·.name)
    let onlyFaithful := (FH.filter fun x => !ng.contains x.name).map (·.name)
    let shd : Std.HashMap String Mochi.LeanFacts.Decl :=
      FG.foldl (fun m x => m.insert x.name x) {}
    let differ := FH.filter fun x => match shd[x.name]? with
      | some y => y.stmtHash != x.stmtHash || y.axioms.mergeSort (· < ·) != x.axioms.mergeSort (· < ·)
      | none => false
    IO.println s!"against the faithful per-module report: {FG.length} shared vs {FH.length} \
faithful declarations; {onlyShared.length} only shared, {onlyFaithful.length} only faithful, \
{differ.length} with a different statement hash or axiom set"
    for x in onlyShared.take 5 do IO.println s!"  only shared: {x}"
    for x in onlyFaithful.take 5 do IO.println s!"  only faithful: {x}"
    for x in (differ.map (·.name)).take 5 do IO.println s!"  differs: {x}"
    return (if differ.isEmpty && onlyFaithful.isEmpty && bad.isEmpty then 0 else 1)
  | ["slice", d, a, b] =>
    match a.toNat?, b.toNat? with
    | some a, some b =>
      let fs ← walk d []
      let n ← elabSlice (cacheDirOf d) fs a b (log := fun s => IO.println s!"  {s}")
      IO.println s!"slice {a}..{a + n} of {fs.length} elaborated"
      return 0
    | _, _ => IO.println "usage: factscheck slice DIR FROM COUNT"; return 1
  | ["budget", d, a, b] =>
    -- elaborate from A while anonymous memory stays under B MB
    match a.toNat?, b.toNat? with
    | some from_, some budget =>
      let fs ← walk d []
      let a0 ← rssAnon
      let t0 ← IO.monoMsNow
      let n ← elabUntil (cacheDirOf d) fs from_ budget (log := fun s => IO.println s!"  {s}")
      let t1 ← IO.monoMsNow
      IO.println s!"budget: {from_}..{from_ + n} of {fs.length} in {ms t0 t1}; \
anon {a0} -> {← rssAnon} MB of {budget} MB"
      IO.println s!"next {from_ + n}"
      return 0
    | _, _ => IO.println "usage: factscheck budget DIR FROM BUDGET_MB"; return 1
  | ["read", d] =>
    let fs ← walk d []
    let t0 ← IO.monoMsNow
    let gs ← readRaws (cacheDirOf d) fs
    let t1 ← IO.monoMsNow
    IO.println s!"read: {gs.length} programs in {ms t0 t1}"
    for (p, G) in gs do
      let name := if p.isEmpty then "library" else "/".intercalate p
      IO.println s!"-- {name}: {G.length} constants"
      IO.println s!"   {keyedCheck G}"
      IO.println s!"   facts: {summary G}"
      let F := factsOf G
      for f in (F.filter fun x => x.axioms.contains Mochi.LeanFacts.sorryAx).take 10 do
        IO.println s!"   unfinished: {f.name}"
    return 0
  | ["axioms", d] => axiomsCheck d (← walk d []); return 0
  | ["axioms", d, k] =>
    axiomsCheck d (← walk d []) (k.toNat?.getD 3000); return 0
  | ["diff", d] => diffCheck d (← walk d []); return 0
  | ["incr", d, f, old, new] => incrCheck d (← walk d []) f old new
  | ["olean", d] => oleanCheck d (← walk d [])
  | _ =>
    IO.println "usage: factscheck slice DIR FROM COUNT | read DIR | extract DIR | \
axioms DIR | diff DIR | incr DIR FILE OLD NEW | olean DIR"
    return 1
