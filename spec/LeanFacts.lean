import Mochi.Facts.Repo
import Mochi.Impl.Agent.Cli
import Mochi.Facts.Land
import Mochi.Shell.LeanFacts

/-!
# `leanfacts`: the elaborated facts of a Mochi store

Mochi is written in Lean, so it runs Lean's elaborator on the repository it
is storing, in its own process, and reads the facts straight off the
`Environment` (`Mochi/Shell/LeanFacts.lean`, `Mochi/Facts/`).

```
leanfacts DIR write            elaborate main and write .mochi/facts (C17 gate input)
leanfacts DIR write WS         elaborate workspace WS and write WS/.mochi/facts
leanfacts DIR gate             the exact P1-P3 verdict for the last landing
leanfacts DIR facts            every declaration: statement hash, axioms, sorry
leanfacts DIR obligations      the unfinished proofs on main (C14 P6)
leanfacts DIR defs NAME        the declarations NAME refers to (dotted suffix)
leanfacts DIR axioms NAME      the axioms NAME's proof uses
leanfacts DIR deps NAME        what NAME depends on, transitively
leanfacts DIR dependents NAME  what depends on NAME, transitively
leanfacts DIR uses NAME        what NAME mentions
leanfacts DIR sorries          every unfinished proof, by name
leanfacts DIR dump             every written declaration as one JSON line: kind,
                               statement and value hashes, file, line, axioms,
                               sorry, uses (what graders and E2 read)
leanfacts DIR gate A B         the P1-P3 report from landed change A to B
```

The store is read with the same loader `mochi search` uses
(`Fast.FState.load`), and the files come from C9's source (`Search.fastSource`),
which `facts_twin` proves is the source the log replays to. Everything after
that is the proved core. The two trusted steps are reading the two store
files and the elaborator itself (`docs/TCB.md`).
-/

open Lean Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Facts Mochi.Shell.LeanFacts

/-- Read a file as bytes; an absent file reads as `[]`. Trusted
(`docs/TCB.md`). -/
def readBytes (p : System.FilePath) : IO Bytes := do
  if ← p.pathExists then return (← IO.FS.readBinFile p).toList else return []

def usage : String :=
  "usage: leanfacts DIR write [WS] | gate | facts | obligations | defs NAME | axioms NAME | \
deps NAME | dependents NAME | uses NAME | sorries | dump | gate-between A B\n"

/-- Where the olean cache and the incremental cache live. -/
def cacheDir (dir : System.FilePath) : System.FilePath := dir / ".mochi" / "facts-cache"

def cacheFile (dir : System.FilePath) : System.FilePath := cacheDir dir / "cache.bin"

/-- Read the incremental cache (`Facts.Cache`) left by an earlier run. An
unreadable or absent cache is simply empty: every module is re-elaborated,
and `incrRaw_eq` holds either way. -/
def readCache (dir : System.FilePath) : IO Cache := do
  if ← (cacheFile dir).pathExists then
    return (parseCache (← readBytes (cacheFile dir))).getD []
  else return []

def writeCache (dir : System.FilePath) (c : Cache) : IO Unit := do
  IO.FS.createDirAll (cacheDir dir)
  IO.FS.writeBinFile (cacheFile dir) (renderCache c).toByteArray

/-- Elaborate a repository's Lean files incrementally, reusing the cache from
the last run, and leave the cache for the next. With `LEANFACTS_BUDGET_MB`
set, a pass stops once anonymous memory passes it, leaving the cache for a
rerun (exit 75), so a large repository is extracted by rerunning until 0. -/
unsafe def elabFacts (dir : System.FilePath) (src : List SrcFile) : IO (Raw × Nat) := do
  let base ← importedBase src
  let budget := (← IO.getEnv "LEANFACTS_BUDGET_MB").bind (·.toNat?)
  let over : IO Bool := match budget with
    | some b => do return (← rssAnonMB) > b
    | none => return false
  let (G, cache, n) ← rawIncr (cacheDir dir) base (← readCache dir) src
    (save := writeCache dir) (over := over)
  writeCache dir cache
  IO.eprintln s!"leanfacts: {n} of {src.length} modules elaborated, {G.length} constants"
  return (G, n)

/-- Elaborate the repository's Lean files and derive the fact graph. -/
unsafe def graphOf (dir : System.FilePath) (src : List SrcFile) : IO (Raw × Graph) := do
  let (G, _) ← elabFacts dir src
  -- `Keyed` is the hypothesis of every membership law. It fails when the
  -- repository is not one Lean program: two `lean_exe` roots that do not
  -- import each other may both declare `main`. Say so rather than answer
  -- about an arbitrary one of them.
  let seen : Std.HashSet String := G.foldl (fun s d => s.insert d.name) {}
  if seen.size != G.length then
    IO.eprintln s!"leanfacts: warning: {G.length - seen.size} constants share a name with \
another; this repository is more than one Lean program, and a query about such a name \
answers about one of them"
  return (G, Graph.of G)

/-- The Lean toolchain to elaborate with: `LEAN_SYSROOT` if it is set, else
whatever `lean --print-prefix` reports. The override matters because
`leanfacts` runs in the store's directory, where elan would otherwise pick
the *default* toolchain and not the one this binary was built with. -/
unsafe def sysroot : IO System.FilePath := do
  match ← IO.getEnv "LEAN_SYSROOT" with
  | some p => return p
  | none => findSysroot

/-- Every `.lean` file under a directory, as (path components, bytes): what a
workspace's facts are elaborated from, since the agent's edits are not in the
store yet. Trusted (`docs/TCB.md`), as `mochi`'s own `walk` is. -/
partial def walkWs (root : System.FilePath) (pre : List String) : IO (List SrcFile) := do
  let mut out : List SrcFile := []
  for e in ← root.readDir do
    let p := pre ++ [e.fileName]
    if ← e.path.isDir then
      if e.fileName != ".mochi" && e.fileName != ".lake" then out := out ++ (← walkWs e.path p)
    else if isFactsFile p then out := out ++ [(p, (← IO.FS.readBinFile e.path).toList)]
  return out

/-- The change `main` ends at, which labels the facts of the head. -/
def mainTip (st : FState) : ChangeId := (st.main.toList.getLast?).getD 0

unsafe def main (args : List String) : IO UInt32 := do
  try main' args catch e =>
    IO.eprintln (toString e)
    return (if (toString e).startsWith "leanfacts: memory budget" then 75 else 1)
where main' (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← sysroot)
  match args with
  | dir :: rest =>
    let d : System.FilePath := dir
    if !(← (d / ".mochi").pathExists) then
      IO.eprint s!"no store in {dir}\n"
      return 1
    let objs ← readBytes (d / ".mochi" / "objects")
    let logb ← readBytes (d / ".mochi" / "log")
    match FState.load objs logb with
    | .error e => IO.eprint (e ++ "\n"); return 1
    | .ok st =>
      let src := leanSrc (Mochi.Search.fastSource st st.headView)
      match rest with
      | ["write"] =>
        -- the facts of `main`, for `mochi land`'s gate
        let (G, _) ← elabFacts d src
        let f : FactsFile := ⟨mainTip st, factsOf G⟩
        IO.FS.writeBinFile (d / ".mochi" / "facts") (renderFactsFile f).toByteArray
        IO.println s!"wrote .mochi/facts: {f.facts.length} declarations at change {f.at?}"
        return 0
      | ["write", ws] =>
        -- the facts of a workspace, for `mochi land`'s gate
        let wsd : System.FilePath := if ws.contains '/' then ws else "ws/" ++ ws
        let dir := d / wsd
        if !(← dir.isDir) then IO.eprint s!"no workspace {wsd}\n"; return 1
        let bs ← readBytes (dir / ".mochi" / "base")
        let base := match Mochi.Impl.Agent.Base.parse bs with
          | some (.change n) => n
          | _ => mainTip st
        let (G, _) ← elabFacts d (← walkWs dir [])
        let f : FactsFile := ⟨base, factsOf G⟩
        IO.FS.createDirAll (dir / ".mochi")
        IO.FS.writeBinFile (dir / ".mochi" / "facts") (renderFactsFile f).toByteArray
        IO.println s!"wrote {wsd}/.mochi/facts: {f.facts.length} declarations at base {f.at?}"
        return 0
      | ["gate"] =>
        -- the exact P1-P3 verdict for the last landing, from the store
        let M := st.main.toList
        match M.dropLast.getLast? with
        | none => IO.eprint "no landing to gate\n"; return 1
        | some prev =>
          let pf := parsePolicy (← readBytes (d / ".mochi" / "pinned"))
          let (bs, as) := gateSources st prev
          let (Gb, _) ← elabFacts d bs
          let (Ga, _) ← elabFacts d as
          let v := gateVerdictAt pf (factsOf Gb) (factsOf Ga)
          for t in v.lines do IO.println t
          if !pf.on then IO.println "gate: off (.mochi/pinned pins nothing)"
          -- leave main's facts for the next `mochi land`
          IO.FS.writeBinFile (d / ".mochi" / "facts")
            (renderFactsFile ⟨mainTip st, factsOf Ga⟩).toByteArray
          return (if v.flagged then 3 else 0)
      | ["facts"] =>
        let (G, _) ← graphOf d src
        let F := factsOf G
        for f in F do
          IO.println s!"{f.name}  {f.stmtHash.take 16}  \
{if f.isTheorem then "theorem" else "def"}  axioms={f.axioms}"
        IO.println s!"-- {F.length} declarations"
        return 0
      | ["obligations"] =>
        let (G, _) ← graphOf d src
        let F := Forge.obligations (factsOf G)
        for f in F do IO.println s!"{f.name}  {f.stmtHash.take 16}"
        IO.println s!"-- {F.length} unfinished"
        return 0
      | ["axioms", n] =>
        let (_, g) ← graphOf d src
        IO.println s!"{n}: {(g.axiomsOf n).mergeSort (· < ·)}"
        return 0
      | ["deps", n] =>
        let (_, g) ← graphOf d src
        let ds := (g.deps n).mergeSort (· < ·)
        for m in ds do IO.println m
        IO.println s!"-- {ds.length} dependencies"
        return 0
      | ["uses", n] =>
        let (_, g) ← graphOf d src
        let ds := (g.uses n).mergeSort (· < ·)
        for m in ds do IO.println m
        IO.println s!"-- {ds.length} used"
        return 0
      | ["defs", n] =>
        let (_, g) ← graphOf d src
        let ds := (g.defs n).mergeSort (· < ·)
        for m in ds do IO.println m
        IO.println s!"-- {ds.length} declarations"
        return 0
      | ["dependents", n] =>
        let (_, g) ← graphOf d src
        let ds := (g.dependents n).mergeSort (· < ·)
        for m in ds do IO.println m
        IO.println s!"-- {ds.length} dependents"
        return 0
      | ["sorries"] =>
        let (_, g) ← graphOf d src
        let ds := g.sorries.mergeSort (· < ·)
        for m in ds do IO.println m
        IO.println s!"-- {ds.length} unfinished"
        return 0
      | ["dump"] =>
        let (G, g) ← graphOf d src
        let kind : Mochi.Facts.Kind → String
          | .ax => "axiom" | .thm => "theorem" | .defn => "def" | .other => "other"
        let mut n := 0
        for r in G.filter (·.written) do
          let ax := (g.axiomsOf r.name).mergeSort (· < ·)
          IO.println (Json.compress (Json.mkObj [("name", r.name), ("kind", kind r.kind),
            ("stmt", r.stmt), ("value", toJson r.value), ("file", "/".intercalate r.file),
            ("line", r.line), ("end_line", r.endLine), ("axioms", toJson ax),
            ("sorry", ax.contains sorryAxName), ("uses", toJson ((g.uses r.name).mergeSort (· < ·)))]))
          n := n + 1
        IO.eprintln s!"-- {n} declarations"
        return 0
      | ["gate-between", a, b] =>
        match a.toNat?, b.toNat? with
        | some a, some b =>
          if !(st.mainSet.contains a && st.mainSet.contains b) then
            IO.eprint "both changes must have landed\n"; return 1
          let (Ga, _) ← graphOf d (leanSrc (Mochi.Search.fastSource st (st.changeView a)))
          let (Gb, _) ← graphOf d (leanSrc (Mochi.Search.fastSource st (st.changeView b)))
          let pol : LeanFacts.Policy := ⟨[], fun _ => False⟩
          let rep := Forge.gateReport pol (factsOf Ga) (factsOf Gb)
          IO.println s!"pinned statements changed: {rep.pinned}"
          IO.println s!"new axioms: {rep.axioms}"
          IO.println s!"theorems lost: {rep.lost}"
          IO.println s!"gate: {if rep.ok then "pass" else "refuse"}"
          return (if rep.ok then 0 else 1)
        | _, _ => IO.eprint usage; return 1
      | _ => IO.eprint usage; return 1
  | _ => IO.eprint usage; return 1
