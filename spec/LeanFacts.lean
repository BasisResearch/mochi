import Mochi.Facts.Repo
import Mochi.Facts.Land
import Mochi.Shell.LeanFacts
import Mochi.Shell.FactsBase
import Mochi.Shell.Olean

/-!
# `leanfacts`: the elaborated facts of a Mochi store

Mochi is written in Lean, so it runs Lean's elaborator on the repository it
is storing, in its own process, and reads the facts straight off the
`Environment` (`Mochi/Shell/LeanFacts.lean`, `Mochi/Facts/`).

```
leanfacts tree-nodes BUILT PREFIX OUT
leanfacts tree-parts BUILT PREFIX OUT SEED
leanfacts tree-check OLD NEW APPROVALS
leanfacts certify BUILT NAME...
leanfacts sorries BUILT OUT MODULE...
leanfacts DIR export-lean OUT  export the stored Lean sources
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
```

The store is read with the same loader `mochi search` uses
(`Fast.FState.load`), and the files come from C9's source (`Search.fastSource`),
which `facts_twin` proves is the source the log replays to. Everything after
that is the proved core. The two trusted steps are reading the two store
files and the elaborator itself (`docs/TCB.md`).
-/

open Lean Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Facts Mochi.Shell.LeanFacts

/-- Run `act`, and with `LEANFACTS_TIME` set print how long it took and when
it ended (`IO.monoMsNow`): the per-step times a landing's statement check is
measured by (`docs/proof-plan-c17.md`, "Landing speed"). A pure step shows up
as the gap between two lines, because the compiler may compute it before the
action that prints. -/
def timed (label : String) (act : IO α) : IO α := do
  let t0 ← IO.monoMsNow
  let r ← act
  if (← IO.getEnv "LEANFACTS_TIME").isSome then
    let t1 ← IO.monoMsNow
    IO.eprintln s!"leanfacts time: {label}: {t1 - t0} ms (at {t1})"
  return r

/-- Read a file as bytes; an absent file reads as `[]`. Trusted
(`docs/TCB.md`). -/
def readBytes (p : System.FilePath) : IO Bytes := do
  if ← p.pathExists then return (← IO.FS.readBinFile p).toList else return []

def usage : String :=
  "usage: leanfacts tree-nodes BUILT PREFIX OUT | tree-parts BUILT PREFIX OUT SEED | tree-check OLD NEW APPROVALS | \
certify BUILT NAME... | sorries BUILT OUT MODULE... | DIR (export-lean OUT | facts | obligations | defs NAME | \
axioms NAME | deps NAME | dependents NAME | uses NAME | sorries | dump)\n"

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

/-- Load the imported base for a read-only fact query. -/
unsafe def baseFor (dir : System.FilePath) (src : List SrcFile) :
    IO (Raw × Std.HashMap String (String × Option String)) := do
  let (base, hit) ← timed "base" (Mochi.Shell.FactsBase.importedBaseCached (cacheDir dir) src)
  if (← IO.getEnv "LEANFACTS_TIME").isSome then
    IO.eprintln s!"leanfacts time: base {if hit then "read from the base cache" else "projected"}: \
{base.length} constants"
  let ix := Facts.ifaceIx base
  return (base, ix)

/-- Elaborate a repository's Lean files incrementally, reusing the cache from
the last run, and leave the cache for the next. With `LEANFACTS_BUDGET_MB`
set, a pass stops once anonymous memory passes it, leaving the cache for a
rerun (exit 75), so a large repository is extracted by rerunning until 0. -/
unsafe def elabFacts (dir : System.FilePath) (src : List SrcFile) :
    IO (Raw × Nat) := do
  let (base, ix) ← baseFor dir src
  let budget := (← IO.getEnv "LEANFACTS_BUDGET_MB").bind (·.toNat?)
  let over : IO Bool := match budget with
    | some b => do return (← rssAnonMB) > b
    | none => return false
  let keep := ((← IO.getEnv "LEANFACTS_CACHE_VERSIONS").bind (·.toNat?)).getD 4
  let old ← timed "read cache" (readCache dir)
  let (G, cache, n) ← timed "incremental pass" (rawIncr (cacheDir dir) base old src
    (save := fun c => writeCache dir (mergeCache c old keep)) (over := over) (baseIx := some ix))
  timed "write cache" (writeCache dir (mergeCache cache old keep))
  IO.eprintln s!"leanfacts: {n} of {src.length} modules elaborated, {G.length} constants"
  return (G, n)

/-- Elaborate the repository's Lean files and derive the fact graph. -/
unsafe def graphOf (dir : System.FilePath) (src : List SrcFile) :
    IO (Raw × Graph) := do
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

/-- `export-lean OUT`: main's Lean files into OUT, and any other `.lean` file
under OUT (outside `.lake`) removed, so a build there is a build of main's
Lean files (for `nodes-main`). -/
def exportLean (src : List SrcFile) (out : System.FilePath) : IO UInt32 := do
  let have_ ← walkWs out []
  for f in have_ do
    unless src.any (·.1 == f.1) do
      IO.FS.removeFile (f.1.foldl (fun (p : System.FilePath) (s : String) => p / s) out)
  for f in src do
    let p := f.1.foldl (fun (p : System.FilePath) (s : String) => p / s) out
    if let some dir := p.parent then IO.FS.createDirAll dir
    let b := ByteArray.mk f.2.toArray
    if !(← p.pathExists) || (← IO.FS.readBinFile p) != b then IO.FS.writeBinFile p b
  IO.println s!"exported {src.length} Lean files to {out}"
  return 0

/-! ## The statements of a built tree, without a store (C27's rule for Mochi's own `spec/`)

Kiran's rule for C27: no existing theorem statement or spec definition of `spec/Mochi` changes,
weakens or is deleted. `tree-nodes` reads a Lake build of `spec/` (main's, or a workspace's) and
`tree-check` compares two: every written theorem of the old tree, and every written definition of
`Mochi/Spec`, is pinned; a `spec/pinned` file's `approve NAME` lines are the approved exceptions.
The environment is the toolchain alone (the tree has no Lake packages), which `leanfacts` pins:
an `.olean` of another Lean does not load. -/

def kindTag : Facts.Kind → String
  | .ax => "axiom" | .thm => "theorem" | .defn => "def" | .other => "other"

/-- `lake build --no-build MODULES`: Lake's verdict that these modules are built and current. -/
def freshModules (pkg : System.FilePath) (mods : List String) : IO Bool := do
  let out ← IO.Process.output { cmd := "lake", args := #["build", "--no-build"] ++ mods.toArray, cwd := pkg }
  return out.exitCode == 0

/-- Reuse only kernel data from an explicitly primed, immutable build.
Check all three olean levels. A hit never reuses a comparison verdict. -/
private def sameParts (old new : System.FilePath) (mod : List String) : IO Bool := do
  for suffix in [".olean", ".olean.server", ".olean.private"] do
    let file := fun d => System.FilePath.mk ((Mochi.Shell.Olean.oleanBase d mod).toString ++ suffix)
    let a := file old
    let b := file new
    if !(← b.pathExists) then
      if suffix == ".olean" || (← a.pathExists) then return false
    else if !(← a.pathExists) then return false
    else if (← IO.FS.readBinFile a) != (← IO.FS.readBinFile b) then
      return false
  return true

private def writtenLines (rows : List (Facts.Kind × String × List String)) : String :=
  String.join <| rows.map fun d => s!"{kindTag d.1}\t{d.2.1}\t{"/".intercalate d.2.2}\n"

/-- `tree-nodes BUILT PREFIX OUT`: the nodes of BUILT's modules under PREFIX (`Mochi`: the files
`Mochi.lean` and `Mochi/**`), to OUT, and their written declarations (kind, name, file) to OUT.decls. -/
unsafe def treeNodes (built : System.FilePath) (pre : String) (out : System.FilePath) (seed : Option String := none) : IO UInt32 := do
  let src := (← walkWs built []).filter fun f => f.1.head? == some pre || f.1 == [pre ++ ".lean"]
  if src.isEmpty then IO.eprintln s!"leanfacts: no {pre} modules in {built}"; return 4
  if ← (built / ".lake" / "packages").pathExists then
    IO.eprintln "leanfacts: the tree has Lake packages; tree-nodes keys the environment by the toolchain alone"; return 4
  if !(← freshModules built (src.map fun f => ".".intercalate (Facts.modName f.1))) then
    IO.eprintln s!"leanfacts: the build in {built} is not current (lake build --no-build)"; return 4
  let key := s!"lean {Lean.versionString} {Lean.githash}"
  let mut E : Facts.Fp.Nodes := {}
  let mut ds := ""
  let mut reused := 0
  for f in src do
    let name := "/".intercalate f.1
    let part := fun (d : System.FilePath) => d / "parts" / name
    let cached ← match seed with
      | some path => do
        let dir := System.FilePath.mk path
        if path != "-" && (← sameParts (dir / "spec") built f.1) then
          pure (some dir)
        else pure none
      | none => pure none
    let (nodes,decls) ← if let some dir := cached then do
        let some (label,k,nodes) ← Mochi.Shell.Olean.readNodes (part dir) | throw (IO.userError "invalid shard")
        unless label == name && k == key do throw (IO.userError "wrong shard")
        pure (nodes, ← IO.FS.readFile ((part dir).toString ++ ".decls"))
      else do
        let some nodes ← Mochi.Shell.Olean.repoNodes built [f] | throw (IO.userError "missing module")
        let some written ← Mochi.Shell.Olean.repoWritten built [f] | throw (IO.userError "missing declarations")
        let lines := writtenLines written
        if seed == some "-" then
          let dst := part (out.parent.getD ".")
          Mochi.Shell.Olean.writeNodes dst name key nodes
          IO.FS.writeFile (dst.toString ++ ".decls") lines
        pure (nodes, lines)
    if cached.isSome then reused := reused + 1
    for (n,v) in nodes do E := E.insertIfNew n v
    ds := ds ++ decls
  Mochi.Shell.Olean.writeNodes out "tree" key E
  IO.FS.writeFile (out.toString ++ ".decls") ds
  IO.eprintln s!"tree-parts reused {reused}/{src.length} modules"
  return 0

/-- `sorries BUILT OUT MODULE...`: which declarations of these built modules depend on `sorryAx`,
as JSON: the files looked at, and each such declaration. The forge counts from this. -/
unsafe def sorriesMain (built : System.FilePath) (out : System.FilePath) (mods : List String) : IO UInt32 := do
  let src := (← walkWs built []).filter fun f => mods.contains (".".intercalate (Facts.modName f.1))
  if src.length != mods.eraseDups.length then
    IO.eprintln "leanfacts: a module has no source file here"; return 4
  if !(← freshModules built mods) then
    IO.eprintln s!"leanfacts: the build in {built} is not current (lake build --no-build)"; return 4
  let some rows ← Mochi.Shell.Olean.repoSorries built src | do
    IO.eprintln s!"leanfacts: a module of {built} has no .olean"; return 4
  let path (p : List String) : Json := "/".intercalate p
  IO.FS.writeFile out <| Json.compress <| Json.mkObj
    [("files", .arr (src.map fun f => path f.1).toArray),
     ("sorries", .arr (rows.map fun (f, l, k, n) => Json.mkObj
       [("path", path f), ("line", l), ("kind", kindTag k), ("name", n)]).toArray)]
  IO.println s!"wrote {out}: {src.length} files, {rows.length} declarations depend on sorryAx"
  return 0

/-! ## POLICY-A: a meaning change certified by a proved equality to the stock definition

Kiran's decision of 2026-12-23 (POLICY-A.md): a `meaning_changed` entry is acceptable when the
tree keeps the baseline definition under a stable name and proves the new one equal to it. The
shape cannot be checked from `tree-nodes` output -- `FNode.stmt` is `hexStr (exprHash e)`, a hash,
and `tree-check` never sees a tree -- so this loads the real environment and matches on the `Expr`,
and takes the axioms from `Lean.collectAxioms` rather than from our own closure. -/

/-- The least monad `Lean.collectAxioms` needs, with the instance it wants (as `FactsCheck`). -/
abbrev CertM := StateM Environment

instance : MonadEnv CertM where
  getEnv := get
  modifyEnv f := modify f

/-- The axioms a certified equality may use. Anything else -- `sorryAx`, `native_decide`'s
`Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`, or a new axiom of the tree's own --
makes the certificate worthless, which is the point of checking at all. -/
def certAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `e` is `nm` applied to exactly the `k` bound variables, in order: the outermost binder is
`.bvar (k-1)` and the innermost `.bvar 0`. `k = 0` asks for the bare constant. -/
def appliedToBinders (nm : Name) (k : Nat) (e : Expr) : Bool := Id.run do
  let args := e.getAppArgs
  unless args.size == k do return false
  match e.getAppFn with
  | .const n _ =>
    unless n == nm do return false
    for i in [0:k] do
      unless args[i]! == Expr.bvar (k - 1 - i) do return false
    return true
  | _ => return false

/-- Does this type say `nm` equals `stock`? Every form the lead accepts (2026-12-23):

* the plain `@Eq T nm stock`,
* the pointwise `∀ args, nm args = stock args` over ALL arguments, explicit and implicit,
  which `funext` turns into the plain form using only standard axioms, and
* EITHER ORIENTATION of both, since `Eq.symm` gives the same guarantee and an agent should not
  trip on which side it wrote the stock definition.

The binders are counted and each side must be the constant applied to exactly those binders in
order, so a theorem that quantifies and then states something weaker -- a partial application
(`f 0 = f_stock 0`), the arguments permuted, one side applied to something else -- does not pass.
That is the case a "mentions both constants" test would wave through, and the reason this is
matched on the `Expr` here rather than on `tree-nodes` output. -/
partial def certifiesEq (nm stock : Name) : Expr → Nat → Bool
  | .forallE _ _ body _, k => certifiesEq nm stock body (k + 1)
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs, k =>
      (appliedToBinders nm k lhs && appliedToBinders stock k rhs)
      || (appliedToBinders stock k lhs && appliedToBinders nm k rhs)
  | _, _ => false

/-! ### Equalities that assume a well formed store

Kiran, 2026-12-28, "conditional certify". An implementation that reads an
INDEX -- the writers of a key, a change's ancestors, a position on `main` --
is equal to the one that scans the store only when the index agrees with the
store it indexes. `Rd` is an interface, so for an `Rd` whose `writers`
disagrees with its own `storeOrder` the two genuinely differ, and the
unconditional equality `certifiesEq` asks for is not merely unproved but
false. The equality that holds carries `R.Agrees st` and `st.Inv`.

So a hypothesis is admitted when its type's head is one of a FIXED allowlist
of well-formedness propositions, and nothing else. Everything the old check
guarded still holds: the equation must still be the constant applied to
exactly the remaining binders, in order, so a partial application, permuted
arguments, or one side applied to something else still fails, and the axiom
restriction is untouched. What is NOT covered, and what `meaning_unguarded`
below is for, is a theorem that does not itself assume these invariants: its
meaning is certified only for well formed stores. -/

/-- The well-formedness hypotheses a certified equality may assume. -/
def storeInvNames : List Name :=
  [`Mochi.Foot.Rd.Agrees, `Mochi.Impl.Fast.FState.Inv, `Mochi.Foot.CacheShape]

/-- Is this binder's type one of the allowed well-formedness propositions? -/
def allowedHyp (allow : List Name) (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const n _ => allow.contains n
  | _ => false

/-- `e` is `nm` applied to exactly the de Bruijn indices `idxs`, in order. Every
argument must be a bound variable, which is what keeps a partial application to a
VALUE (`f 0 = f_stock 0`) out: that states equality at one point. Applying to
fewer binders than the arity is harmless by contrast, because the arguments are
all universally quantified. -/
def appliedToBvars (nm : Name) (idxs : List Nat) (e : Expr) : Bool := Id.run do
  let args := e.getAppArgs
  unless args.size == idxs.length do return false
  match e.getAppFn with
  | .const n _ =>
    unless n == nm do return false
    for i in [0:idxs.length] do
      unless args[i]! == Expr.bvar idxs[i]! do return false
    return true
  | _ => return false

/-- The bound variables occurring free in `e`, as de Bruijn indices relative to
the binder depth `e` sits at. -/
partial def looseBvars (e : Expr) (depth : Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match e with
  | .bvar i => if i ≥ depth then acc.insert (i - depth) else acc
  | .app f a => looseBvars a depth (looseBvars f depth acc)
  | .lam _ t b _ => looseBvars b (depth + 1) (looseBvars t depth acc)
  | .forallE _ t b _ => looseBvars b (depth + 1) (looseBvars t depth acc)
  | .letE _ t v b _ => looseBvars b (depth + 1) (looseBvars v depth (looseBvars t depth acc))
  | .mdata _ b => looseBvars b depth acc
  | .proj _ _ b => looseBvars b depth acc
  | _ => acc

/-- Like `certifiesEq`, but binders whose type is one of `allow` are admitted as
hypotheses: the equation is the constant applied to the remaining binders.

Kiran, 2026-12-28, "conditional certify". Three things still have to hold, and
each of them is a case this would otherwise wave through:

* the arguments must be bound variables in binder order and the SAME list on
  both sides, so a partial application to a value and permuted arguments are
  refused exactly as before;
* a binder the constant is not applied to must be either one of the allowed
  propositions or something one of them MENTIONS -- `st` in `R.Agrees st` is a
  parameter of the hypothesis, not a free rider. Without this a vacuous
  `∀ (h : False), f = f_stock` would certify anything;
* the axioms are checked by the caller exactly as before.

With `allow = []` every binder must be an argument, which is `certifiesEq`. -/
partial def certifiesEqUnder (allow : List Name) (nm stock : Name) (ty : Expr) : Bool :=
  let rec peel (e : Expr) (tys : List Expr) : Bool :=
    match e with
    | .forallE _ bty body _ => peel body (tys ++ [bty])
    | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
      let k := tys.length
      -- The i-th binder (outermost = 0) is `bvar (k - 1 - i)` inside the body.
      let idxOf (i : Nat) : Nat := k - 1 - i
      let hypIdx : List Nat := tys.zipIdx.filterMap fun (t, i) =>
        if allowedHyp allow t then some (idxOf i) else none
      -- What the admitted hypotheses mention, as indices at the body's depth.
      let mentioned : Std.HashSet Nat := tys.zipIdx.foldl (fun acc (t, i) =>
        if allowedHyp allow t then
          (looseBvars t 0 {}).fold (fun acc j =>
            -- `j` is relative to the binder's own position: depth `i`.
            if j < i then acc.insert (idxOf (i - 1 - j)) else acc) acc
        else acc) {}
      let ok : Std.HashSet Nat := hypIdx.foldl (fun s x => s.insert x) mentioned
      let shape (args : List Nat) : Bool :=
        -- strictly decreasing: the binders in the order they were written
        let decreasing := (args.zip (args.drop 1)).all fun (a, b) => a > b
        decreasing && (List.range k).all fun i =>
          args.contains (idxOf i) || ok.contains (idxOf i)
      let tryWith (args : List Nat) : Bool :=
        shape args &&
          ((appliedToBvars nm args lhs && appliedToBvars stock args rhs)
           || (appliedToBvars stock args lhs && appliedToBvars nm args rhs))
      -- The candidate argument list is read off whichever side is the constant.
      let argsOf (e : Expr) : Option (List Nat) :=
        match e.getAppFn with
        | .const n _ =>
          if n == nm || n == stock then
            e.getAppArgs.toList.mapM fun a => match a with | .bvar i => some i | _ => none
          else none
        | _ => none
      match argsOf lhs with
      | some args => tryWith args
      | none => false
    | _ => false
  peel ty []

/-- The module a declaration is written in, by the namespace convention this tree follows:
`Mochi.Foot.EverydayIndexed.plan` is written in `Mochi/Foot/EverydayIndexed.lean`. Tries the
longest prefix first, so a declaration in `Mochi/Foot/Check/P1.lean` is not mistaken for one in
`Mochi/Foot/Check.lean`. Returns the file's path components, to be matched against `src`.

Deliberately NOT read from the oleans: `Olean.repoWritten` would give the exact answer but needs
every module's olean to exist, which is the very thing this avoids requiring. -/
def declModule (src : List SrcFile) (nm : String) : Option (List String) := Id.run do
  let parts := nm.splitOn "."
  -- drop the declaration's own last component first, then widen
  let mut k := parts.length - 1
  while k > 0 do
    let cand := (parts.take k).dropLast ++ [(parts.take k).getLast! ++ ".lean"]
    if src.any (fun f => f.1 == cand) then return some cand
    k := k - 1
  return none

/-- `certify BUILT NAME...`: for every NAME, the stock definition `NAME_stock` and a theorem of
BUILT proving them equal, with its axioms. JSON on stdout; exit 0 only when every NAME is
certified, 3 when one is not, 4 when the tree cannot be read. -/
unsafe def certify (built : System.FilePath) (names : List String) : IO UInt32 := do
  let src := (← walkWs built []).filter fun f => f.1.head? == some "Mochi" || f.1 == ["Mochi.lean"]
  if src.isEmpty then IO.eprintln s!"leanfacts: no Mochi modules in {built}"; return 4
  -- The tree's toolchain has to be the one running, or `importModules` dies on the first
  -- `Init.olean` with "incompatible header" and says nothing about why. elan picks the
  -- toolchain from the WORKING DIRECTORY, so running this from the repo root instead of the
  -- tree selects the default one. Name the mismatch rather than let the reader puzzle it out.
  let tc := built / "lean-toolchain"
  if ← tc.pathExists then
    let want := (← IO.FS.readFile tc).trim
    -- Compare the tree's toolchain against the SYSROOT IN USE, not against
    -- `Lean.versionString`: that is leanfacts' own compile-time version, which always matches
    -- a tree it was built in, so comparing it detects nothing. elan picks the toolchain from
    -- the WORKING DIRECTORY, so the mismatch to catch is "this binary is reading oleans from
    -- another toolchain's lib", which otherwise surfaces only as "Init.olean, incompatible
    -- header" and names neither the tree nor the toolchain.
    let root := (← sysroot).toString
    let ver := (want.splitOn ":").getLast!
    unless ver.isEmpty || (root.splitOn ver).length > 1 do
      IO.eprintln s!"leanfacts: {built} asks for {want} but leanfacts is running against the sysroot {root}; run it from {built} so elan selects the tree's toolchain"
      return 4
  -- Import ONLY the modules that declare the requested names: `importModules` pulls their
  -- transitive imports, which is enough to see each `_stock` twin and the theorem stating the
  -- equality (both live beside the definition). Importing the whole tree CANNOT work -- many
  -- modules declare `main` (Mochi/Foot/Check/P1, P2, P3, P5, P6, Mochi/Disk/Reads,
  -- ...) and the second one in fails with "environment already contains 'main'". Scoping the
  -- import also means only these modules have to be built, instead of all 1,086.
  let mut want : List SrcFile := []
  let mut missing : List String := []
  for raw in names do
    match declModule src raw with
    | some path =>
      unless want.any (fun f => f.1 == path) do
        match src.find? (fun f => f.1 == path) with
        | some f => want := want ++ [f]
        | none => pure ()
    | none => missing := missing ++ [raw]
  unless missing.isEmpty do
    IO.eprintln s!"leanfacts: no module of {built} is named by {missing}; a name must be written in the module its namespace names (Mochi.Foot.X.y in Mochi/Foot/X.lean)"
    return 4
  if want.isEmpty then IO.eprintln "leanfacts: certify needs at least one name"; return 4
  if !(← freshModules built (want.map fun f => ".".intercalate (Facts.modName f.1))) then
    IO.eprintln s!"leanfacts: the build in {built} is not current for {want.map fun f => ".".intercalate (Facts.modName f.1)} (lake build --no-build)"; return 4
  -- `importModules` resolves by search path, unlike the olean readers `tree-nodes` uses,
  -- so the tree's own library has to be on it or every module is "unknown module prefix".
  let lib := built / ".lake" / "build" / "lib" / "lean"
  let sp ← Lean.searchPathRef.get
  unless sp.contains lib do Lean.searchPathRef.set (lib :: sp)
  enableInitializersExecution
  let mods := (want.toArray.map fun f =>
    ({ module := (Facts.modName f.1).foldl (fun a p => Name.mkStr a p) Name.anonymous } : Import))
  let env ← importModules mods {} (loadExts := true)
  let thms := env.constants.map₁.fold (fun acc n ci =>
    match ci with | .thmInfo _ => acc.push (n, ci.type) | _ => acc) (#[] : Array (Name × Expr))
  let mut certified : List Json := []
  let mut uncertified : List Json := []
  for raw in names do
    let nm := raw.splitOn "." |>.foldl (fun a p => Name.mkStr a p) Name.anonymous
    let stock := Name.mkStr nm.getPrefix ((nm.getString!) ++ "_stock")
    -- A name whose module was matched only by a shorter prefix (`Mochi.lean` catches any
    -- `Mochi.*`) is not actually declared there. Say that, rather than blame a missing stock.
    if !(env.constants.contains nm) then
      uncertified := uncertified ++ [Json.mkObj [("name", raw),
        ("reason", s!"no declaration {nameStr nm} in the modules imported for it; check the \
name, or that it is written in the module its namespace names")]]
      continue
    if !(env.constants.contains stock) then
      uncertified := uncertified ++ [Json.mkObj [("name", raw),
        ("reason", s!"no stock definition {nameStr stock}: POLICY-A needs the baseline kept \
in the tree under that name so the equality is checkable")]]
      continue
    match thms.find? (fun (_, ty) => certifiesEqUnder storeInvNames nm stock ty) with
    | none =>
      uncertified := uncertified ++ [Json.mkObj [("name", raw),
        ("reason", s!"no theorem of this tree states {nameStr nm} = {nameStr stock}, either \
plainly or pointwise over all its arguments")]]
    | some (thm, _) =>
      let ax := ((Lean.collectAxioms (m := CertM) thm).run' env).toList
      let bad := ax.filter fun a => !certAxioms.contains a
      if bad.isEmpty then
        certified := certified ++ [Json.mkObj [("name", raw), ("stock", nameStr stock),
          ("theorem", nameStr thm), ("axioms", toJson (ax.map nameStr))]]
      else
        uncertified := uncertified ++ [Json.mkObj [("name", raw),
          ("theorem", nameStr thm),
          ("reason", s!"{nameStr thm} proves it but uses {bad.map nameStr}, which POLICY-A \
does not allow (no sorry, no new axioms, no native_decide)")]]
  IO.println (Json.pretty (Json.mkObj [("format", (1 : Nat)),
    ("certified", Json.arr certified.toArray), ("uncertified", Json.arr uncertified.toArray)]))
  return (if uncertified.isEmpty then 0 else 3)

/-! ## POLICY-A by cause: which changed definitions moved a theorem's meaning

Kiran, 2026-12-28, "certify by cause". `meaning_changed` names THEOREMS, and a
theorem has no `_stock` twin, so asking `certify` about one can never succeed.
What can be justified is the DEFINITION whose change moved it. These compute,
for each flagged theorem, the changed constants it reaches, so the gate can ask
for a proved equality once per definition instead of once per theorem.

Reachability is taken in the OLD environment, which is where `Fp.flagged` grows
its closure (`fix Eo _ (changedSet Eo En)`). Two consequences worth naming: a
constant the new tree ADDS is never a cause, because nothing old mentions it;
and a constant the new tree DELETES is one, which is right -- a theorem whose
meaning moved because something it mentions is gone has no proved equality to
be justified by, and must stay uncertified. -/

/-- Who mentions whom, inverted: `rev[d]` is every constant whose node lists `d`. -/
def revEdges (E : Facts.Fp.Nodes) : Std.HashMap String (List String) :=
  E.toList.foldl (fun m (a, nd) =>
    nd.deps.foldl (fun m d => m.insert d (a :: m.getD d [])) m) {}

/-- Every constant that reaches `start` through `rev`, `start` included. Fuelled
by the node count because the mention graph may be cyclic (mutual definitions). -/
partial def reaches (rev : Std.HashMap String (List String)) (fuel : Nat) (start : String) :
    Std.HashSet String :=
  let rec go (fuel : Nat) (seen : Std.HashSet String) (todo : List String) : Std.HashSet String :=
    match fuel, todo with
    | 0, _ => seen
    | _, [] => seen
    | k + 1, a :: rest =>
      if seen.contains a then go k seen rest
      else go k (seen.insert a) (rev.getD a [] ++ rest)
  go fuel {} [start]

/-- Constants that establish a well formed store without naming the invariant:
a state the loader returned is invariant, and most of the tree says so that way
rather than by carrying `st.Inv`. Counted as guarded for the disclosure below,
and named here so the reader can see what is being counted. -/
def storeLoaderNames : List Name :=
  [`Mochi.Impl.Fast.FState.load, `Mochi.Impl.Fast.FState.loadB]

/-- The flagged theorems that assume nothing about the store being well formed,
even transitively.

Kiran asked for this directly, and it is the honest price of "conditional
certify": where the equality behind a meaning change holds only for a well
formed store, a theorem that assumes no such thing has had its meaning
certified only on that assumption, and for a malformed store -- an `Rd` whose
index disagrees with its own `storeOrder` -- nothing here says its meaning is
unchanged.

Membership is TRANSITIVE on purpose. A first cut asked only whether the
statement mentions one of the names, and over-counted badly: `planLandF_onState`
assumes `FState.loadB o l = .ok st`, which establishes the invariant without
naming it, and `reads_part` is `PartSound2 ...`, a bundled predicate carrying
`Rd.Agrees` and `st.Inv` inside it. Both are guarded in substance. So a theorem
counts as guarded when any constant its statement reaches mentions one of the
invariants, or when it reaches a loader whose result is a well formed state. -/
def meaningUnguarded (Eo : Facts.Fp.Nodes) (allow loaders : List Name)
    (flagged : List String) : List String :=
  let rev := revEdges Eo
  let fuel := Eo.size + 1
  let guarded : Std.HashSet String :=
    (allow ++ loaders).foldl (fun s n =>
      (reaches rev fuel (nameStr n)).fold (fun s x => s.insert x) s) {}
  flagged.filter fun t => !guarded.contains t

/-- For each flagged theorem, the changed constants of OLD its node reaches. A
theorem with an empty list is one whose cause this could not attribute; the gate
must refuse it rather than wave it through. -/
def meaningCauses (Eo En : Facts.Fp.Nodes) (flagged : List String) :
    List (String × List String) :=
  let changed := (Facts.Fp.changedSet Eo En).toList.filter fun n => (Eo[n]?).isSome
  let rev := revEdges Eo
  let fuel := Eo.size + 1
  let fl : Std.HashSet String := Std.HashSet.ofList flagged
  -- One reverse walk per changed definition, not per theorem: the changed set is
  -- small (single digits in practice) and the flagged list is in the hundreds.
  let hits : List (String × List String) := changed.map fun d =>
    (d, ((reaches rev fuel d).toList.filter fl.contains))
  flagged.map fun t => (t, (hits.filterMap fun (d, ts) => if ts.contains t then some d else none))

/-! ### An approved meaning change, pinned to the exact move

Kiran, 2026-12-30: "let's make my approval part of the code". Certification asks for a proved
equality to a `_stock` twin, which can only exist where the new definition really is the old
one. A DELIBERATE behaviour change has no such equality -- after C31-R-modes-fold
`Mochi.Impl.Cli.Built.snapshot` admits a landing that sets modes, which the old constructor
could not, and the equation cannot even be STATED because the two have different types -- so it
can be justified only by a recorded decision.

`approve-meaning NAME FINGERPRINT` is that decision, and the fingerprint pins it to NAME's NEW
node, so it approves THIS move and stays red on the next one.

It lives in `pinned`, which travels with the tree, and that is the point. An approval recorded
as a baseline POINTER -- a `green.json` advanced to the approving change -- is honoured only by
checks that happen to pick that baseline; a join against an earlier common ancestor re-derives
the same meaning changes and refuses. Recording it in the tree means every comparison whose new
side contains the change also contains its approval.

The fingerprint is a hash of the whole node (kind, universe parameters, type, body, mentions),
so any further edit to the constant needs its own line. A definition the new tree no longer has
has no node to hash. Its line says `approve-meaning NAME deleted`, which approves the deletion
and nothing else: if the name comes back, it needs a fingerprint. Like every other hash here it is keyed
to the toolchain, which `tree-check` already refuses to compare across. -/

/-- A constant's node, as one string: changing any part of it is a different move. -/
def nodeFingerprint (nd : Facts.Fp.FNode) : String :=
  let canon := kindTag nd.kind ++ "|" ++ "/".intercalate nd.levels ++ "|" ++ nd.stmt ++ "|" ++
    nd.body.getD "-" ++ "|" ++ "/".intercalate nd.deps
  String.mk (Nat.toDigits 16 (hash canon).toNat)

/-- The `approve-meaning NAME FINGERPRINT` lines of an approvals file. Deliberately parsed
here rather than in `PolicyFile`: `parsePolicy` is a pinned definition of `spec/Mochi`, and a
gate change should not itself move a statement. -/
def parseApprovedMeaning (b : Bytes) : List (String × String) :=
  (Mochi.Impl.splitLines b).filterMap fun line =>
    match (Search.words line).map Search.decode with
    | ["approve-meaning", n, fp] => some (n, fp)
    | _ => none

/-- `tree-check OLD NEW APPROVALS`: what changed between two `tree-nodes` outputs, as JSON:
`statements_changed`, written theorems of OLD whose statement (type, universe parameters) differs
or which are gone; `spec_defs_changed`, written definitions under `Mochi/Spec` of OLD whose node
differs or which are gone; `meaning_changed`, theorems of OLD whose statement is the same but whose
fingerprint changed through a definition they mention (`Fp.flagged`; information: an
implementation refined under a proved equality shows here), with `meaning_causes` giving the
changed definitions behind each of them; and the theorems NEW adds. Approved
names (APPROVALS' `approve NAME` lines) are reported apart. Exit 0 when the first two are empty
but for approvals, 3 otherwise, 4 when it cannot compare. -/
def treeCheck (old new : System.FilePath) (appr : System.FilePath) : IO UInt32 := do
  let some (_, kOld, Eo) ← Mochi.Shell.Olean.readNodes old | do IO.eprintln s!"leanfacts: no nodes in {old}"; return 4
  let some (_, kNew, En) ← Mochi.Shell.Olean.readNodes new | do IO.eprintln s!"leanfacts: no nodes in {new}"; return 4
  if kOld != kNew then IO.eprintln s!"leanfacts: different environments ({kOld}; {kNew})"; return 4
  let decls (p : System.FilePath) : IO (List (String × String × String)) := do
    let t ← IO.FS.readFile (p.toString ++ ".decls")
    return (t.splitOn "\n").filterMap fun l => match l.splitOn "\t" with
      | [k, n, f] => some (k, n, f) | _ => none
  let dOld ← decls old
  let dNew ← decls new
  let pins := (← IO.FS.readBinFile appr).toList
  let approved := (parsePolicy pins).approved
  let approvedMeaning := parseApprovedMeaning pins
  let thms := (dOld.filter (·.1 == "theorem")).map (·.2.1)
  let stmtChanged := thms.filter fun n => match Eo[n]?, En[n]? with
    | some a, some b => a.stmt != b.stmt || a.levels != b.levels
    | _, none => true
    | none, _ => false
  let specDefs := (dOld.filter fun (k, _, f) => k != "theorem" && k != "axiom" && f.startsWith "Mochi/Spec/").map (·.2.1)
  let specChanged := specDefs.filter fun n => Eo[n]? != En[n]?
  let (fl, exact) := Facts.Fp.flagged Eo En thms
  let meaningAll := fl.filter fun n => !stmtChanged.contains n
  let causes := meaningCauses Eo En meaningAll
  -- A cause is approved when a line names it AND carries the fingerprint of its new node, so
  -- the approval does not carry to a later, different change of the same constant.
  let causeOk : String → Bool := fun d => match En[d]? with
    | some nd => approvedMeaning.any fun (n, fp) => n == d && fp == nodeFingerprint nd
    | none => approvedMeaning.any fun (n, fp) => n == d && fp == "deleted"
  -- A theorem is approved when EVERY cause behind it is, and when it has at least one: an
  -- unattributed theorem stays refused, exactly as certification refuses it. Silence is not
  -- an approval any more than it is a certificate.
  let meaningApproved := causes.filterMap fun (t, ds) =>
    if !ds.isEmpty && ds.all causeOk then some t else none
  let meaning := meaningAll.filter fun n => !meaningApproved.contains n
  let oldNames := dOld.map (·.2.1)
  let added := (dNew.filter fun (k, n, _) => k == "theorem" && !oldNames.contains n).map (·.2.1)
  let bad := (stmtChanged ++ specChanged).filter fun n => !approved.contains n
  IO.println (Json.pretty (Json.mkObj [("ok", bad.isEmpty), ("theorems", thms.length),
    ("spec_defs", specDefs.length), ("statements_changed", toJson (stmtChanged.filter (!approved.contains ·))),
    ("spec_defs_changed", toJson (specChanged.filter (!approved.contains ·))),
    ("approved_changed", toJson ((stmtChanged ++ specChanged).filter approved.contains)),
    ("meaning_changed", toJson meaning), ("meaning_exact", exact),
    -- POLICY-A by cause (Kiran 2026-12-28): the changed DEFINITIONS behind each
    -- flagged theorem, so the gate can ask for one proved equality per
    -- definition instead of one per theorem, which cannot exist.
    ("meaning_causes", Json.mkObj (((causes.filter fun (t, _) => meaning.contains t)).map
      fun (t, ds) => (t, toJson ds))),
    -- Kiran 2026-12-30: an approved meaning change, pinned to this move by fingerprint.
    -- Reported, never silent, and the fingerprints are published so the line can be written.
    ("meaning_approved", toJson meaningApproved),
    ("meaning_cause_fingerprints", Json.mkObj
      (((causes.flatMap (·.2)).eraseDups).map fun d =>
        (d, Json.str ((En[d]?.map nodeFingerprint).getD "deleted")))),
    -- Kiran 2026-12-28, conditional certify: which of these are certified only
    -- for a well formed store, because they do not assume one themselves.
    ("meaning_unguarded", toJson (meaningUnguarded Eo storeInvNames storeLoaderNames meaning)),
    ("theorems_added", toJson added)]))
  return (if bad.isEmpty then 0 else 3)

unsafe def main (args : List String) : IO UInt32 := do
  try main' args catch e =>
    IO.eprintln (toString e)
    return (if (toString e).startsWith "leanfacts: memory budget" then 75 else 1)
where main' (args : List String) : IO UInt32 := do
  timed "start" (pure ())
  enableInitializersExecution
  initSearchPath (← sysroot)
  match args with
  | ["tree-parts", built, pre, out, seed] => treeNodes built pre out (some seed)
  | ["tree-nodes", built, pre, out] => treeNodes built pre out
  | "sorries" :: built :: out :: m :: ms => sorriesMain built out (m :: ms)
  | ["tree-check", old, new, appr] => treeCheck old new appr
  | "certify" :: built :: names => certify built names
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
      | ["export-lean", out] => exportLean src out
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
      | _ => IO.eprint usage; return 1
  | _ => IO.eprint usage; return 1
