import Mochi.BuildCache.Core
import Mochi.Impl.Agent.BuildGraph

/-!
# C15b without a tool run: the import graph from the files' headers

C15b's build-graph reads used Lake's graph, which `tools/lake_imports.py` writes to
`WS/.mochi/imports`; a workspace without the file got none. Agents on other Lake projects
(Cove) do not have that script, and agents forget to run it. So `mochi land` and
`mochi resolve` now build the graph from the files they walk anyway, when the workspace
has no `.mochi/imports` (a file there still wins; one with no edges turns the reads off).

The graph is read the way the build cache reads imports (`BuildCache.importsOf`, in the
TCB since C15a): every token after `import`, a superset of a Lean file's imports as long as
each is written `import M` with whitespace around. A package is a directory with a
`lakefile.lean` or `lakefile.toml`; a `.lean` file belongs to the innermost one and is the
module its path below the package names (Lake's default source layout, as
`lake_imports.py` assumed). Each module imports:

* every workspace file whose module is a token after `import` (in any package: a superset
  of the one Lake picks), and
* its package's `lake-manifest.json` and `lean-toolchain`, which pin everything else.

`headerGraph_cover`: every such file is an edge of the graph `land` parses, so
`land_graph_sound` holds for any Lake graph the header reading over-approximates.
Differential check against Lake: `tools/header_graph_check.sh` (Mochi's `spec/`: every edge
of Lake's graph is in this one).
-/

namespace Mochi.Impl.Agent.HeaderGraph

open Std

def isLakefile (p : List String) : Bool :=
  p.getLast? == some "lakefile.lean" || p.getLast? == some "lakefile.toml"

/-- The packages: directories that hold a lakefile. -/
def pkgRoots (paths : List (List String)) : List (List String) :=
  ((paths.filter isLakefile).map (·.dropLast)).eraseDups

/-- The innermost package holding `p`. -/
def pkgOf (roots : List (List String)) (p : List String) : Option (List String) :=
  (roots.filter fun r => r.isPrefixOf p && r.length < p.length).foldl
    (fun best r => match best with
      | some b => if b.length < r.length then some r else some b
      | none => some r) none

/-- `A/B.lean` below its package ↦ `A.B`; the package's lakefile is no module. -/
def modOf (r p : List String) : Option String :=
  let rel := p.drop r.length
  if rel == ["lakefile.lean"] then none else BuildCache.modOfPath ("/".intercalate rel)

/-- The workspace's modules: (module, package, file). -/
def modules (paths : List (List String)) : List (String × List String × List String) :=
  let roots := pkgRoots paths
  paths.filterMap fun p => (pkgOf roots p).bind fun r => (modOf r p).map fun m => (m, r, p)

/-- Files by module name. -/
def modIndex (mods : List (String × List String × List String)) : HashMap String (List (List String)) :=
  mods.foldl (fun h x => h.insert x.1 (x.2.2 :: h.getD x.1 [])) {}

theorem modIndex_go (mods : List (String × List String × List String)) :
    ∀ (h : HashMap String (List (List String))) (m : String) (q : List String),
      (q ∈ h.getD m [] ∨ ∃ r, (m, r, q) ∈ mods) →
      q ∈ (mods.foldl (fun h x => h.insert x.1 (x.2.2 :: h.getD x.1 [])) h).getD m [] := by
  induction mods with
  | nil => intro h m q hq; simpa using hq
  | cons x xs ih =>
    intro h m q hq
    rw [List.foldl_cons]
    apply ih
    rcases hq with hq | ⟨r, hr⟩
    · left
      rw [HashMap.getD_insert]
      split
      · rename_i he; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_of_mem _ hq
      · exact hq
    · rcases List.mem_cons.mp hr with hx | hx
      · left; subst hx
        rw [HashMap.getD_insert]; simp
      · right; exact ⟨r, hx⟩

theorem mem_modIndex {mods : List (String × List String × List String)} {m : String}
    {r q : List String} (h : (m, r, q) ∈ mods) : q ∈ (modIndex mods).getD m [] :=
  modIndex_go mods {} m q (Or.inr ⟨r, h⟩)

/-- A module's edges: the files of the modules it names after `import`, then its
package's pins that exist. -/
def targets (idx : HashMap String (List (List String))) (present : HashSet (List String))
    (r : List String) (src : String) : List (List String) :=
  let pins := [r ++ ["lake-manifest.json"], r ++ ["lean-toolchain"]].filter present.contains
  ((BuildCache.importsOf src).flatMap fun m => (idx.getD m []).reverse) ++ pins

def okPath (p : List String) : Bool := p.all fun c => !(c.contains '\t' || c.contains '\n')

/-- The graph as `WS/.mochi/imports` writes it: a line per module, its file then its
imports' files, tab-separated. Paths with a tab or a newline are left out. -/
def headerGraph (files : List (List String × Bytes)) : IGraph :=
  let paths := files.map (·.1)
  let mods := modules paths
  let idx := modIndex mods
  let present : HashSet (List String) := HashSet.ofList paths
  mods.filterMap fun (_, r, p) =>
    if !okPath p then none else
    let src := ((files.lookup p).bind fun b => String.fromUTF8? b.toByteArray).getD ""
    some (p, ((targets idx present r src).filter okPath).eraseDups)

/-- `headerGraph` on byte arrays (C31-G5: the client reads files as `ByteArray`):
`headerGraphB_eq`, the same graph. -/
def headerGraphB (files : List (List String × ByteArray)) : IGraph :=
  let paths := files.map (·.1)
  let mods := modules paths
  let idx := modIndex mods
  let present : HashSet (List String) := HashSet.ofList paths
  mods.filterMap fun (_, r, p) =>
    if !okPath p then none else
    let src := ((files.lookup p).bind fun b => String.fromUTF8? b).getD ""
    some (p, ((targets idx present r src).filter okPath).eraseDups)

theorem lookup_map_snd {α β γ} [BEq α] (f : β → γ) (p : α) :
    ∀ (l : List (α × β)), (l.map fun x => (x.1, f x.2)).lookup p = (l.lookup p).map f
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [lookup_map_snd f p l]

theorem toByteArray_data_toList (b : ByteArray) : b.data.toList.toByteArray = b := by
  apply ByteArray.ext; simp [List.data_toByteArray]

theorem headerGraphB_eq (files : List (List String × ByteArray)) :
    headerGraphB files = headerGraph (files.map fun f => (f.1, f.2.data.toList)) := by
  unfold headerGraphB headerGraph
  simp only [List.map_map, Function.comp_def]
  have h : ∀ p : List String, (files.map fun f => (f.1, f.2.data.toList)).lookup p =
      (files.lookup p).map fun b => b.data.toList := fun p => lookup_map_snd (fun b : ByteArray => b.data.toList) p files
  simp only [h, Option.bind_map, Function.comp_def, toByteArray_data_toList]

def render (g : IGraph) : Bytes :=
  (String.join (g.map fun (a, bs) => "\t".intercalate ((a :: bs).map ("/".intercalate ·)) ++ "\n")).toUTF8.toList

/-- **Every import the header names is an edge.** If `p` is a module of the workspace in
package `r`, its source names `m` after `import`, and `q` is a workspace file of module
`m`, then `p` imports `q` in the graph. -/
theorem headerGraph_cover {files : List (List String × Bytes)} {p q : List String} {r : List String}
    {m m' : String} (hp : (m', r, p) ∈ modules (files.map (·.1))) (hokp : okPath p = true)
    (hm : m ∈ BuildCache.importsOf
      (((files.lookup p).bind fun b => String.fromUTF8? b.toByteArray).getD ""))
    (hq : (m, r', q) ∈ modules (files.map (·.1))) (hokq : okPath q = true) :
    Imports (headerGraph files) p q := by
  let src := ((files.lookup p).bind fun b => String.fromUTF8? b.toByteArray).getD ""
  let es := ((targets (modIndex (modules (files.map (·.1)))) (HashSet.ofList (files.map (·.1))) r src).filter
    okPath).eraseDups
  refine ⟨(p, es), List.mem_filterMap.mpr ⟨(m', r, p), hp, ?_⟩, rfl, ?_⟩
  · simp only [hokp, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
  · simp only [es, List.mem_eraseDups, List.mem_filter, targets, List.mem_append, List.mem_flatMap,
      List.mem_reverse]
    exact ⟨Or.inl ⟨m, hm, mem_modIndex hq⟩, hokq⟩

/-! ## Checks -/

private def f (p : String) (s : String) : List String × Bytes := (Cli.splitPath p, s.toUTF8.toList)
private def ws1 : List (List String × Bytes) :=
  [f "spec/lakefile.lean" "import Lake", f "spec/lean-toolchain" "v", f "spec/lake-manifest.json" "{}",
   f "spec/A.lean" "def a := 1", f "spec/B.lean" "import A\ndef b := a",
   f "spec/C/D.lean" "import Lean\nimport B\n-- import A in a comment over-approximates\n",
   f "README.md" "import A", f "other/x.lean" "import A"]
#guard parseGraph (render (headerGraph ws1)) == headerGraph ws1
#guard (headerGraph ws1).map (fun (a, bs) => ("/".intercalate a, bs.map ("/".intercalate ·))) ==
  [("spec/A.lean", ["spec/lake-manifest.json", "spec/lean-toolchain"]),
   ("spec/B.lean", ["spec/A.lean", "spec/lake-manifest.json", "spec/lean-toolchain"]),
   ("spec/C/D.lean", ["spec/B.lean", "spec/A.lean", "spec/lake-manifest.json", "spec/lean-toolchain"])]
-- a nested package's files are its own
#guard (headerGraph (ws1 ++ [f "spec/sub/lakefile.toml" "", f "spec/sub/E.lean" "import A"])).lookup
  (Cli.splitPath "spec/sub/E.lean") == some [Cli.splitPath "spec/A.lean"]
-- no lakefile, no graph
#guard headerGraph [f "A.lean" "", f "B.lean" "import A"] == []

end Mochi.Impl.Agent.HeaderGraph
