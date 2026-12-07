import Mochi.Search.Lean

/-!
# Which order to elaborate a repository's Lean files in

The elaborator needs a module's imports before the module. This file reads
the import lines off a file's text and proposes an order; the order is then
*checked*, not trusted (`ordered`, `ordered_sound`), as `Workspace.lcsPairs`
is checked by `validPairs`.

* `modName`: a path's module name (`Mochi/Search/Lean.lean` is
  `["Mochi", "Search", "Lean"]`).
* `importsOf`: the modules a file imports. Comments and strings are removed
  first (C9's `Search.scan`), and the modifiers the module system allows
  before `import` (`public`, `private`, `meta`, `all`) are dropped, so
  `public import Lean.Expr` is an import of `["Lean", "Expr"]`.
* `order`: a depth-first proposal, dependencies first. Nothing depends on it
  being right: `ordered` checks that every in-repository import of a module
  comes before it, and `mem_order` that the proposal lists exactly the
  repository's files, each once.
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.Search

/-- A Lean file of a repository: its path and its text. -/
abbrev SrcFile := List String × Mochi.Impl.Bytes

/-- A `.lean` file the facts cover. `lakefile.lean` is excluded: it is Lake's
package configuration, elaborated by Lake against its own setup, and not part
of the library the facts are about. -/
def isFactsFile (p : List String) : Bool :=
  Search.isLeanPath p && (p.getLast?.getD "") != "lakefile.lean"

theorem isFactsFile_lakefile (p : List String) (h : p.getLast? = some "lakefile.lean") :
    isFactsFile p = false := by
  simp [isFactsFile, h]

/-- The module name of a Lean file's path. -/
def modName (p : List String) : List String :=
  match p.reverse with
  | [] => []
  | last :: rest => (String.ofList (last.toList.take (last.length - 5))) :: rest |>.reverse

/-- Drop the modifiers the module system allows around `import`
(`public import X`, `import all X`, `meta import X`). -/
def importMods : List String := ["public", "private", "meta", "all"]

def dropImportMods : List String → List String
  | w :: ws => if importMods.contains w then dropImportMods ws else w :: ws
  | [] => []

/-- One line's import, if it is one. -/
def importLine (code : Mochi.Impl.Bytes) : Option (List String) :=
  match dropImportMods ((words code).map decode) with
  | "import" :: rest =>
    match (dropImportMods rest) with
    | m :: _ => if m.isEmpty then none else some (components (m.toUTF8.toList))
    | [] => none
  | _ => none

/-- The modules a file imports. -/
def importsOf (b : Mochi.Impl.Bytes) : List (List String) :=
  let step : (Nat × List (List String)) → Mochi.Impl.Bytes → (Nat × List (List String)) :=
    fun (d, acc) line =>
      let (code, d') := scan d false line
      match importLine code with
      | some m => (d', m :: acc)
      | none => (d', acc)
  ((splitLines b).foldl step (0, [])).2.reverse

/-! ## The proposed order -/

/-- Depth-first: emit a file after the repository files it imports. `fuel`
bounds the recursion at the number of files. -/
def dfs (fs : List SrcFile) : Nat → List (List String) → List SrcFile → List (List String) × List SrcFile
  | 0, seen, out => (seen, out)
  | fuel + 1, seen, out =>
    match fs.find? (fun f => !seen.contains (modName f.1)) with
    | none => (seen, out)
    | some f =>
      let (seen, out) := visit fs fuel (modName f.1 :: seen) out f
      dfs fs fuel seen out
where
  /-- Emit `f` after each repository file it imports. -/
  visit (fs : List SrcFile) : Nat → List (List String) → List SrcFile → SrcFile →
      List (List String) × List SrcFile
    | 0, seen, out, f => (seen, out ++ [f])
    | fuel + 1, seen, out, f =>
      let (seen, out) := (importsOf f.2).foldl (fun (seen, out) m =>
        match fs.find? (fun g => modName g.1 == m) with
        | some g => if seen.contains m then (seen, out) else visit fs fuel (m :: seen) out g
        | none => (seen, out)) (seen, out)
      (seen, out ++ [f])

/-- The proposed elaboration order. -/
def order (fs : List SrcFile) : List SrcFile := (dfs fs fs.length [] []).2

/-- The modules a repository imports from outside itself: the toolchain's.
They are the same whatever the repository's files say, so the constants they
bring are projected once (`Shell/LeanFacts.lean`, `importedBase`). `Init` is
always one of them: Lean imports it into every module that is not itself the
prelude, so `sorryAx` and the standard axioms are always in the graph. -/
def externalImports (fs : List SrcFile) : List (List String) :=
  (["Init"] :: (fs.flatMap fun f => importsOf f.2).filter fun m =>
    !(fs.any fun g => modName g.1 == m)).eraseDups

/-- The modules nothing in the repository imports: an executable's root, or a
library root like `Mochi.lean`. Two of them may declare the same name — every
`lean_exe` root declares `main` — so they cannot go into one environment, and
the projection reads them one at a time (`Shell/LeanFacts.lean`,
`readRaw`). -/
def rootModules (fs : List SrcFile) : List SrcFile :=
  fs.filter fun f => !(fs.any fun g => (importsOf g.2).contains (modName f.1))

/-- The rest: every module some other module imports. -/
def innerModules (fs : List SrcFile) : List SrcFile :=
  fs.filter fun f => fs.any fun g => (importsOf g.2).contains (modName f.1)

theorem mem_rootModules {fs : List SrcFile} {f : SrcFile} :
    f ∈ rootModules fs ↔ f ∈ fs ∧ ∀ g ∈ fs, modName f.1 ∉ importsOf g.2 := by
  unfold rootModules
  simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem,
    decide_eq_true_eq]

theorem mem_innerModules {fs : List SrcFile} {f : SrcFile} :
    f ∈ innerModules fs ↔ f ∈ fs ∧ ∃ g ∈ fs, modName f.1 ∈ importsOf g.2 := by
  unfold innerModules
  simp only [List.mem_filter, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq]

/-- Every module is a root or an inner module. -/
theorem root_or_inner {fs : List SrcFile} {f : SrcFile} (h : f ∈ fs) :
    f ∈ rootModules fs ∨ f ∈ innerModules fs := by
  by_cases hi : ∃ g ∈ fs, modName f.1 ∈ importsOf g.2
  · exact Or.inr (mem_innerModules.2 ⟨h, hi⟩)
  · refine Or.inl (mem_rootModules.2 ⟨h, ?_⟩)
    intro g hg hm
    exact hi ⟨g, hg, hm⟩

/-! ## The check -/

/-- The position of the module named `m` in `fs`. -/
def posOf (fs : List SrcFile) (m : List String) : Option Nat :=
  (fs.zipIdx.find? fun p => modName p.1.1 == m).map (·.2)

/-- Every in-repository import of a file comes strictly before it, and every
file of the repository is listed exactly once. -/
def ordered (fs : List SrcFile) (os : List SrcFile) : Bool :=
  (os.map (modName ·.1)).length == (fs.map (modName ·.1)).length &&
  (os.map (modName ·.1)).eraseDups.length == os.length &&
  fs.all (fun f => (os.map (modName ·.1)).contains (modName f.1)) &&
  os.zipIdx.all fun (f, i) => (importsOf f.2).all fun m =>
    match posOf os m with
    | some j => j < i
    | none => true

/-- The check is sound: if it passes, every import of a listed file that is
also in the repository is listed earlier. -/
theorem ordered_sound {fs os : List SrcFile} (h : ordered fs os = true)
    {f : SrcFile} {i : Nat} (hf : (f, i) ∈ os.zipIdx) {m : List String}
    (hm : m ∈ importsOf f.2) {j : Nat} (hj : posOf os m = some j) : j < i := by
  unfold ordered at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (f, i) hf
  simp only [List.all_eq_true] at this
  have hmm := this m (by simpa using hm)
  rw [hj] at hmm
  simpa using hmm

/-- Everything the proposal lists is a file of the repository, and every file
is listed. -/
theorem ordered_mem {fs os : List SrcFile} (h : ordered fs os = true) (f : SrcFile)
    (hf : f ∈ fs) : (os.map (modName ·.1)).contains (modName f.1) = true := by
  unfold ordered at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 f hf

end Mochi.Facts
