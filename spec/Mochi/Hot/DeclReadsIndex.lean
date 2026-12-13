import Mochi.Hot.DeclReadsV

/-!
Declaration reads keep their original order and multiplicity. Membership in
the touched-line and written-declaration lists uses hash sets; declaration
indices use the array already required by the use analysis.
-/
namespace Mochi.Impl.Agent
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def declReadsIndexed (v : FView) (c : Change R)
    (span : List String → List Nat → List Nat) : List (Nat × String) :=
  let t := Std.HashSet.ofList (touched c)
  let ds := declsV v
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let written := (List.range ds.length).filter fun i =>
    ((da[i]?).map fun d => d.ids.any t.contains).getD false
  let w := Std.HashSet.ofList written
  let used := (dedupH (written.flatMap (Search.Index.usesIn da byLast))).filter
    fun j => !w.contains j
  let linesOf (p : List String) : List (Nat × Bytes) := linesOfV v p
  (written.filterMap fun i => da[i]?.map fun d =>
    (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => da[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map
        (·, nameStr e.name)).flatten

theorem declReadsIndexed_eq (v : FView) (c : Change R)
    (span : List String → List Nat → List Nat) :
    declReadsIndexed v c span = declReadsV v c span := by
  have h (xs : List Nat) : (Std.HashSet.ofList xs).contains = fun i => decide (i ∈ xs) := by
    funext i
    simp only [Std.HashSet.contains_ofList, List.contains_eq_mem]
  simp only [declReadsIndexed, declReadsV, List.getElem?_toArray, h, dedupH_eq, decide_not]

@[csimp] theorem declReadsV_eq_indexed : @declReadsV = @declReadsIndexed := by
  funext v c span
  exact (declReadsIndexed_eq v c span).symm

end Mochi.Impl.Agent
