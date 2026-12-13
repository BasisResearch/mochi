import Mochi.Hot.DroppedQ

/-!
# `droppedHQ` with each landed change's writes as a set (slow `conflicts`, 2026-12-12)

`mochi conflicts` on production took 32 s alone and 4–6 minutes beside other
requests; on a copy, 130–150 s. Stack samples put it in `droppedHQ` (called by
`itemsWithQ`): for each file gone from `main` it filters every landed change by
`fileKey f ∈ c.writes`, rebuilding `c.writes` (one path per edit) and scanning it,
so (files ever removed) x (landed changes) x (edits per change) path comparisons.
`droppedHW` builds each landed change's writes as a hash set once; `droppedHQ_eq_W`
proves it equal, and `@[csimp]` makes the compiled code use it wherever this module
is imported (`Hot/ItemsC.lean` imports it, so `itemsWithQ` does).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-! ## Dropped edits with each landed change's writes as a set

The rest of the time was `droppedHQ`: for each file gone from `main`, it filters every
landed change by `fileKey f ∈ c.writes`, rebuilding `c.writes` (one path per edit) and
scanning it, so (files ever removed) x (landed changes) x (edits per change) path
comparisons. `droppedHW` builds each landed change's writes as a hash set once. -/

def droppedHW (src : Mochi.Forge.Repo.Src) : List (Nat × List ChangeId) :=
  let L := landedF src
  let es := depPairs src.store
  let adj := adjOf es
  let n := src.store.length + 1
  let rs : List (ChangeId × Std.HashSet Nat × List String) :=
    L.map fun r => (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r)
  let LW : List (ChangeId × Std.HashSet Path) := L.map fun c => (c.id, Std.HashSet.ofList c.writes)
  (writtenInodesH src).filterMap fun f =>
    if gone src f then
      let ss := ((rs.filter (settlesOwn f)).map (·.1)).map fun a => (a, pastF adj n a)
      match (LW.filter fun x => x.2.contains (fileKey f) &&
          !ss.any fun (a, p) => reachOf es a p x.1).map (·.1) with
      | [] => none
      | cs => some (f, cs)
    else none

theorem writers_set (L : List (Change R)) (k : Path) (g : ChangeId → Bool) :
    ((L.map fun c => ((c.id, Std.HashSet.ofList c.writes) : ChangeId × Std.HashSet Path)).filter
        fun x => x.2.contains k && g x.1).map (·.1) =
      (L.filter fun c => decide (k ∈ c.writes) && g c.id).map (·.id) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [List.map_cons, List.filter_cons, Std.HashSet.contains_ofList, List.contains_iff_mem]
    split <;> split <;> simp_all

@[csimp] theorem droppedHQ_eq_W : @droppedHQ = @droppedHW := by
  funext src
  unfold droppedHQ droppedHW
  dsimp only
  congr 1; funext f
  split
  · exact congrArg (fun l => match l with | [] => none | cs => some (f, cs))
      (writers_set (landedF src) (fileKey f) (fun i => !(_ : List (ChangeId × Option (Std.HashSet Nat))).any
        fun x => reachOf (depPairs src.store) x.fst x.snd i)).symm
  · rfl

end Mochi.Impl.Agent
