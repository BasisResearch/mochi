import Mochi.Hot.ReplyF
import Mochi.Impl.Agent.ReachF

/-!
# The dropped-edits conflicts without the list closure (C27-R-resolve-reads)

`droppedH` (the conflict list's dropped-edits items, in `conflicts`, `resolve` and the
landing check) asks, for each file no longer on `main` and each landed change `c` that
wrote it, whether some landed `r` settles it: `r` removes the file or names `F<f>` in a
resolve, and reaches `c` (`settlesH`). It decided each reach with `reachB`, the list
closure over the whole dependency graph, and rebuilt `r`'s tree ops for each pair. A
resolve on production (`coord/tasks.json` re-created by many landings) planned for
10 minutes and past the 8 GB memory cap, restarting the daemon (23:20 and after).

`droppedHQ` finds the settling candidates first (each change's removals as a hash set,
built once), searches the graph once from each (`pastF`, as `reachA`), and lists the
landed changes once (`landedF`). `droppedH_eq_Q` proves it equal; `@[csimp]` makes the
compiled code use it.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- Whether `r` settles inode `f` by itself (it removes it, or resolves `F<f>`), from
`r`'s removals as a hash set. -/
def settlesOwn (f : Nat) (x : ChangeId × Std.HashSet Nat × List String) : Bool :=
  x.2.1.contains f || x.2.2.contains s!"F{f}"

/-- A reach test from one search: `reachA`'s body with the search done once. -/
def reachOf (es : List (Nat × Nat)) (a : Nat) (p : Option (Std.HashSet Nat)) (b : Nat) : Bool :=
  match p with
  | some s => s.contains b
  | none => reachB es a b

theorem reachOf_eq (es : List (Nat × Nat)) (n a b : Nat) :
    reachOf es a (pastF (adjOf es) n a) b = reachB es a b := by
  rw [← reachA_eq (es := es) n a]
  unfold reachOf reachA
  cases pastF (adjOf es) n a <;> rfl

def droppedHQ (src : Mochi.Forge.Repo.Src) : List (Nat × List ChangeId) :=
  let L := landedF src
  let es := depPairs src.store
  let adj := adjOf es
  let n := src.store.length + 1
  let rs : List (ChangeId × Std.HashSet Nat × List String) :=
    L.map fun r => (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r)
  (writtenInodesH src).filterMap fun f =>
    if gone src f then
      let ss := ((rs.filter (settlesOwn f)).map (·.1)).map fun a => (a, pastF adj n a)
      match (L.filter fun c => decide (fileKey f ∈ c.writes) &&
          !ss.any fun (a, p) => reachOf es a p c.id).map (·.id) with
      | [] => none
      | cs => some (f, cs)
    else none

theorem settles_any (src : Mochi.Forge.Repo.Src) (f : Nat) (c : Change R) (L : List (Change R)) :
    (((L.map fun r => ((r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r) :
        ChangeId × Std.HashSet Nat × List String)).filter (settlesOwn f)).map (·.1) |>.map
        fun a => (a, pastF (adjOf (depPairs src.store)) (src.store.length + 1) a)).any
      (fun (a, p) => reachOf (depPairs src.store) a p c.id) =
    L.any (settlesH src f c) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    simp only [List.map_cons, List.filter_cons, List.any_cons]
    unfold settlesH
    have hs : settlesOwn f (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r) =
        (removesB r f || (resolvedIds r).contains s!"F{f}") := by
      unfold settlesOwn
      simp only [Std.HashSet.contains_ofList, removesB_eq_rm]
    rw [hs]
    cases (removesB r f || (resolvedIds r).contains s!"F{f}")
    · simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.false_or]; exact ih
    · simp only [if_true, List.map_cons, List.any_cons, Bool.true_and]
      rw [reachOf_eq, ih]; rfl

@[csimp] theorem droppedH_eq_Q : @droppedH = @droppedHQ := by
  funext src
  unfold droppedH droppedHQ droppedByH
  rw [writtenInodesH_eq, landedF_eq]
  congr 1
  funext f
  split
  · simp only [settles_any]; rfl
  · rfl

end Mochi.Impl.Agent
