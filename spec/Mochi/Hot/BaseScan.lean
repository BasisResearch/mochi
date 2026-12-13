import Mochi.Hot.Presence

/-! Share directory placement and root reachability between the two base
conflict projections. No clean-tree premise is needed. -/
namespace Mochi.Impl.Agent.BaseScan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge
open Mochi.Impl.TreeK Mochi.Tree

def tree (ops : List Tree.Op) : List (Inode × Loc) × List Inode :=
  let t := lenientPlaces ops
  let R := TreeK.grow t (t.length + 1) []
  ((t.filter fun e => R.contains e.1).map fun e =>
    if t.any (fun e' => e'.2 == e.2 && e'.1 < e.1) then (e.1, (e.2.1, clashName e.2.2 e.1)) else e,
   ((support ops).filter fun f => placeOf ops f == none) ++
    (t.filter fun e => !R.contains e.1 || t.any fun e' => e'.2 == e.2 && e'.1 != e.1).map (·.1))

theorem tree_fst (ops : List Tree.Op) : (tree ops).1 = lenientTree ops := rfl
theorem tree_snd (ops : List Tree.Op) : (tree ops).2 = treeConflicts ops := rfl

def undecided (st : FState) (on : Option ChangeId) (named : List String) : List (Nat × List String) :=
  match on with
  | none => []
  | some n =>
    let v := st.changeView n
    let tops := (v.get treePath).treeOps.toList
    let info := tree tops
    let fs := (liveFiles tops info.1).filter fun (_, p) => !p.contains ".mochi"
    (fs.filter fun (f, _) => !Presence.file v f && !named.contains s!"F{f}") ++
    ((info.2).eraseDups.filter fun f => !named.contains s!"F{f}").map fun f =>
      (f, (lastPath tops (tops.length + 1) f).getD [])

theorem undecided_eq (st : FState) (on : Option ChangeId) (named : List String) :
    undecided st on named = Agent.undecided st on named := by
  rw [← Presence.undecided_eq]
  unfold undecided Presence.undecided
  cases on <;> simp only [tree_fst, tree_snd]

@[csimp] theorem undecided_eq_shared : @Presence.undecided = @undecided := by
  funext st on named
  rw [undecided_eq, Presence.undecided_eq]

#print axioms undecided_eq
end Mochi.Impl.Agent.BaseScan
