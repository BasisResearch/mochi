import Mochi.Foot.TreeQueryCold
import Mochi.Foot.BoundedTasks

/-! Independent cold prefix checks using the same checks as TreeQueryCold.
Only six tasks are submitted at a time. Results, including failure, are folded
in reference order. P7's ancestor-backed row producer is preserved. -/
namespace Mochi.Foot.ColdKeysTasks
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

def joinMarked (R : Rd) (p : Path) (bits out : Array Bool) : Array Bool :=
  let ws := Std.HashSet.ofList (R.writers p)
  (Array.range R.main.size).map fun k => out[k]?.getD false ||
    (ws.contains (R.main[k]?.getD 0) && !(bits[k]?.getD false))

theorem joinMarked_eq (R : Rd) (p : Path) (bits out : Array Bool) :
    joinMarked R p bits out = ColdBad.join R.main.size out (ColdBad.marked R p bits) := by
  unfold joinMarked ColdBad.join
  apply Array.map_congr_left
  intro k hk
  have hlt : k < R.main.size := by simpa using hk
  rw [ColdBad.marked,ColdBad.range_get _ _ _ k hlt]

def fold (R : Rd) : List (Path × Option (Array Bool)) → Array Bool → Option (Array Bool)
  | [],out => some out
  | (p,b)::ps,out => do
    let bits ← b
    fold R ps (joinMarked R p bits out)

theorem fold_map_eq (cache : KeyCache) (R : Rd) (ps : List Path) (out : Array Bool) :
    fold R (ps.map fun p => (p,TreeQueryCold.keyTrace cache R p)) out =
      TreeQueryCold.collect cache R ps out := by
  induction ps generalizing out with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,fold,TreeQueryCold.collect,joinMarked_eq]
    cases TreeQueryCold.keyTrace cache R p <;>
      simp only [bind,Option.bind] <;> try rfl
    exact ih _

theorem reference_append (cache : KeyCache) (R : Rd) (xs ys : List Path) (out : Array Bool) :
    TreeQueryCold.collect cache R (xs ++ ys) out =
      (TreeQueryCold.collect cache R xs out).bind (TreeQueryCold.collect cache R ys) := by
  induction xs generalizing out with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append,TreeQueryCold.collect]
    cases TreeQueryCold.keyTrace cache R p <;>
      simp only [bind,Option.bind] <;> try rfl
    exact ih _

@[noinline] def collect (cache : KeyCache) (R : Rd) :
    List Path → Array Bool → Option (Array Bool)
  | a::b::c::d::e::g::ps,out => do
    let next ← fold R (BoundedTasks.collect (BoundedTasks.jobs
      (fun p => (p,TreeQueryCold.keyTrace cache R p)) [a,b,c,d,e,g])) out
    collect cache R ps next
  | ps,out => fold R (ps.map fun p => (p,TreeQueryCold.keyTrace cache R p)) out

theorem collect_eq (cache : KeyCache) (R : Rd) : ∀ ps out,
    collect cache R ps out = TreeQueryCold.collect cache R ps out
  | [],out => fold_map_eq cache R [] out
  | [a],out => fold_map_eq cache R [a] out
  | [a,b],out => fold_map_eq cache R [a,b] out
  | [a,b,c],out => fold_map_eq cache R [a,b,c] out
  | [a,b,c,d],out => fold_map_eq cache R [a,b,c,d] out
  | [a,b,c,d,e],out => fold_map_eq cache R [a,b,c,d,e] out
  | a::b::c::d::e::g::ps,out => by
    rw [collect,BoundedTasks.collect_jobs,fold_map_eq]
    have ih : collect cache R ps = TreeQueryCold.collect cache R ps :=
      funext (collect_eq cache R ps)
    rw [ih]
    exact (reference_append cache R [a,b,c,d,e,g] ps out).symm

@[noinline] def cold (cache : KeyCache) (R : Rd) : Option (List (ChangeId × List Flag)) := do
  unless ColdRows.mainOK cache R do none
  let bad ← collect cache R (ColdBad.keys cache R) (Array.replicate R.main.size false)
  pure (ColdRowsAnc.rows cache R bad)

theorem cold_eq (cache : KeyCache) (R : Rd) : cold cache R = TreeQueryCold.cold cache R := by
  simp only [cold,TreeQueryCold.cold,collect_eq]

@[csimp] theorem cold_eq_tasks : @TreeQueryCold.cold = @cold := by
  funext cache R
  exact (cold_eq cache R).symm

#print axioms joinMarked_eq
#print axioms fold_map_eq
#print axioms reference_append
#print axioms collect_eq
#print axioms cold_eq
#print axioms cold_eq_tasks
/-- Successful compact recovery produces the existing complete flags table. -/
theorem cold_sound {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (rs : List (ChangeId × List Flag))
    (hr : cold cache R = some rs) : Mochi.Impl.Agent.TabOK st rs := by
  rw [cold_eq, TreeQueryCold.cold_eq I hR cache hc, ConflictsCold.cold_eq] at hr
  exact ColdRows.cold_sound hl I hR cache hc rs hr

#print axioms cold_sound

end Mochi.Foot.ColdKeysTasks
