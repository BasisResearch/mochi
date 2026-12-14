import Mochi.Hot.ResolveReach

/-! Extend the kept table by the same last row, rejecting causal ancestors before
reading their writes in the nonlinear staleness fallback. -/
namespace Mochi.Impl.Agent.StaleUnseen
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- Preserve store order and duplicate reads. Only unseen candidates need writes. -/
def memo (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    List (ChangeId × List Path) :=
  if c.reads.isEmpty then [] else
  let q := ResolveReach.cache (depPairs S) (S.length + 1) c.id
  let main := Std.HashSet.ofList M
  (S.filter fun d => main.contains d.id).filterMap fun d =>
    if d.id ≠ c.id ∧ q.get d.id = false then
      let writes := Std.HashSet.ofList d.writes
      let ps := c.reads.filter (fun p => writes.contains p)
      if ps ≠ [] then some (d.id, ps) else none
    else none

theorem memo_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    memo S M c = ResolveReach.staleMemo S M c := by
  by_cases he : c.reads = []
  · simp [memo, ResolveReach.staleMemo, he]
  · have hm (i : Nat) : (Std.HashSet.ofList M).contains i = decide (i ∈ M) := by simp
    have hw (d : Change R) (p : Path) :
        (Std.HashSet.ofList d.writes).contains p = decide (p ∈ d.writes) := by simp
    have hn : ¬ c.reads.isEmpty = true := by simpa only [List.isEmpty_iff] using he
    simp only [memo, hn, ResolveReach.staleMemo, hm, hw]
    apply congrArg (fun f : Change R → Option (ChangeId × List Path) =>
      (S.filter fun d => decide (d.id ∈ M)).filterMap f)
    funext d
    by_cases hi : d.id ≠ c.id <;>
      by_cases hq : (ResolveReach.cache (depPairs S) (S.length + 1) c.id).get d.id = false <;>
      by_cases hr : c.reads.filter (fun p => decide (p ∈ d.writes)) ≠ [] <;>
      simp [hi, hq, hr]

@[csimp] theorem memo_eq_unseen : @ResolveReach.staleMemo = @memo := by
  funext S M c
  exact (memo_eq S M c).symm

end Mochi.Impl.Agent.StaleUnseen
