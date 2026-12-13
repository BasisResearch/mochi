import Mochi.Hot.DroppedQ
import Mochi.Hot.BootIx

/-! Dropped edits enumerate only the file's writers. The existing candidate
past caches and every output order are retained. -/
namespace Mochi.Impl.Agent.ResolveDrops
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def writers (L : List (Change R)) : Std.HashMap Path (List (Change R)) :=
  L.foldr (fun c m => c.writes.eraseDups.foldl
    (fun m p => m.insert p (c :: m.getD p [])) m) {}

private theorem ins_keys (c : Change R) (q : Path) : ∀ (L : List Path), L.Nodup →
    ∀ (m : Std.HashMap Path (List (Change R))),
    (L.foldl (fun m p => m.insert p (c :: m.getD p [])) m).getD q [] =
      if q ∈ L then c :: m.getD q [] else m.getD q []
  | [], _, m => by simp
  | p :: L, hn, m => by
    rw [List.foldl_cons, ins_keys c q L (List.nodup_cons.1 hn).2, Std.HashMap.getD_insert]
    by_cases hpq : p = q
    · subst hpq
      have : p ∉ L := (List.nodup_cons.1 hn).1
      simp [this]
    · have : (p == q) = false := by simp [hpq]
      have hqp : q ≠ p := Ne.symm hpq
      by_cases hq : q ∈ L <;> simp [this, hq, hqp]

theorem writers_get (L : List (Change R)) (p : Path) :
    (writers L).getD p [] = L.filter (fun c => decide (p ∈ c.writes)) := by
  unfold writers
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.foldr_cons, ins_keys c p _ (nodup_eraseDups _)]
    simp only [List.mem_eraseDups, ih, List.filter_cons]
    split <;> simp_all

def dropped (src : Mochi.Forge.Repo.Src) : List (Nat × List ChangeId) :=
  let L := landedF src
  let W := writers L
  let es := depPairs src.store
  let adj := adjOf es
  let n := src.store.length + 1
  let rs : List (ChangeId × Std.HashSet Nat × List String) :=
    L.map fun r => (r.id, Std.HashSet.ofList (rmInodes r), resolvedIds r)
  (writtenInodesH src).filterMap fun f =>
    if gone src f then
      let ss := ((rs.filter (settlesOwn f)).map (·.1)).map fun a => (a, pastF adj n a)
      match ((W.getD (fileKey f) []).filter fun c =>
          !ss.any fun (a, p) => reachOf es a p c.id).map (·.id) with
      | [] => none
      | cs => some (f, cs)
    else none

theorem dropped_eq_Q (src : Mochi.Forge.Repo.Src) : dropped src = droppedHQ src := by
  unfold dropped droppedHQ
  simp only [writers_get, List.filter_filter, Bool.and_comm]
  rfl

theorem dropped_eq (src : Mochi.Forge.Repo.Src) : dropped src = droppedH src := by
  rw [droppedH_eq_Q]
  exact dropped_eq_Q src

#print axioms dropped_eq
end Mochi.Impl.Agent.ResolveDrops
