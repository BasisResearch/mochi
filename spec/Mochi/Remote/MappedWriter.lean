import Mochi.Remote.Limits
import Mochi.Remote.PlanReplyBWire
import Mochi.Remote.WireB

/-! The mapped writer's executable queue. Only a ready job may join. The
wake channel carries no jobs and cannot choose which ticket gets a turn. -/
namespace Mochi.Remote.MappedWriter
variable {α : Type}

structure Queue (α : Type) where
  issued : Nat := 0
  waiting : List α := []
  active : Option α := none

def size (q : Queue α) : Nat := q.waiting.length + q.active.toList.length

/-- Recheck capacity at insertion even if an early reply released an HTTP
slot. A plan overtaken by a full round must start on a fresh snapshot. -/
def join (limit start : Nat) (q : Queue α) (x : α) : Option (Queue α) :=
  if size q < limit ∧ q.issued - start < limit then
    some {q with waiting := q.waiting ++ [x], issued := q.issued + 1}
  else none

def finish (q : Queue α) : Queue α := { q with active := none }

def take (q : Queue α) : Option (α × Queue α) :=
  match q.active, q.waiting with
  | none, x :: xs => some (x, {q with waiting := xs, active := some x})
  | _, _ => none

def reserve (cap used : Nat) : Option Nat :=
  if used < cap then some (used+1) else none

theorem reserve_bound {cap used n : Nat} (h : reserve cap used = some n) :
    n = used + 1 ∧ n ≤ cap := by
  unfold reserve at h
  split at h <;> simp_all <;> omega

theorem reserve_full {cap used : Nat} (h : cap ≤ used) : reserve cap used = none := by
  simp [reserve, Nat.not_lt.mpr h]

theorem http_full (L : Limits) (ld : Load) (h : L.lands ≤ ld.lands) :
    admit L ld .land = none := by
  change (if ld.lands < L.lands then some {ld with lands := ld.lands+1} else none) = none
  simp [Nat.not_lt.mpr h]

theorem full {cap start : Nat} {q : Queue α} (x : α)
    (h : cap ≤ size q ∨ cap ≤ q.issued - start) :
    join cap start q x = none := by
  unfold join
  split <;> first | rfl | omega

/-- At most cap-1 insertions overtook a successful preparation. Its
rank counting the in-service job is strictly below cap. -/
theorem joined {cap start : Nat} {q r : Queue α} {x : α}
    (h : join cap start q x = some r) :
    r.waiting = q.waiting ++ [x] ∧ r.issued = q.issued + 1 ∧
    r.active = q.active ∧ q.issued - start < cap ∧ size q < cap ∧ size r ≤ cap := by
  unfold join at h
  split at h
  · cases h
    simp [size] at *
    omega
  · contradiction

/-- The outstanding list includes the active job until it finishes. -/
def pending (q : Queue α) := q.active.toList ++ q.waiting

theorem join_pending {cap start : Nat} {q r : Queue α} {x : α}
    (h : join cap start q x = some r) : pending r = pending q ++ [x] := by
  have t := joined h
  simp [pending, t.1, t.2.2.1]

theorem finish_pending (q : Queue α) :
    pending (finish q) = if q.active.isSome then (pending q).tail else pending q := by
  cases h : q.active <;> simp [pending,finish,h]

theorem take_pending {q r : Queue α} {x : α} (h : take q = some (x,r)) :
    pending r = pending q ∧ r.active = some x ∧ (pending q).head? = some x := by
  unfold take at h
  split at h
  · cases h
    simp_all [pending]
  · contradiction

/-- New arrivals, including full-queue refusals, never increase a waiting
job's rank. The prefix is the exact sequence that will run before it. -/
theorem no_overtake {q : Queue α} {front back : List α} {x : α}
    (h : q.waiting = front ++ x :: back) (cap start : Nat) (y : α) :
    ∃ rest, ((join cap start q y).getD q).waiting = front ++ x :: rest := by
  unfold join
  split
  · exact ⟨back ++ [y], by simp [h]⟩
  · exact ⟨back, by simp [h]⟩

theorem next_turn {q : Queue α} {x : α} {xs : List α} (h : q.waiting = x :: xs) :
    take (finish q) = some (x, {q with active := some x, waiting := xs}) := by
  simp [take, finish, h]

/-- Account for arbitrary arrivals between successive turns. The result
is the ticket selected on turn n+1, including a possible active predecessor
whose completion first wakes the lane. -/
def selected (arrivals : Nat → List α) : Nat → Queue α → Option α
  | 0, q => (take (finish q)).map Prod.fst
  | n+1, q => do
    let (_,r) ← take (finish q)
    selected arrivals n {r with waiting := r.waiting ++ arrivals n}

theorem progress (arrivals : Nat → List α) (front : List α) (x : α)
    (q : Queue α) (back : List α) (h : q.waiting = front ++ x :: back) :
    selected arrivals front.length q = some x := by
  induction front generalizing q back with
  | nil => simp [selected, take, finish, h]
  | cons a front ih =>
    simp only [List.length_cons, selected, next_turn (show q.waiting = a :: (front ++ x :: back) from h)]
    exact ih _ (back ++ arrivals front.length) (by simp)

theorem bounded {cap start : Nat} {q r : Queue α} {x : α}
    (h : join cap start q x = some r) (arrivals : Nat → List α) :
    ∃ n < cap, selected arrivals n r = some x := by
  have t := joined h
  refine ⟨q.waiting.length, Nat.lt_of_le_of_lt (Nat.le_add_right ..) t.2.2.2.2.1, ?_⟩
  exact progress arrivals q.waiting x r [] t.1

def offLane : ReqB → Bool
  | .agent (.refresh ..) _ => true
  | _ => false

/-- No suspended computation crosses the queue boundary. -/
inductive Turn (α : Type) where
  | plan
  | commit (candidate : α)
  | refuse

def dispatch (req : ReqB) (current : Option Nat) (ready : Option (Nat × α)) : Turn α :=
  if offLane req then
    match ready with
    | some (gen,p) => if current = some gen then .commit p else .refuse
    | none => .refuse
  else .plan

theorem refresh_never_plans (ws j inp) (g : Option Nat) (c : Option (Nat × α)) :
    dispatch (.agent (.refresh ws j) inp) g c ≠ .plan := by
  cases c <;> simp [dispatch, offLane]
  split <;> simp

theorem commit_pinned {req : ReqB} {g : Option Nat} {c : Option (Nat × α)} {p : α}
    (h : dispatch req g c = .commit p) : ∃ gen, g = some gen ∧ c = some (gen,p) := by
  unfold dispatch at h
  split at h
  · cases c with
    | none => contradiction
    | some pair =>
      rcases pair with ⟨gen,plan⟩
      simp only at h
      split at h
      · cases h
        exact ⟨gen,by assumption,rfl⟩
      · contradiction
  · contradiction

theorem stale_terminal (ws j inp gen) (g : Option Nat) (p : α) (h : g ≠ some gen) :
    dispatch (.agent (.refresh ws j) inp) g (some (gen,p)) = .refuse := by
  simp [dispatch, offLane, h]

#print axioms bounded
#print axioms refresh_never_plans
#print axioms commit_pinned
#print axioms stale_terminal
end Mochi.Remote.MappedWriter
