import Mochi.Remote.MappedWriter
import Mochi.Remote.HotRefresh

/-! One replacement for a stale mapped refresh. The writer releases the
old ticket without effects. Only the original handler can prepare another
ticket. Both pass through the same pool, FIFO and generation gates. -/
namespace Mochi.Remote.MappedRetry
open MappedWriter
variable {α : Type}

inductive Decision (α : Type) where
  | ordinary
  | accept (p : α)
  | replace
  | stale
  | expired
  | invalid

def route (req : ReqB) (current : Option Nat) (ready : Option (Nat × α))
    (again : Bool) (limit admitted now : Nat) : Decision α :=
  match dispatch req current ready with
  | .plan => .ordinary
  | .commit p =>
    if HotRefresh.remaining limit admitted now = 0 then .expired else .accept p
  | .refuse =>
    if current.isNone || ready.isNone then .invalid
    else match HotRefresh.route again false limit admitted now with
    | .retry => .replace
    | .expired => .expired
    | _ => .stale

theorem accepted {req cur ready again limit t now} {p : α}
    (h : route req cur ready again limit t now = .accept p) :
    (∃ gen, cur = some gen ∧ ready = some (gen,p)) ∧ now - t < limit := by
  unfold route at h
  split at h
  · contradiction
  · next hp =>
    split at h
    · contradiction
    · next ht =>
      cases h
      exact ⟨commit_pinned hp, by unfold HotRefresh.remaining at ht; omega⟩
  · split at h
    · contradiction
    · split at h <;> contradiction

theorem refresh_off_lane (ws j inp cur) (ready : Option (Nat × α)) (again limit t now) :
    route (.agent (.refresh ws j) inp) cur ready again limit t now ≠ .ordinary := by
  unfold route
  split
  · next h => exact (refresh_never_plans ws j inp cur ready h).elim
  · split <;> simp
  · split
    · simp
    · split <;> simp

theorem replacement {req cur again limit t now} {ready : Option (Nat × α)}
    (h : route req cur ready again limit t now = .replace) :
    dispatch req cur ready = .refuse ∧ HotRefresh.route again false limit t now = .retry := by
  unfold route at h
  split at h
  · contradiction
  · split at h <;> contradiction
  · next hd =>
    split at h
    · contradiction
    · split at h
      · exact ⟨hd,by assumption⟩
      · contradiction
      · contradiction

/-- A complete prepared ticket is dispatched by the original generation
test. A second move is terminal, even with time left. -/
theorem prepared (ws j inp cur gen) (p : α) (again limit t now) :
    route (.agent (.refresh ws j) inp) (some cur) (some (gen,p)) again limit t now =
      if HotRefresh.remaining limit t now = 0 then .expired
      else if cur = gen then .accept p else if again then .stale else .replace := by
  by_cases hc : cur = gen <;> by_cases he : HotRefresh.remaining limit t now = 0 <;>
    cases again <;> simp [route,dispatch,offLane,HotRefresh.route,hc,he]

/-- A retry consumes only residual time, including intervening queue and
handoff time. No outcome of its dispatch can initiate a third attempt. -/
theorem retry_bound {req cur again limit t now later use} {ready : Option (Nat × α)}
    (h : route req cur ready again limit t now = .replace)
    (mono : now ≤ later) (pos : 0 < use)
    (cap : use ≤ HotRefresh.remaining limit t later) :
    again = false ∧ later - t + use ≤ limit ∧
      ∀ cur' (ready' : Option (Nat × α)) now',
        route req cur' ready' true limit t now' ≠ .replace := by
  have hr := (replacement h).2
  have ha := (HotRefresh.retry_once hr).1
  subst again
  refine ⟨rfl, (HotRefresh.retry_budget hr mono pos cap).1, ?_⟩
  intro cur' ready' now' he
  exact Bool.noConfusion (HotRefresh.retry_once (replacement he).2).1

/-- Across the initial and replacement tickets, at most 2 * cap turns
including their own selections. Counts FIFO turns after each successful
insertion, excluding the time spent outside the queue. -/
theorem turns_bound {cap s₁ s₂ : Nat} {q₁ r₁ q₂ r₂ : Queue α} {x y : α}
    (h₁ : join cap s₁ q₁ x = some r₁) (h₂ : join cap s₂ q₂ y = some r₂)
    (a b : Nat → List α) :
    ∃ i j, i + 1 + (j + 1) ≤ 2 * cap ∧ selected a i r₁ = some x ∧ selected b j r₂ = some y := by
  obtain ⟨i,hi,hx⟩ := bounded h₁ a
  obtain ⟨j,hj,hy⟩ := bounded h₂ b
  exact ⟨i,j,by omega,hx,hy⟩

#print axioms accepted
#print axioms refresh_off_lane
#print axioms prepared
#print axioms retry_bound
#print axioms turns_bound
end Mochi.Remote.MappedRetry
