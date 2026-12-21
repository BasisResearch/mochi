import Mochi.Coord.Decision

/-!
A trace samples one stable connected component at serialized writer steps.
Other groups can run throughout. A release, a dropped closed id, an idle
step or a disjoint write cannot extend this group's latest deadline.
A grant or renewal can, but only through the runtime gate below.
-/
namespace Mochi.Coord.Liveness
open Claims

def Bounded (ids : List String) (s : State) (d : Nat) : Prop :=
  ∀ l ∈ s.leases, ∀ i ∈ l.ids, i ∈ ids → l.expires ≤ d

def Shrinks (ids : List String) (s t : State) : Prop :=
  ∀ d, Bounded ids s d → Bounded ids t d

theorem release_shrinks {s t : State} {now token : Nat} {ws : String}
    (h : release s now ws token = .ok t) (ids : List String) : Shrinks ids s t := by
  intro d b l hl
  exact b l (List.mem_filter.mp (((release_authorized h).2.2 l).mp hl).1).1

theorem bounded (ids : List String) (s : State) : ∃ d, Bounded ids s d := by
  refine ⟨(s.leases.map (·.expires)).sum, ?_⟩
  intro l hl _ _ _
  have mem : l.expires ∈ s.leases.map (·.expires) := List.mem_map_of_mem hl
  generalize s.leases.map (·.expires) = ns at *
  clear hl
  induction ns with
  | nil => contradiction
  | cons a as ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp mem with h | h
    · omega
    · have := ih h
      omega

theorem empty_of_bound {ids : List String} {s : State} {now d : Nat}
    (h : Bounded ids s d) (ht : d ≤ now) : holders s now ids = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  obtain ⟨hm,hit⟩ := List.mem_filter.mp hl
  obtain ⟨hs,lt⟩ := List.mem_filter.mp hm
  obtain ⟨i,hi,hi'⟩ := List.any_eq_true.mp hit
  exact Nat.not_lt_of_le (Nat.le_trans (h l hs i hi (List.contains_iff_mem.mp hi')) ht) (of_decide_eq_true lt)

/-- Overapproximate a successful grant by allowing *any* next state.
Even this adversary cannot sustain circular wait. -/
def Step (ids : List String) (now : Nat) (s t : State) : Prop :=
  Shrinks ids s t ∨ ∃ checked epoch q r, ids ⊆ checked ∧ (q.op = "claim" ∨ q.op = "renew") ∧
    leaseReply epoch q checked s now = some r ∧ r.state.isSome = true

/-- A component is one connected obligation. An arbitrary batch of
independent seeds need not have this property. -/
structure Component (items : List Mochi.Impl.Agent.Item) (ids : List String) : Prop where
  nonempty : ids ≠ []
  pending : ∀ i ∈ ids, isOpen items i
  connected : ∀ i ∈ ids, ids ⊆ groupIds items [i]
  closed : groupIds items ids ⊆ ids

theorem component_covered {items : List Mochi.Impl.Agent.Item} {ids seeds : List String}
    (hc : Component items ids) {i : String} (hi : i ∈ ids) (hit : i ∈ groupIds items seeds) :
    ids ⊆ groupIds items seeds := by
  have close : ∀ it ∈ items, it.isOpen → ∀ x ∈ group it, x ∈ groupIds items seeds →
      group it ⊆ groupIds items seeds := by
    intro it ht op x hx
    simp only [groupIds]
    split <;> exact expand_closed ht op hx
  have sub : expand items [i] ⊆ groupIds items seeds :=
    expand_least (by simpa using hit) close
  have lifted : groupIds items [i] ⊆ groupIds items seeds := by
    simp only [groupIds]
    split
    · rename_i jointHit
      obtain ⟨j,hj,hmem⟩ := List.any_eq_true.mp jointHit
      have inBig := sub (List.contains_iff_mem.mp hmem)
      have jointSub : joint items ⊆ groupIds items seeds := by
        by_cases h : (joint items).any (expand items seeds).contains
        · exact joint_covered h
        · simp [groupIds, h] at inBig
          exact False.elim (h (List.any_eq_true.mpr ⟨j,hj,List.contains_iff_mem.mpr inBig⟩))
      exact expand_least (List.append_subset.mpr ⟨sub,jointSub⟩) close
    · exact sub
  exact fun _ hx => lifted (hc.connected i hi hx)

/-- A grant extending any member must pass the gate for the entire
component, even if the caller requested a larger or differently seeded set.
The claim branch uses claim_atomic and the renewal branch renewed_covered. -/
theorem grant_step {items : List Mochi.Impl.Agent.Item} {ids seeds : List String}
    (hc : Component items ids) {l : Lease} {now epoch : Nat} {s t u : State}
    {q : Request} {r : Reply}
    (op : q.op = "claim" ∨ q.op = "renew")
    (result : leaseReply epoch q (groupIds items seeds) s now = some r)
    (writes : r.state.isSome)
    (grant : claim u now q.ttl q.ws (groupIds items seeds) epoch = .ok (t,l) ∨
      renewFor u now q.ttl q.ws (q.token.getD 0) (groupIds items seeds) = .ok (t,l))
    {i : String} (hi : i ∈ ids) (hl : i ∈ l.ids) : Step ids now s t := by
  have mem : i ∈ groupIds items seeds := by
    rcases grant with g|g
    · exact ((claim_atomic g).2.2.1 i).mp hl
    · exact (renewed_covered g).2 hl
  exact Or.inr ⟨_,epoch,q,r,component_covered hc hi mem,op,result,writes⟩

theorem blocked_step {ids : List String} {now : Nat} {s t : State}
    (h : Step ids now s t) (many : 1 < (holders s now ids).length) : Shrinks ids s t := by
  rcases h with h | ⟨checked,e,q,r,sub,op,reply,writes⟩
  · exact h
  have other : q.op ≠ "resolve" := by rcases op with h|h <;> simp [h]
  unfold leaseReply at reply
  rw [ite_eq_right other, ite_eq_left ⟨op,Nat.lt_of_lt_of_le many (holders_mono s now sub)⟩] at reply
  cases reply
  contradiction

def Often (p : Nat → Prop) : Prop := ∀ start, ∃ n ≥ start, p n

structure Trace (ids : List String) where
  items : List Mochi.Impl.Agent.Item
  component : Component items ids
  seeds : List String
  expanded : groupIds items seeds = ids
  state : Nat → State
  clock : Nat → Nat
  ticks : ∀ d, Often fun n => d ≤ clock n
  step : ∀ n, Step ids (clock n) (state n) (state (n+1))

variable {ids : List String} (x : Trace ids)

def Ready (n : Nat) : Prop := (holders (x.state n) (x.clock n) ids).length ≤ 1

/-- Every suffix has a service opportunity. No fairness assumption about
which owners keep trying, releasing, crashing or renewing is needed here. -/
theorem recurrent : Often (Ready x) := by
  intro start
  obtain ⟨d,b⟩ := bounded ids (x.state start)
  obtain ⟨n,hn,time⟩ := x.ticks d start
  apply Classical.byContradiction
  intro h
  have stuck : ∀ k ≥ start, 1 < (holders (x.state k) (x.clock k) ids).length :=
    fun k hk => Nat.lt_of_not_le fun r => h ⟨k,hk,r⟩
  have lim : Bounded ids (x.state n) d := by
    clear time
    induction hn with
    | refl => exact b
    | @step k hk ih => exact blocked_step (x.step k) (stuck k hk) d ih
  have := stuck n hn
  rw [empty_of_bound lim time] at this
  contradiction

/-- The available resolver is the sole live holder or a caller with no
token if the group is free. -/
def dispatch (fallback : String) (ls : List Lease) (group : List String) : Request :=
  {op := "resolve", ids := group, ws := (ls.head?.map (·.owner)).getD fallback,
   token := ls.head?.map (·.token)}

theorem available {n : Nat} (r : Ready x n) (fallback : String) (epoch : Nat) :
    leaseReply epoch (dispatch fallback (holders (x.state n) (x.clock n) ids) x.seeds)
      ids (x.state n) (x.clock n) = none := by
  rw [admitted_iff]
  unfold Ready at r
  unfold checkResolve
  cases hs : holders (x.state n) (x.clock n) ids with
  | nil => simp [dispatch]
  | cons a ls =>
    cases ls with
    | nil => simp [dispatch]
    | cons b bs => simp [hs] at r

def driver (fallback : String) (n : Nat) :=
  dispatch fallback (holders (x.state n) (x.clock n) ids) x.seeds

private theorem recurring_member {p : Nat → Prop} {f : Nat → String} (agents : List String)
    (h : Often fun n => p n ∧ f n ∈ agents) : ∃ a, Often fun n => p n ∧ f n = a := by
  induction agents with
  | nil =>
    obtain ⟨_,_,_,m⟩ := h 0
    contradiction
  | cons a as ih =>
    by_cases ha : Often fun n => p n ∧ f n = a
    · exact ⟨a,ha⟩
    unfold Often at ha
    obtain ⟨k,hk⟩ := Classical.not_forall.mp ha
    apply ih
    intro start
    obtain ⟨n,hn,hp,mem⟩ := h (max start k)
    refine ⟨n, by omega, hp, ?_⟩
    exact (List.mem_cons.mp mem).resolve_left fun eq => hk ⟨n, by omega, hp, eq⟩

/-- For a continuously pending group and a finite roster, strong fairness
means a workspace eligible infinitely often eventually sends the corresponding
resolve with its current token on such a turn. The scheduler need not choose a
particular winner. The conclusion is actual passage through the admission gate. -/
theorem eventual_admission (fallback : String) (roster : List String)
    (sent : Nat → Request) (epoch : Nat → Nat)
    (members : ∀ n, Ready x n → (driver x fallback n).ws ∈ roster)
    (fair : ∀ w, (Often fun n => Ready x n ∧ (driver x fallback n).ws = w) →
      ∃ n, Ready x n ∧ (driver x fallback n).ws = w ∧ sent n = driver x fallback n) :
    ∃ n, (sent n).ids = x.seeds ∧
      leaseReply (epoch n) (sent n) (groupIds x.items (sent n).ids) (x.state n) (x.clock n) = none := by
  have h : Often fun n => Ready x n ∧ (driver x fallback n).ws ∈ roster := by
    intro start
    obtain ⟨n,hn,r⟩ := recurrent x start
    exact ⟨n,hn,r,members n r⟩
  obtain ⟨w,hw⟩ := recurring_member roster h
  obtain ⟨n,r,_,eq⟩ := fair w hw
  have seeds : (sent n).ids = x.seeds := by rw [eq]; rfl
  refine ⟨n,seeds,?_⟩
  rw [seeds,x.expanded,eq]
  exact available x r fallback (epoch n)

/- Individual recovery. If competing extensions of this group cease,
a retrying workspace eventually gets a fresh token. Other groups may
continue to grant and renew forever. No fixed polling interval is assumed. -/
def Granted (attempt : Nat → Prop) (ws : String) (ttl epoch n : Nat) : Prop :=
  attempt n ∧ ∃ s l, claim (x.state n) (x.clock n) ttl ws ids epoch = .ok (s,l) ∧
    l.token = (x.state n).generation + 1

theorem eventual_grant (start : Nat) (attempt : Nat → Prop) (retry : Often attempt)
    (ws : String) (valid : validGroup ws ids) (ttl epoch : Nat)
    (dur : 0 < ttl ∧ ttl ≤ 3600)
    (quiet : ∀ n ≥ start, ¬Granted x attempt ws ttl epoch n →
      Shrinks ids (x.state n) (x.state (n+1)))
    (mono : ∀ i j, i ≤ j → x.clock i ≤ x.clock j) :
    ∃ n ≥ start, Granted x attempt ws ttl epoch n := by
  apply Classical.byContradiction
  intro never
  obtain ⟨d,b⟩ := bounded ids (x.state start)
  obtain ⟨k,hk,hc⟩ := x.ticks d start
  obtain ⟨n,hn,att⟩ := retry k
  have hs := Nat.le_trans hk hn
  have lim : ∀ m ≥ start, Bounded ids (x.state m) d := by
    intro m hm
    induction hm with
    | refl => exact b
    | @step i hi ih => exact quiet i hi (fun g => never ⟨i,hi,g⟩) d ih
  exact never ⟨n,hs,att,reclaim epoch valid dur (fun l hl i hi h =>
    Nat.le_trans (lim n hs l hl i hi h) (Nat.le_trans hc (mono k n hn)))⟩

#print axioms grant_step
#print axioms recurrent
#print axioms eventual_admission
#print axioms eventual_grant
end Mochi.Coord.Liveness
