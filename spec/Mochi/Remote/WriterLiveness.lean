import Mochi.Remote.MappedWriterProgress

/-! A fault-free control model for receiveFoot and workerFoot. One pulse
is a completed phase, possibly after arbitrarily many idle or arrival ticks.
A pulse on an empty queue is harmless. The environment must let the worker
run and return from outstanding IO. No release assumption is required. -/
namespace Mochi.Remote.MappedWriter.Writer
variable {α : Type}

inductive Phase where
  | route | plan | apply | reply
  deriving DecidableEq

def weight : Phase → Nat
  | .route => 4
  | .plan => 3
  | .apply => 2
  | .reply => 1

def rank (q : Queue α) (p : Phase) : Nat :=
  if q.active.isSome then weight p else 5

def route (req : ReqB) (gen : Option Nat) (ready : Option (Nat × α)) : Phase :=
  match dispatch req gen ready with
  | .plan => .plan
  | .commit _ => .apply
  | .refuse => .reply

theorem refresh_skips_plan (ws j inp g) (c : Option (Nat × α)) :
    route (.agent (.refresh ws j) inp) g c ≠ .plan := by
  unfold route
  split
  · rename_i h
    exact False.elim (refresh_never_plans ws j inp g c h)
  · decide
  · decide

/-- A tick labels the queue change with arrivals, release and pulse count.
The apply phase groups the WAL, publication and server actions. -/
inductive Move (request : α → ReqB) : Queue α → Phase → Queue α → Phase → List α → Bool → Nat → Prop where
  | pause (q p) : Move request q p q p [] false 0
  | empty {q p} (h : pending q = []) : Move request q p q p [] false 1
  | add {q r x cap start p} (h : join cap start q x = some r) : Move request q p r p [x] false 0
  | receive {q r x p} (h : take q = some (x,r)) : Move request q p r .route [] false 1
  | decideJob {q x} (h : q.active = some x) (gen) (c : Option (Nat × α)) :
      Move request q .route q (route (request x) gen c) [] false 1
  | reject {q x} (h : q.active = some x) : Move request q .route q .reply [] false 1
  | planned {q x} (h : q.active = some x) (ok : Bool) :
      Move request q .plan q (if ok then .apply else .reply) [] false 1
  | applied {q x} (h : q.active = some x) : Move request q .apply q .reply [] false 1
  | answer {q x} (h : q.active = some x) : Move request q .reply (finish q) .route [] true 1

variable {request : α → ReqB}

/-- No nonempty concrete queue gets stuck in this protocol. The witness
uses a successful phase return, without assuming any eventual release. -/
theorem enabled (request : α → ReqB) (q : Queue α) (p : Phase)
    (gen : Option Nat) (candidate : Option (Nat × α)) (ok : Bool) :
    ∃ r t d, Move request q p r t [] d 1 := by
  cases h : q.active with
  | none =>
    cases w : q.waiting with
    | nil => exact ⟨_,_,_,.empty (by simp [pending,h,w])⟩
    | cons x xs =>
      have takeJob : take q = some (x, {q with active := some x, waiting := xs}) := by
        simp [take,h,w]
      exact ⟨_,_,_,.receive takeJob⟩
  | some x =>
    cases p with
    | route => exact ⟨_,_,_,.decideJob h gen candidate⟩
    | plan => exact ⟨_,_,_,.planned h ok⟩
    | apply => exact ⟨_,_,_,.applied h⟩
    | reply => exact ⟨_,_,_,.answer h⟩

theorem Move.tick {q r : Queue α} {p t a d k} (h : Move request q p r t a d k) : Tick q r a d := by
  cases h with
  | add h => exact .enqueue h
  | receive h => exact .select h
  | answer h => simpa [h] using Tick.release q
  | _ => exact .idle _

theorem Move.decrease {q r : Queue α} {p t a d k} (h : Move request q p r t a d k)
    (busy : pending q ≠ []) (stay : d = false) :
    pending r ≠ [] ∧ rank r t + k ≤ rank q p := by
  have ne : pending r ≠ [] := by rw [h.tick.project]; simp [stay,busy]
  refine ⟨ne,?_⟩
  cases h with
  | pause => simp
  | empty h => contradiction
  | add h => simp [rank,(joined h).2.2.1]
  | receive h =>
    have e := (take_pending h).2.1
    unfold take at h
    split at h <;> simp_all [rank,weight]
  | decideJob h gen c => unfold route; split <;> simp [rank,h,weight]
  | reject h => simp [rank,h,weight]
  | planned h ok => cases ok <;> simp [rank,h,weight]
  | applied h => simp [rank,h,weight]
  | answer => contradiction

structure Execution (α : Type) where
  request : α → ReqB
  state : Nat → Queue α
  phase : Nat → Phase
  arrivals : Nat → List α
  leaves : Nat → Bool
  pulses : Nat → Nat
  step : ∀ n, ∃ k, Move request (state n) (phase n) (state (n+1)) (phase (n+1))
    (arrivals n) (leaves n) k ∧ pulses (n+1) = pulses n + k

variable (e : Execution α)

def run : Run α where
  state := e.state
  arrivals := e.arrivals
  leaves := e.leaves
  step n := by obtain ⟨_,h,_⟩ := e.step n; exact h.tick

/-- With no release, every completed phase consumes one rank unit.
Arrivals cannot restore a unit. -/
theorem no_release (n j : Nat) (busy : pending (e.state n) ≠ [])
    (wait : ∀ k < j, e.leaves (n+k) ≠ true) :
    pending (e.state (n+j)) ≠ [] ∧
    e.pulses (n+j) + rank (e.state (n+j)) (e.phase (n+j)) ≤
      e.pulses n + rank (e.state n) (e.phase n) := by
  induction j with
  | zero => exact ⟨busy,Nat.le_refl _⟩
  | succ j ih =>
    obtain ⟨ne,le⟩ := ih (fun k hk => wait k (by omega))
    obtain ⟨k,m,h⟩ := e.step (n+j)
    obtain ⟨ne',l⟩ := m.decrease ne (by simpa using wait j (by omega))
    exact ⟨ne',by rw [show n + j.succ = n+j+1 by omega, h]; omega⟩

theorem five (n j : Nat) (busy : pending (e.state n) ≠ [])
    (work : e.pulses n + 5 ≤ e.pulses (n+j)) :
    ∃ k < j, e.leaves (n+k) = true := by
  apply Classical.byContradiction
  intro h
  have u := (no_release e n j busy (fun k hk d => h ⟨k,hk,d⟩)).2
  have bounds (q : Queue α) (p : Phase) : 0 < rank q p ∧ rank q p ≤ 5 := by
    unfold rank; split <;> cases p <;> decide
  have := (bounds (e.state n) (e.phase n)).2
  have := (bounds (e.state (n+j)) (e.phase (n+j))).1
  omega

theorem live (fair : ∀ n, ∃ j, e.pulses n < e.pulses (n+j))
    {n : Nat} {x : α} (inQueue : x ∈ pending (e.state n)) :
    ∃ m, n ≤ m ∧ e.phase m = .reply ∧ (e.state m).active = some x ∧
      e.state (m+1) = finish (e.state m) := by
  have service (i : Nat) (busy : pending (e.state i) ≠ []) : ∃ k, e.leaves (i+k) = true := by
    have many (b : Nat) : ∃ j, e.pulses i + b ≤ e.pulses (i+j) := by
      induction b with
      | zero => exact ⟨0,Nat.le_refl _⟩
      | succ b ih =>
        obtain ⟨j,h⟩ := ih
        obtain ⟨k,w⟩ := fair (i+j)
        exact ⟨j+k,by rw [← Nat.add_assoc i j k]; exact Nat.le_trans (Nat.succ_le_succ h) w⟩
    obtain ⟨j,w⟩ := many 5
    obtain ⟨k,_,d⟩ := five e i j busy w
    exact ⟨k,d⟩
  obtain ⟨m,l,f⟩ := QueueProgress.eventually_finishes (trace (run e)) service x n inQueue
  refine ⟨m,l,?_,active_of_leave (run e) f⟩
  have d : e.leaves m = true := f.2
  obtain ⟨_,h,_⟩ := e.step m
  rw [d] at h
  have lemma' {request : α → ReqB} {q r : Queue α} {p t a k} (h : Move request q p r t a true k) : p = .reply := by
    cases h; rfl
  exact lemma' h

theorem bounded_release {n cap start B : Nat} {x : α}
    (h : join cap start (e.state n) x = some (e.state (n+1)))
    (budget : ∀ i, e.pulses i < e.pulses (i+B)) :
    ∃ m, n+1 ≤ m ∧ m < n+1 + cap*(5*B) ∧
      (e.state m).active = some x ∧ e.state (m+1) = finish (e.state m) := by
  apply join_to_release (run e) h
  intro i busy
  apply five e i (5*B) busy
  have many (j : Nat) : e.pulses i + j ≤ e.pulses (i+j*B) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := budget (i+j*B)
      rw [Nat.succ_mul, ← Nat.add_assoc i (j*B) B]
      exact Nat.le_trans (Nat.succ_le_succ ih) this
  exact many 5

end Mochi.Remote.MappedWriter.Writer
