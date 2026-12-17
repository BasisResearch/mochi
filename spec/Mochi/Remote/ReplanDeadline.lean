import Mochi.Remote.ParallelPlan

/-! The shell may refuse a planning attempt before entering the durable machine.
An accepted current-snapshot plan still takes exactly the old waiting step.
Clock readings and child termination retain the existing shell/transport boundary. -/
namespace Mochi.Remote.ReplanDeadline

def remaining (start budget now : Nat) : Nat := budget - (now - start)

def retryBudget (budget : Nat) : Nat := min budget 10000

theorem remaining_le (start budget now : Nat) : remaining start budget now ≤ budget := by
  exact Nat.sub_le _ _

theorem expired (start budget now : Nat) (h : start + budget ≤ now) :
    remaining start budget now = 0 := by
  unfold remaining
  omega

theorem retryBudget_le (budget : Nat) : retryBudget budget ≤ budget := Nat.min_le_left _ _

theorem retryBudget_bounded (budget : Nat) : retryBudget budget ≤ 10000 := Nat.min_le_right _ _

/-- A result that misses its deadline has no transition into the WAL machine. -/
def enter (start budget now : Nat) (s : DStateT) (n : Nat) (req : ReqB)
    (p : Option Plan) : Option DStateT :=
  if remaining start budget now = 0 then none
  else p.bind fun value => waitStep (dNextT (fun _ _ _ => value) s) (n, req)

theorem expired_no_step (start budget now : Nat) (s : DStateT) (n : Nat) (req : ReqB)
    (p : Option Plan) (h : start + budget ≤ now) : enter start budget now s n req p = none := by
  simp only [enter, expired start budget now h, ↓reduceIte]

theorem unavailable_no_step (start budget now : Nat) (s : DStateT) (n : Nat) (req : ReqB) :
    enter start budget now s n req none = none := by
  simp [enter]

/-- The request supplied to a constant planner cannot change its machine step.
Thus preparation can stay in the child; the parent need not force a reload merely
to repeat the child's resolve-read preprocessing. -/
theorem constant_request_eq {s : DStateT} {S : SnapT}
    (hs : planSnapT s = some S) (n : Nat) (req prepared : ReqB) (p : Plan) :
    waitStep (dNextT (fun _ _ _ => p) s) (n, req) =
      waitStep (dNextT (fun _ _ _ => p) s) (n, prepared) := by
  match s, hs with
  | .wal c (some S1) none begun, hs =>
    simp only [planSnapT] at hs
    cases hw : Mochi.Crash.walNext c with
    | recv k => simp only [dNextT, hw, waitStep]
    | _ => rw [hw] at hs; cases hs

theorem accepted_eq {old : Nat → ReqB → SnapT → Plan} {s : DStateT} {S : SnapT}
    (hs : planSnapT s = some S) (start budget clock n : Nat) (req prepared : ReqB)
    (p : Plan) (hp : p = old n prepared S)
    (ht : remaining start budget clock ≠ 0) :
    enter start budget clock s n req (some p) = waitStep (dNextT old s) (n, prepared) := by
  simp only [enter, ht, ↓reduceIte, Option.bind_some]
  rw [constant_request_eq hs n req prepared p, hp]
  exact waitStep_const hs n prepared

#print axioms remaining_le
#print axioms expired
#print axioms retryBudget_le
#print axioms retryBudget_bounded
#print axioms expired_no_step
#print axioms unavailable_no_step
#print axioms constant_request_eq
#print axioms accepted_eq
/-- Retiring a parent attempt admits exactly its original value if it was not
claimed by the watchdog and finished before the attempt's deadline. -/
def completion (refused : Option String) (elapsed budget : Nat) (value : α) : Except String α :=
  match refused with
  | some why => .error why
  | none => if elapsed >= budget then .error "time" else .ok value

theorem completion_eq (refused : Option String) (elapsed budget : Nat) (value : α) :
    completion refused elapsed budget value =
      match refused with
      | some why => .error why
      | none => if elapsed >= budget then .error "time" else .ok value := rfl

theorem completion_accepted (elapsed budget : Nat) (value : α) (h : elapsed < budget) :
    completion none elapsed budget value = .ok value := by
  simp [completion, Nat.not_le_of_lt h]

theorem completion_refused (why : String) (elapsed budget : Nat) (value : α) :
    completion (some why) elapsed budget value = .error why := rfl

theorem completion_expired (elapsed budget : Nat) (value : α) (h : budget ≤ elapsed) :
    completion none elapsed budget value = .error "time" := by
  simp [completion, h]

/-- Admission/lane waits precede the attempt start and do not consume its budget. -/
theorem remaining_queue_independent (start budget now wait : Nat) :
    remaining (start + wait) budget (now + wait) = remaining start budget now := by
  have h : now + wait - (start + wait) = now - start := by omega
  simp only [remaining, h]

#print axioms completion_eq
#print axioms completion_accepted
#print axioms completion_refused
#print axioms completion_expired
#print axioms remaining_queue_independent

end Mochi.Remote.ReplanDeadline
