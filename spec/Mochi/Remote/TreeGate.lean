import Mochi.Remote.DaemonT
import Mochi.Remote.TextGate

/-! C27-R-tree-dup: admission on the actual main before and after the whole
candidate batch. This policy is separate from the existing planners: accepted
plans are identical; a refusal reaches neither WAL nor workspace actions. -/
namespace Mochi.Remote.TreeGate
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def tree (st : FState) : TreeK.TSnap :=
  ⟨(st.headView.get treePath).treeOps.toList⟩

def valid (st : FState) : Bool := (TreeK.flatten (tree st)).isSome

def allows (before after : FState) : Bool := !valid before || valid after

theorem allows_iff (before after : FState) :
    allows before after = true ↔ (valid before = true → valid after = true) := by
  unfold allows
  cases valid before <;> cases valid after <;> simp

/-- Only evaluated on refusal. Include every implicated inode and its last
known path, including duplicate placements and children of removed parents. -/
def treeClashes (before st : TreeK.TSnap) : List String :=
  let ops := st.ops
  (treeConflicts ops).eraseDups.map fun f =>
    s!"F{f} " ++ (match (lastPath ops (ops.length + 1) f).orElse (fun _ =>
        lastPath before.ops (before.ops.length + 1) f) with
      | some p => pathStr p
      | none => s!"(inode {f}, path unavailable)")

def clashes (before st : FState) : List String :=
  treeClashes (tree before) (tree st)

theorem clashes_nonempty (before st : FState) (h : valid st = false) :
    clashes before st ≠ [] := by
  intro hc
  have ht : treeConflicts (tree st).ops = [] := by
    simp only [clashes, treeClashes, List.map_eq_nil_iff] at hc
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f hf
    have hm := List.mem_eraseDups.mpr hf
    rw [hc] at hm
    cases hm
  have hf := treeConflicts_nil ht
  have hs : valid st = true := by
    unfold valid
    have ht' : (⟨(tree st).ops⟩ : TreeK.TSnap) = tree st := rfl
    rw [ht'] at hf
    rw [hf]
    rfl
  rw [h] at hs
  cases hs

def treeMessage (before st : TreeK.TSnap) : String :=
  "refused: this change would introduce directory-tree conflicts: " ++
    ", ".intercalate (treeClashes before st) ++
    ". Refresh this workspace on current main and retry; nothing was changed\n"

def message (before st : FState) : String := treeMessage (tree before) (tree st)

def reject (m : String) : Plan := ⟨none, [], .fail m⟩

/-- Admit the complete merged result, rather than the candidate's own snapshot.
The already-broken-base case is intentionally left to the separate repair rule. -/
def check (before after : FState) (p : Plan) : Plan :=
  if allows before after then p else reject (message before after)

theorem check_eq_old (before after : FState) (p : Plan)
    (h : valid before = true → valid after = true) : check before after p = p := by
  simp only [check, (allows_iff before after).2 h, ↓reduceIte]

theorem check_rejects (before after : FState) (p : Plan)
    (hb : valid before = true) (ha : valid after = false) :
    check before after p = reject (message before after) := by
  simp [check, allows, hb, ha]

theorem check_preserves (before after : FState)
    (h : allows before after = true) (hb : valid before = true) : valid after = true :=
  (allows_iff before after).1 h hb

theorem broken_base_permitted (before after : FState)
    (h : valid before = false) : allows before after = true := by
  simp [allows, h]

def invalidBatch (e : String) : Plan :=
  reject ("refused: candidate store failed validation: " ++ e ++
    ". Refresh this workspace on current main and retry; nothing was changed\n")

/-- Replaying only this batch uses the same state transition as SnapT.after.
No store bytes, event messages or client actions are performed here. -/
def guard (checked : Bool) (state : Except String FState) (p : Plan) : Plan :=
  if checked then
    match state, p.batch with
    | .ok before, some b =>
      if valid before then
        match before.extend b.objs b.recs with
        | .ok after => check before after p
        | .error e => invalidBatch e
      else p
    | .error e, some _ => reject ("refused: cannot validate the current main tree: " ++ e ++
        ". Refresh this workspace on current main and retry; nothing was changed\n")
    | _, _ => p
  else p

def checkedReq : Req → Bool
  | .agent cmd _ => TextGate.checked cmd
  | _ => false

def checkedReqB : ReqB → Bool
  | .agent cmd _ => TextGate.checked cmd
  | .other r => checkedReq r

theorem checkedReqB_eq (r : ReqB) : checkedReqB r = checkedReq r.toReq := by
  cases r <;> rfl

def guardB (r : ReqB) (S : SnapT) (p : Plan) : Plan :=
  guard (checkedReqB r) S.st p

theorem guard_unchecked (s : Except String FState) (p : Plan) : guard false s p = p := rfl

theorem guard_no_batch (c : Bool) (s : Except String FState) (p : Plan)
    (h : p.batch = none) : guard c s p = p := by
  cases c <;> cases s <;> simp [guard, h]

theorem missing_state_has_no_effects (e : String) (p : Plan) (b : Crash.Batch)
    (h : p.batch = some b) :
    (guard true (.error e) p).batch = none ∧
    (guard true (.error e) p).server = [] ∧
    (∃ m, (guard true (.error e) p).reply = .fail m) := by
  simp only [guard, ↓reduceIte, h, reject, and_self, true_and]
  exact ⟨_, rfl⟩

/-- The legacy server loads a state only for a selected request with a batch.
Reads, retries and old refusals do not pay for a second store load. -/
def guardLazy (c : Bool) (s : Thunk (Except String FState)) (p : Plan) : Plan :=
  if c then
    match p.batch with
    | none => p
    | some _ => guard true s.get p
  else p

theorem guardLazy_eq (c : Bool) (s : Thunk (Except String FState)) (p : Plan) :
    guardLazy c s p = guard c s.get p := by
  cases c
  · rfl
  · cases hp : p.batch with
    | none => simp only [guardLazy, ↓reduceIte, hp, guard_no_batch true s.get p hp]
    | some b => simp only [guardLazy, ↓reduceIte, hp]

theorem guard_broken_base (c : Bool) (st : FState) (p : Plan)
    (h : valid st = false) : guard c (.ok st) p = p := by
  cases c <;> cases hp : p.batch <;> simp [guard, hp, h]

/-- Conditional full-plan equality: bytes, ordered events and reply all agree
with the old planner whenever the new admission condition holds. -/
theorem guard_eq_old (st after : FState) (b : Crash.Batch) (p : Plan)
    (hp : p.batch = some b) (he : st.extend b.objs b.recs = .ok after)
    (ha : valid st = true → valid after = true) : guard true (.ok st) p = p := by
  simp only [guard, ↓reduceIte, hp]
  split
  · simp only [he, check_eq_old st after p ha]
  · rfl

theorem guard_rejects (st after : FState) (b : Crash.Batch) (p : Plan)
    (hp : p.batch = some b) (he : st.extend b.objs b.recs = .ok after)
    (hb : valid st = true) (ha : valid after = false) :
    guard true (.ok st) p = reject (message st after) := by
  simp only [guard, ↓reduceIte, hp, hb, he, check_rejects st after p hb ha]

theorem rejected_has_no_effects (st after : FState) (b : Crash.Batch) (p : Plan)
    (hp : p.batch = some b) (he : st.extend b.objs b.recs = .ok after)
    (hb : valid st = true) (ha : valid after = false) :
    (guard true (.ok st) p).batch = none ∧
    (guard true (.ok st) p).server = [] ∧
    (guard true (.ok st) p).reply = .fail (message st after) := by
  rw [guard_rejects st after b p hp he hb ha]
  exact ⟨rfl, rfl, rfl⟩

/-- Any accepted batch from a clean main has a loadable, flattenable result. -/
theorem accepted_preserves_tree (st : FState) (p : Plan) (b : Crash.Batch)
    (hb : valid st = true) (ha : (guard true (.ok st) p).batch = some b) :
    ∃ after, st.extend b.objs b.recs = .ok after ∧ valid after = true := by
  cases hp : p.batch with
  | none => simp [guard, hp] at ha
  | some b0 =>
    cases he : st.extend b0.objs b0.recs with
    | error e => simp [guard, hp, hb, he, invalidBatch, reject] at ha
    | ok after =>
      by_cases hv : valid after = true
      · have hp' : guard true (.ok st) p = p := guard_eq_old st after b0 p hp he (fun _ => hv)
        rw [hp', hp] at ha
        cases ha
        exact ⟨after, he, hv⟩
      · have hf : valid after = false := Bool.eq_false_iff.mpr hv
        rw [guard_rejects st after b0 p hp he hb hf] at ha
        cases ha

/-- The admission replay is exactly the machine's published post-state. -/
theorem after_state (S : SnapT) (p : Plan) (st : FState) (b : Crash.Batch)
    (hs : S.st = .ok st) (hp : p.batch = some b) :
    (S.after p).st = st.extend b.objs b.recs := by
  simp only [SnapT.after, hp, SnapT.extendBy, hs, Except.bind]

theorem guardB_preserves_tree (r : ReqB) (S : SnapT) (p : Plan) (st : FState)
    (b : Crash.Batch) (hr : checkedReqB r = true) (hs : S.st = .ok st)
    (hb : valid st = true) (ha : (guardB r S p).batch = some b) :
    ∃ after, (S.after (guardB r S p)).st = .ok after ∧ valid after = true := by
  have hg : guardB r S p = guard true (.ok st) p := by simp only [guardB, hr, hs]
  obtain ⟨after, he, hv⟩ := accepted_preserves_tree st p b hb (hg ▸ ha)
  exact ⟨after, (after_state S (guardB r S p) st b hs ha).trans he, hv⟩

/-- A rejected plan takes the reply branch immediately, before recv/WAL begin. -/
theorem rejected_wait (mk : Nat → ReqB → SnapT → Plan) (c : Crash.Ctl)
    (S : SnapT) (k : Crash.Batch → Crash.Ctl)
    (hw : Crash.walNext c = .recv k) (now : Nat) (r : ReqB)
    (h : (mk now r S).batch = none) :
    dNextT mk (.wal c (some S) none false) = .wait (fun x =>
      let p := mk x.1 x.2 S
      match p.batch with
      | none => .reply p S (.wal c (some S) none false)
      | some _ => .wal c (some S) (some p) false) ∧
    (let p := mk now r S
     match p.batch with
     | none => DStateT.reply p S (.wal c (some S) none false)
     | some _ => .wal c (some S) (some p) false) =
      .reply (mk now r S) S (.wal c (some S) none false) := by
  constructor
  · simp only [dNextT, hw]
    rfl
  · simp only [h]

#print axioms accepted_preserves_tree
#print axioms guard_eq_old
#print axioms rejected_has_no_effects
#print axioms after_state
#print axioms guardB_preserves_tree
#print axioms clashes_nonempty
#print axioms rejected_wait
#print axioms missing_state_has_no_effects
end Mochi.Remote.TreeGate
