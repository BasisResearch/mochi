import Mochi.Remote.TreeGate

/-! Admission for repairs whose selected workspace base has a dirty tree.
The encoded base, not the new candidate's dependencies, supplies the context.
All checks use the pinned snapshot and precede the existing WAL protocol. -/
namespace Mochi.Remote.RepairGate
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- Self plus strict ancestors, as used by the loaded snapshot generator. -/
def sees (st : FState) (tip m : ChangeId) : Bool :=
  tip == m || (st.env.anc.getD tip {}).contains m

def contains (st : FState) : Base → ChangeId → Bool
  | .change n, m => sees st n m
  | .head fr, m => fr.any (fun n => sees st n m)

/-- Scan actual main: no frontier-closure invariant is needed by this check. -/
def covers (st : FState) (base : Base) : Bool :=
  st.main.toList.all (contains st base)

def Covers (st : FState) (base : Base) : Prop :=
  ∀ m ∈ st.main.toList, contains st base m = true

theorem covers_iff (st : FState) (base : Base) : covers st base = true ↔ Covers st base := by
  simp only [covers, Covers, List.all_eq_true]

/-- Direct full-main coverage is exactly self plus the selected base ancestors. -/
theorem covers_numbered_iff (st : FState) (n : ChangeId) :
    covers st (.change n) = true ↔
      ∀ m ∈ st.main.toList, m = n ∨ m ∈ st.env.anc.getD n {} := by
  simp only [covers_iff, Covers, contains, sees, Bool.or_eq_true, beq_iff_eq,
    Std.TreeSet.contains_iff_mem]
  constructor <;> intro h m hm <;> simpa only [eq_comm] using h m hm

/-- The existing store invariant identifies a current head frontier's full
context. This is not assumed for an arbitrary stale captured frontier. -/
theorem current_head_covered (st : FState) (I : st.Inv) : covers st (.head st.frontier) = true := by
  apply (covers_iff st _).2
  intro m hm
  obtain ⟨f, hf, hmf⟩ := I.cover m hm
  apply List.any_eq_true.mpr
  refine ⟨f, hf, ?_⟩
  simp only [sees, Bool.or_eq_true, beq_iff_eq, Std.TreeSet.contains_iff_mem]
  rcases hmf with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

/-- Exactly the snapshot selected by `baseOn`: a numbered snapshot, or the
current head only when its captured frontier still matches. Missing state fails
closed rather than treating an empty fallback map as a valid base. -/
def baseTree (st : FState) : Base → Option TreeK.TSnap
  | .change n => if st.mainSet.contains n then
      some ⟨((st.changeView n).get treePath).treeOps.toList⟩ else none
  | .head fr => if fr = st.frontier then some (TreeGate.tree st) else none

theorem numbered_tree (st : FState) (n : ChangeId) (h : st.mainSet.contains n = true) :
    baseTree st (.change n) = some ⟨((st.changeView n).get treePath).treeOps.toList⟩ := by
  simp only [baseTree, h, ↓reduceIte]

theorem current_head_tree (st : FState) :
    baseTree st (.head st.frontier) = some (TreeGate.tree st) := by simp [baseTree]

def baseReq : Req → Option Base
  | .agent cmd inp => if TextGate.checked cmd then Base.parse inp.base else none
  | _ => none

def baseReqB : ReqB → Option Base
  | .agent cmd inp => if TextGate.checked cmd then Base.parse (bl inp.base) else none
  | .other r => baseReq r

theorem baseReqB_eq (r : ReqB) : baseReqB r = baseReq r.toReq := by
  cases r <;> rfl

def movedPrefix : String := "refused: dirty-tree repair base is behind current main"

def movedTreeMessage (tree : TreeK.TSnap) (base : Base) (unseen : List ChangeId) : String :=
  movedPrefix ++ " (base " ++ (Base.render base).trimAscii.toString ++ "; unseen changes " ++
    ", ".intercalate (unseen.map toString) ++
    "; current tree conflicts " ++ ", ".intercalate (TreeGate.treeClashes tree tree) ++
    "). Refresh to head and retry; nothing was changed\n"

def movedMessage (st : FState) (base : Base) : String :=
  movedTreeMessage (TreeGate.tree st) base (st.main.toList.filter fun m => !contains st base m)

def invalidTreeMessage (before after : TreeK.TSnap) : String :=
  "refused: dirty-tree repair must produce a flattenable directory tree: " ++
    ", ".intercalate (TreeGate.treeClashes before after) ++
    ". Refresh to head and retry; nothing was changed\n"

def invalidMessage (before after : FState) : String :=
  invalidTreeMessage (TreeGate.tree before) (TreeGate.tree after)

def unavailable (why : String) : Plan := TreeGate.reject
  ("refused: cannot validate the dirty-tree repair base or result: " ++ why ++
    ". Refresh to head and retry; nothing was changed\n")

/-- Only called for an unflattenable selected base. Coverage is checked before
replaying a potentially large rejected batch. -/
def repair (st : FState) (base : Base) (p : Plan) : Plan :=
  match p.batch with
  | none => p
  | some b =>
    if covers st base then
      match st.extend b.objs b.recs with
      | .ok after => if TreeGate.valid after then p else TreeGate.reject (invalidMessage st after)
      | .error e => unavailable e
    else TreeGate.reject (movedMessage st base)

/-- Retain 732 for ordinary clean-base plans; strengthen only dirty-base repairs.
Batchless refusals, reads and recognized retries remain byte-identical. -/
def guard (checked : Bool) (base : Option Base) (state : Except String FState) (p : Plan) : Plan :=
  if checked then
    match p.batch with
    | none => p
    | some _ =>
      match state, base with
      | .ok st, some b =>
        match baseTree st b with
        | some t => if (TreeK.flatten t).isSome then TreeGate.guard true state p else repair st b p
        | none => unavailable "selected snapshot is unavailable or the captured head moved"
      | .error e, _ => unavailable e
      | _, none => unavailable "no encoded workspace base"
  else p

def guardB (r : ReqB) (S : SnapT) (p : Plan) : Plan :=
  guard (TreeGate.checkedReqB r) (baseReqB r) S.st p

def guardLazy (c : Bool) (base : Option Base) (s : Thunk (Except String FState)) (p : Plan) : Plan :=
  if c then match p.batch with
    | none => p
    | some _ => guard true base s.get p
  else p

theorem guardLazy_eq (c : Bool) (base : Option Base) (s : Thunk (Except String FState)) (p : Plan) :
    guardLazy c base s p = guard c base s.get p := by
  cases c <;> cases hp : p.batch <;> simp [guardLazy, guard, hp]

theorem guard_no_batch (c base state p) (hp : p.batch = none) : guard c base state p = p := by
  cases c <;> simp [guard, hp]

theorem guard_missing_state (base : Option Base) (e : String) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) : guard true base (.error e) p = unavailable e := by
  simp only [guard, hp, ↓reduceIte]

theorem guard_unchecked (base state p) : guard false base state p = p := rfl

theorem repair_eq_old (st after : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) (hc : Covers st base)
    (he : st.extend b.objs b.recs = .ok after) (hv : TreeGate.valid after = true) :
    repair st base p = p := by
  simp only [repair, hp, (covers_iff st base).2 hc, ↓reduceIte, he, hv]

theorem repair_stale (st : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) (hc : covers st base = false) :
    repair st base p = TreeGate.reject (movedMessage st base) := by simp [repair, hp, hc]

theorem repair_partial (st after : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) (hc : covers st base = true)
    (he : st.extend b.objs b.recs = .ok after) (hv : TreeGate.valid after = false) :
    repair st base p = TreeGate.reject (invalidMessage st after) := by simp [repair, hp, hc, he, hv]

/-- An admitted dirty-base plan covers every already-landed change and produces
an actually loadable, flattenable merged result. No well-formedness axiom is added. -/
theorem repair_sound (st : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (ha : (repair st base p).batch = some b) :
    Covers st base ∧ ∃ after, st.extend b.objs b.recs = .ok after ∧ TreeGate.valid after = true := by
  cases hp : p.batch with
  | none => simp [repair, hp] at ha
  | some b0 =>
    cases hc : covers st base
    · simp [repair, hp, hc, TreeGate.reject] at ha
    · cases he : st.extend b0.objs b0.recs with
      | error e => simp [repair, hp, hc, he, unavailable, TreeGate.reject] at ha
      | ok after =>
        cases hv : TreeGate.valid after
        · simp [repair, hp, hc, he, hv, TreeGate.reject] at ha
        · have eq := repair_eq_old st after base p b0 hp ((covers_iff st base).1 hc) he hv
          rw [eq, hp] at ha
          cases ha
          exact ⟨(covers_iff st base).1 hc, after, he, hv⟩

theorem guard_clean_base (st : FState) (base : Base) (t : TreeK.TSnap) (p : Plan)
    (ht : baseTree st base = some t) (hv : (TreeK.flatten t).isSome = true) :
    guard true (some base) (.ok st) p = TreeGate.guard true (.ok st) p := by
  cases hp : p.batch with
  | none => simp [guard, hp, TreeGate.guard_no_batch true (.ok st) p hp]
  | some b => simp [guard, hp, ht, hv]

theorem guard_dirty_base (st : FState) (base : Base) (t : TreeK.TSnap) (p : Plan)
    (ht : baseTree st base = some t) (hv : (TreeK.flatten t).isSome = false) :
    guard true (some base) (.ok st) p = repair st base p := by
  cases hp : p.batch <;> simp [guard, repair, hp, ht, hv]

/-- Full-plan equality on admission, including the ordered events/client writes. -/
theorem guard_eq_old (st after : FState) (base : Base) (t : TreeK.TSnap)
    (p : Plan) (b : Crash.Batch) (hp : p.batch = some b)
    (ht : baseTree st base = some t) (he : st.extend b.objs b.recs = .ok after)
    (hm : TreeGate.valid st = true → TreeGate.valid after = true)
    (hd : (TreeK.flatten t).isSome = false → Covers st base ∧ TreeGate.valid after = true) :
    guard true (some base) (.ok st) p = p := by
  cases hv : (TreeK.flatten t).isSome
  · rw [guard_dirty_base st base t p ht hv]
    exact repair_eq_old st after base p b hp (hd hv).1 he (hd hv).2
  · rw [guard_clean_base st base t p ht hv]
    exact TreeGate.guard_eq_old st after b p hp he hm

/-- Relate the admitted repair to the same post-state the serial machine publishes.
The existing generation recheck selects this guard again on a changed snapshot. -/
theorem accepted_dirty_base (S : SnapT) (st : FState) (base : Base) (t : TreeK.TSnap)
    (p : Plan) (b : Crash.Batch) (hs : S.st = .ok st)
    (ht : baseTree st base = some t) (hv : (TreeK.flatten t).isSome = false)
    (ha : (guard true (some base) S.st p).batch = some b) :
    Covers st base ∧ ∃ after,
      (S.after (guard true (some base) S.st p)).st = .ok after ∧ TreeGate.valid after = true := by
  have hg : guard true (some base) S.st p = repair st base p := by
    rw [hs, guard_dirty_base st base t p ht hv]
  obtain ⟨hc, after, he, hafter⟩ := repair_sound st base p b (hg ▸ ha)
  exact ⟨hc, after, (TreeGate.after_state S _ st b hs ha).trans he, hafter⟩

theorem guardB_accepted_dirty (r : ReqB) (S : SnapT) (st : FState)
    (base : Base) (t : TreeK.TSnap) (p : Plan) (b : Crash.Batch)
    (hr : TreeGate.checkedReqB r = true) (hb : baseReqB r = some base)
    (hs : S.st = .ok st) (ht : baseTree st base = some t)
    (hv : (TreeK.flatten t).isSome = false) (ha : (guardB r S p).batch = some b) :
    Covers st base ∧ ∃ after, (S.after (guardB r S p)).st = .ok after ∧ TreeGate.valid after = true := by
  have hg : guardB r S p = guard true (some base) S.st p := by simp only [guardB, hr, hb]
  rw [hg] at ha ⊢
  exact accepted_dirty_base S st base t p b hs ht hv ha

/-- Every newly refused plan carries no batch, event writes or client actions. -/
theorem stale_has_no_effects (st : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) (hc : covers st base = false) :
    (repair st base p).batch = none ∧ (repair st base p).server = [] ∧
    (repair st base p).reply = .fail (movedMessage st base) := by
  rw [repair_stale st base p b hp hc]
  exact ⟨rfl, rfl, rfl⟩

theorem partial_has_no_effects (st after : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) (hc : covers st base = true)
    (he : st.extend b.objs b.recs = .ok after) (hv : TreeGate.valid after = false) :
    (repair st base p).batch = none ∧ (repair st base p).server = [] ∧
    (repair st base p).reply = .fail (invalidMessage st after) := by
  rw [repair_partial st after base p b hp hc he hv]
  exact ⟨rfl, rfl, rfl⟩

theorem unavailable_has_no_effects (why : String) :
    (unavailable why).batch = none ∧ (unavailable why).server = [] ∧
    ∃ m, (unavailable why).reply = .fail m := ⟨rfl, rfl, _, rfl⟩

/-- An intervening unseen landing invalidates a previously covered repair. -/
theorem unseen_refuses (st : FState) (base : Base) (p : Plan) (b : Crash.Batch)
    (hp : p.batch = some b) (m : ChangeId) (hm : m ∈ st.main.toList)
    (hu : contains st base m = false) :
    repair st base p = TreeGate.reject (movedMessage st base) := by
  apply repair_stale st base p b hp
  apply Bool.eq_false_iff.mpr
  intro hc
  have h := (covers_iff st base).1 hc m hm
  rw [hu] at h
  cases h

/-- Reserved diagnostic tag; it never changes admission or the batch. -/
def movedReply : Resp → Bool
  | .fail m => m.startsWith movedPrefix
  | _ => false

def repeatNote (n : Nat) : Resp → Resp
  | r@(.fail m) => if movedReply r && n ≥ 2 then .fail
      (m ++ s!"This workspace's dirty-tree repair has been refused {n} times because main moved beyond its base. Refresh to head and retry.\n") else r
  | r => r

theorem repeatNote_no_actions (n : Nat) (m : String) : ∃ msg, repeatNote n (.fail m) = .fail msg := by
  simp only [repeatNote]
  split <;> exact ⟨_, rfl⟩

#print axioms guardB_accepted_dirty
#print axioms guard_missing_state
#print axioms guard_no_batch
#print axioms guardLazy_eq
#print axioms covers_numbered_iff
#print axioms current_head_covered
#print axioms stale_has_no_effects
#print axioms partial_has_no_effects
#print axioms unavailable_has_no_effects
#print axioms unseen_refuses
#print axioms covers_iff
#print axioms guard_eq_old
#print axioms repair_sound
#print axioms accepted_dirty_base
#print axioms repeatNote_no_actions
end Mochi.Remote.RepairGate
