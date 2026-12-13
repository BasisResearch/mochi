import Mochi.Remote.RepairGate
import Mochi.Remote.TreeOpEq

/-! Exact directory-graph validation retained between attempts. A new landing
that leaves a view's directory graph unchanged requires only the exact-key
check. Rejected and incomplete graphs are retained with the same contract. -/
namespace Mochi.Remote.TreeGuardMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure Entry where
  ops : Array Tree.Op
  clean : Bool

abbrev Memo := List Entry

def Sound (m : Memo) : Prop := ∀ e ∈ m, e.clean = (TreeK.flatten ⟨e.ops.toList⟩).isSome

theorem empty_sound : Sound [] := by simp [Sound]

/-- Pointer identity is only an equality shortcut; the fallback compares every field. -/
@[inline] def same (a b : Array Tree.Op) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (fun h => by subst h; exact decide_eq_true rfl)

theorem same_eq {a b : Array Tree.Op} (h : same a b = true) : a = b := by
  exact of_decide_eq_true h

def treeArray (st : FState) : Array Tree.Op := (st.headView.get treePath).treeOps

def baseArray (st : FState) : Base → Option (Array Tree.Op)
  | .change n => if st.mainSet.contains n then some ((st.changeView n).get treePath).treeOps else none
  | .head fr => if fr = st.frontier then some (treeArray st) else none

theorem baseArray_eq (st : FState) (base : Base) :
    (baseArray st base).map (fun a => (⟨a.toList⟩ : TreeK.TSnap)) = RepairGate.baseTree st base := by
  cases base <;> simp only [baseArray, RepairGate.baseTree]
  all_goals split <;> rfl

/-- Keys are references to immutable input arrays. The transport sends only
answers for keys captured by the parent, never copies of operation pasts. -/
def add (e : Entry) (m : Memo) : Memo := (e :: m).take 4

theorem add_sound {m : Memo} (h : Sound m) {e : Entry}
    (he : e.clean = (TreeK.flatten ⟨e.ops.toList⟩).isSome) : Sound (add e m) := by
  intro a ha
  have hm := List.mem_of_mem_take ha
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact he
  · exact h a hm

def get (m : Memo) (t : Array Tree.Op) : Bool × Memo :=
  match m.find? (fun e => same e.ops t) with
  | some e => (e.clean, m)
  | none =>
    let clean := (TreeK.flatten ⟨t.toList⟩).isSome
    (clean, add ⟨t, clean⟩ m)

theorem get_eq {m : Memo} (h : Sound m) (t : Array Tree.Op) : (get m t).1 = (TreeK.flatten ⟨t.toList⟩).isSome := by
  unfold get
  split
  · next e he =>
    have hk : e.ops = t := same_eq (List.find?_some (p := fun q : Entry => same q.ops t) he)
    simpa only [hk] using h e (List.mem_of_find?_eq_some he)
  · rfl

theorem get_sound {m : Memo} (h : Sound m) (t : Array Tree.Op) : Sound (get m t).2 := by
  unfold get
  split
  · exact h
  · exact add_sound h rfl

/-- The clean-base tree gate with repeated validations served from the memo. -/
def treeGuard (m : Memo) (checked : Bool) (state : Except String FState) (p : Plan) : Plan × Memo :=
  if checked then
    match state, p.batch with
    | .ok before, some b =>
      let vb := get m (treeArray before)
      if vb.1 then
        match before.extend b.objs b.recs with
        | .ok after =>
          let va := get vb.2 (treeArray after)
          (if va.1 then p else TreeGate.reject (TreeGate.message before after), va.2)
        | .error e => (TreeGate.reject ("refused: candidate store failed validation: " ++ e ++
            ". Refresh this workspace on current main and retry; nothing was changed\n"), vb.2)
      else (p, vb.2)
    | .error e, some _ => (TreeGate.reject ("refused: cannot validate the current main tree: " ++ e ++
        ". Refresh this workspace on current main and retry; nothing was changed\n"), m)
    | _, _ => (p, m)
  else (p, m)

theorem get_get_eq {m : Memo} (h : Sound m) (t u : Array Tree.Op) :
    (get (get m t).2 u).1 = (TreeK.flatten ⟨u.toList⟩).isSome := get_eq (get_sound h t) u

theorem treeGuard_eq {m : Memo} (h : Sound m) (checked : Bool) (state : Except String FState) (p : Plan) :
    (treeGuard m checked state p).1 = TreeGate.guard checked state p := by
  unfold treeGuard TreeGate.guard TreeGate.check TreeGate.allows TreeGate.valid TreeGate.tree treeArray
  dsimp only
  simp only [get_eq h, get_get_eq h]
  repeat first | rfl | dsimp only | (split <;> try simp_all only
    [get_eq h, get_get_eq h, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, ↓reduceIte])

theorem treeGuard_sound {m : Memo} (h : Sound m) (checked : Bool) (state : Except String FState) (p : Plan) :
    Sound (treeGuard m checked state p).2 := by
  unfold treeGuard
  repeat first | exact h | apply get_sound | dsimp only | (split <;> try simp_all only)

/-- The dirty-base branch retains coverage and load validation in their order. -/
def repair (m : Memo) (st : FState) (base : Base) (p : Plan) : Plan × Memo :=
  match p.batch with
  | none => (p, m)
  | some b =>
    if RepairGate.covers st base then
      match st.extend b.objs b.recs with
      | .ok after =>
        let va := get m (treeArray after)
        (if va.1 then p else TreeGate.reject (RepairGate.invalidMessage st after), va.2)
      | .error e => (RepairGate.unavailable e, m)
    else (TreeGate.reject (RepairGate.movedMessage st base), m)

theorem repair_eq {m : Memo} (h : Sound m) (st : FState) (base : Base) (p : Plan) :
    (repair m st base p).1 = RepairGate.repair st base p := by
  unfold repair RepairGate.repair
  simp only [get_eq h, TreeGate.valid, TreeGate.tree, treeArray]
  repeat first | rfl | dsimp only | (split <;> try simp_all only)

theorem repair_sound {m : Memo} (h : Sound m) (st : FState) (base : Base) (p : Plan) :
    Sound (repair m st base p).2 := by
  unfold repair
  repeat first | exact h | apply get_sound h | dsimp only | (split <;> try simp_all only)

def guard (m : Memo) (checked : Bool) (base : Option Base) (state : Except String FState) (p : Plan) : Plan × Memo :=
  if checked then
    match p.batch with
    | none => (p, m)
    | some _ =>
      match state, base with
      | .ok st, some b =>
        match baseArray st b with
        | some t =>
          let vb := get m t
          if vb.1 then treeGuard vb.2 true state p else repair vb.2 st b p
        | none => (RepairGate.unavailable "selected snapshot is unavailable or the captured head moved", m)
      | .error e, _ => (RepairGate.unavailable e, m)
      | _, none => (RepairGate.unavailable "no encoded workspace base", m)
  else (p, m)

theorem treeGuard_get_eq {m : Memo} (h : Sound m) (t : Array Tree.Op)
    (checked : Bool) (state : Except String FState) (p : Plan) :
    (treeGuard (get m t).2 checked state p).1 = TreeGate.guard checked state p :=
  treeGuard_eq (get_sound h t) checked state p

theorem repair_get_eq {m : Memo} (h : Sound m) (t : Array Tree.Op)
    (st : FState) (base : Base) (p : Plan) :
    (repair (get m t).2 st base p).1 = RepairGate.repair st base p :=
  repair_eq (get_sound h t) st base p

theorem guard_eq {m : Memo} (h : Sound m) (checked : Bool) (base : Option Base) (state : Except String FState) (p : Plan) :
    (guard m checked base state p).1 = RepairGate.guard checked base state p := by
  unfold guard RepairGate.guard
  simp only [← baseArray_eq]
  try dsimp only
  repeat first | rfl | dsimp only |
    (split <;> try simp_all only [get_eq h, treeGuard_get_eq h, repair_get_eq h, Option.map_none, Option.map_some])

theorem guard_sound {m : Memo} (h : Sound m) (checked : Bool) (base : Option Base) (state : Except String FState) (p : Plan) :
    Sound (guard m checked base state p).2 := by
  unfold guard
  repeat first | exact h | apply treeGuard_sound (get_sound h _) |
    apply repair_sound (get_sound h _) | dsimp only | (split <;> try simp_all only)

/-- Answers are sent for a fixed list of parent-owned input arrays. -/
def answers (m : Memo) (ctx : List (Array Tree.Op)) : List (Option Bool) :=
  ctx.map fun a => (m.find? fun e => same e.ops a).map (·.clean)

def restore : List (Array Tree.Op) → List (Option Bool) → Memo
  | a :: as, v :: vs => match v with
    | some b => ⟨a, b⟩ :: restore as vs
    | none => restore as vs
  | _, _ => []

theorem restore_answers_sound {m : Memo} (h : Sound m) (ctx : List (Array Tree.Op)) :
    Sound (restore ctx (answers m ctx)) := by
  induction ctx with
  | nil => exact empty_sound
  | cons a as ih =>
    unfold answers
    simp only [List.map_cons]
    cases hf : m.find? (fun e => same e.ops a) with
    | none => exact ih
    | some e =>
      have he : e.ops = a := same_eq (List.find?_some (p := fun q : Entry => same q.ops a) hf)
      have hc : e.clean = (TreeK.flatten ⟨a.toList⟩).isSome := by
        rw [← he]; exact h e (List.mem_of_find?_eq_some hf)
      intro q hq
      simp only [Option.map_some, restore, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hc
      · exact ih q hq

theorem take_sound {m : Memo} (h : Sound m) (n : Nat) : Sound (m.take n) :=
  fun e he => h e (List.mem_of_mem_take he)

#print axioms guard_eq
#print axioms guard_sound
#print axioms restore_answers_sound
end Mochi.Remote.TreeGuardMemo
