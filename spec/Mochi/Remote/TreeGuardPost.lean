import Mochi.Remote.TreeGuardMemo

/-! Reuse an exactly certified candidate state in directory admission. All
coverage, flattenability, rejection messages and memo entries remain equal. -/
namespace Mochi.Remote.TreeGuardPost
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open TreeGuardMemo

def Known (before : FState) (p : Plan) (after : FState) : Prop :=
  ∀ b, p.batch = some b → before.extend b.objs b.recs = .ok after

def treeGuard (m : Memo) (checked : Bool) (before : FState) (p : Plan) (after : FState) : Plan × Memo :=
  if checked then
    match p.batch with
    | some _ =>
      let vb := get m (treeArray before)
      if vb.1 then
        let va := get vb.2 (treeArray after)
        (if va.1 then p else TreeGate.reject (TreeGate.message before after),va.2)
      else (p,vb.2)
    | none => (p,m)
  else (p,m)

theorem treeGuard_eq (m : Memo) (checked : Bool) (before : FState) (p : Plan) (after : FState)
    (h : Known before p after) :
    treeGuard m checked before p after = TreeGuardMemo.treeGuard m checked (.ok before) p := by
  unfold treeGuard TreeGuardMemo.treeGuard
  cases hb : p.batch with
  | none => cases checked <;> rfl
  | some b => simp only [h b hb]

def repair (m : Memo) (before : FState) (base : Base) (p : Plan) (after : FState) : Plan × Memo :=
  match p.batch with
  | none => (p,m)
  | some _ =>
    if RepairGate.covers before base then
      let va := get m (treeArray after)
      (if va.1 then p else TreeGate.reject (RepairGate.invalidMessage before after),va.2)
    else (TreeGate.reject (RepairGate.movedMessage before base),m)

theorem repair_eq (m : Memo) (before : FState) (base : Base) (p : Plan) (after : FState)
    (h : Known before p after) :
    repair m before base p after = TreeGuardMemo.repair m before base p := by
  unfold repair TreeGuardMemo.repair
  cases hb : p.batch with
  | none => rfl
  | some b => simp only [h b hb]

def guard (m : Memo) (checked : Bool) (base : Option Base) (before : FState) (p : Plan)
    (after : FState) : Plan × Memo :=
  if checked then
    match p.batch with
    | none => (p,m)
    | some _ =>
      match base with
      | some b =>
        match baseArray before b with
        | some t =>
          let vb := get m t
          if vb.1 then treeGuard vb.2 true before p after else repair vb.2 before b p after
        | none => (RepairGate.unavailable "selected snapshot is unavailable or the captured head moved",m)
      | none => (RepairGate.unavailable "no encoded workspace base",m)
  else (p,m)

theorem guard_eq (m : Memo) (checked : Bool) (base : Option Base) (before : FState) (p : Plan)
    (after : FState) (h : Known before p after) :
    guard m checked base before p after = TreeGuardMemo.guard m checked base (.ok before) p := by
  unfold guard TreeGuardMemo.guard
  simp only [treeGuard_eq _ _ _ _ _ h,repair_eq _ _ _ _ _ h]
  cases checked <;> cases p.batch <;> cases base <;> rfl

/-- Admission observes only batch presence, its certified state, and the tree.
Use a small placeholder until admission has released the large post-state. -/
def placeholder : Plan := ⟨some ⟨[],[]⟩,[],.acts []⟩

def decision (m : Memo) (checked : Bool) (base : Option Base) (before after : FState) : Option Plan × Memo :=
  let chk := guard m checked base before placeholder after
  (if chk.1.batch.isSome then none else some chk.1,chk.2)

@[noinline] def finish (d : Option Plan × Memo) (plan : Thunk Plan) : Plan × Memo :=
  (match d.1 with | some p => p | none => plan.get,d.2)

theorem finish_decision (m : Memo) (checked : Bool) (base : Option Base) (before after : FState)
    (plan : Thunk Plan) (b : Crash.Batch) (hb : plan.get.batch = some b) :
    finish (decision m checked base before after) plan = guard m checked base before plan.get after := by
  simp only [decision,guard,treeGuard,repair,placeholder,hb]
  repeat first
    | rfl
    | (simp only [finish,TreeGate.reject,RepairGate.unavailable,
        Bool.true_eq_true,Bool.false_eq_true,↓reduceIte,Option.isSome_some,Option.isSome_none])
    | (split <;> try simp_all only [hb])

#print axioms treeGuard_eq
#print axioms repair_eq
#print axioms guard_eq
#print axioms finish_decision
end Mochi.Remote.TreeGuardPost
