import Mochi.Foot.ReadAdmission

/-! Check the entire proposed batch against the pinned reader. The object
index supplies the prior contents. Only the proposed frames enter replay. -/
namespace Mochi.Foot.BatchGuard
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def tree (R : Rd) : TreeK.TSnap := ⟨(R.head treePath).treeOps.toList⟩

def after (D : StoreRd) (b : Crash.Batch) : Except String TreeK.TSnap :=
  (D.after b.objs b.recs).map fun next => tree next.reads

theorem after_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st) (b : Crash.Batch) :
    after D b = (st.extend b.objs b.recs).map TreeGate.tree := by
  have hs := StoreRd.after_sound hl I hD b.objs b.recs
  unfold after
  cases hd : D.after b.objs b.recs <;> cases he : st.extend b.objs b.recs <;>
    rw [hd,he] at hs
  · cases (show _ = _ from hs)
    rfl
  · exact hs.elim
  · exact hs.elim
  · simp only [Except.map,tree,hs.reads.head]
    rfl

def contains (R : Rd) (base : Base) (m : ChangeId) : Bool :=
  let sees := fun n => n == m || ((R.anc n).getD {}).contains m
  match base with
  | .change n => sees n
  | .head fr => fr.any sees

theorem contains_eq {R : Rd} {st : FState} (h : R.Agrees st) (b : Base) :
    contains R b = RepairGate.contains st b := by
  funext m
  cases b <;> simp only [contains,RepairGate.contains,RepairGate.sees,h.anc,
    Std.HashMap.getD_eq_getD_getElem?]

def check (D : StoreRd) (base : Base) (clean : Bool) (b : Crash.Batch) (p : Plan) : Plan :=
  let before := tree D.reads
  if clean then
    if (TreeK.flatten before).isSome then
      match after D b with
      | .error e => TreeGate.invalidBatch e
      | .ok t => if (TreeK.flatten t).isSome then p else
          TreeGate.reject (TreeGate.treeMessage before t)
    else p
  else if D.reads.main.toList.all (contains D.reads base) then
    match after D b with
    | .error e => RepairGate.unavailable e
    | .ok t => if (TreeK.flatten t).isSome then p else
        TreeGate.reject (RepairGate.invalidTreeMessage before t)
  else TreeGate.reject (RepairGate.movedTreeMessage before base
    (D.reads.main.toList.filter fun m => !contains D.reads base m))

def guard (D : StoreRd) (checked : Bool) (base : Option Base) (p : Plan) : Plan :=
  if checked then
    match p.batch, base with
    | none, _ => p
    | some _, none => RepairGate.unavailable "no encoded workspace base"
    | some b, some v =>
      match baseTreeRd D.reads v with
      | none => RepairGate.unavailable "selected snapshot is unavailable or the captured head moved"
      | some t => check D v (TreeK.flatten t).isSome b p
  else p

theorem guard_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (checked base p) : guard D checked base p = RepairGate.guard checked base (.ok st) p := by
  cases checked
  · rfl
  cases hp : p.batch with
  | none => simp [guard,RepairGate.guard,hp]
  | some b =>
    cases base with
    | none => simp [guard,RepairGate.guard,hp]
    | some v =>
      have ht : tree D.reads = TreeGate.tree st := by rw [tree,hD.reads.head]; rfl
      simp only [guard,RepairGate.guard,hp,ite_true,baseTreeRd_eq hD.reads I]
      cases RepairGate.baseTree st v with
      | none => rfl
      | some t =>
        cases hc : (TreeK.flatten t).isSome <;>
          simp only [check,hc,ht,after_eq hl I hD,contains_eq hD.reads,hD.reads.main,
            Bool.false_eq_true,ite_false,ite_true,RepairGate.repair,RepairGate.covers,
            TreeGate.guard,hp,TreeGate.valid]
        · cases st.extend b.objs b.recs <;> rfl
        · by_cases hv : (TreeK.flatten (TreeGate.tree st)).isSome = true <;>
            cases st.extend b.objs b.recs <;>
            simp only [TreeGate.check,TreeGate.allows,TreeGate.valid,hv,Bool.not_true,
              Bool.false_or,Except.map,ite_true,ite_false,Bool.false_eq_true] <;> rfl

#print axioms guard_eq
end Mochi.Foot.BatchGuard

