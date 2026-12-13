import Mochi.Foot.RepairGuarded
import Mochi.Foot.LandRead

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def baseTreeRd (R : Rd) : Base → Option TreeK.TSnap
  | .change n => if R.main.contains n then some ⟨(R.snap n treePath).treeOps.toList⟩ else none
  | .head fr => if fr = frontierRd R then some ⟨(R.head treePath).treeOps.toList⟩ else none

theorem baseTreeRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) :
    baseTreeRd R = RepairGate.baseTree st := by
  funext base
  cases base with
  | head fr => simp only [baseTreeRd,RepairGate.baseTree,frontierRd_eq hR,hR.head,TreeGate.tree,FState.headView]
  | change n =>
    have hm : R.main.contains n = st.mainSet.contains n := by
      apply Bool.eq_iff_iff.2
      rw [hR.main]
      simpa using (I.mainSet n).symm
    simp only [baseTreeRd,RepairGate.baseTree,hm]
    split
    · next hn => rw [hR.snap n ((I.mainSet n).1 hn)]; rfl
    · rfl

/-- Accept only the easy, exact admission case. All refusals and dirty-base
repairs retain the old guard, including its original diagnostic text. -/
def admitRd (D : StoreRd) (checked : Bool) (base : Option Base) (p : Plan) : Bool :=
  if !checked then true else
  match p.batch with
  | none => true
  | some b =>
    match base.bind (baseTreeRd D.reads) with
    | none => false
    | some tree =>
      if !(TreeK.flatten tree).isSome then false else
      match D.after b.objs b.recs with
      | .error _ => false
      | .ok next => (TreeK.flatten ⟨(next.reads.head treePath).treeOps.toList⟩).isSome

theorem admitRd_sound {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (checked base p) (ha : admitRd D checked base p = true) :
    RepairGate.guard checked base (.ok st) p = p := by
  cases checked with
  | false => rfl
  | true =>
    simp only [admitRd,Bool.not_true,Bool.false_eq_true,ite_false] at ha
    cases hp : p.batch with
    | none => exact RepairGate.guard_no_batch _ _ _ _ hp
    | some b =>
      simp only [hp] at ha
      cases base with
      | none => cases ha
      | some base =>
        simp only [Option.bind_some] at ha
        cases ht : baseTreeRd D.reads base with
        | none => simp only [ht] at ha; cases ha
        | some tree =>
          simp only [ht] at ha
          split at ha
          · cases ha
          · next hv =>
            have hv' : (TreeK.flatten tree).isSome = true := by
              cases hh : TreeK.flatten tree <;> simp_all
            have hs := StoreRd.after_sound hl I hD b.objs b.recs
            cases hn : D.after b.objs b.recs with
            | error e => simp only [hn] at ha; cases ha
            | ok next =>
              simp only [hn] at ha
              cases he : st.extend b.objs b.recs with
              | error e => rw [hn,he] at hs; exact hs.elim
              | ok after =>
                rw [hn,he] at hs
                have valid : TreeGate.valid after = true := by
                  simpa only [hs.reads.head,TreeGate.valid,TreeGate.tree,FState.headView] using ha
                apply RepairGate.guard_eq_old st after base tree p b hp
                · simpa only [baseTreeRd_eq hD.reads I] using ht
                · exact he
                · exact fun _ => valid
                · intro hbad; rw [hv'] at hbad; cases hbad

#print axioms admitRd_sound
end Mochi.Foot
