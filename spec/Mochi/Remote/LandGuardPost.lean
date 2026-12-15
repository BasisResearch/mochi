import Mochi.Remote.LandPacket
import Mochi.Remote.TreeGuardPost
import Mochi.Remote.ReplanViewsU
import Mochi.Foot.QueueBytes

/-! Carry the certified post-state only within this planning attempt. The
serial commit still rechecks its generation; no state or decision crosses it. -/
namespace Mochi.Remote.LandGuardPost
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def admitted (m : TreeGuardMemo.Memo) (checked : Bool) (base : Option Base)
    (state : Except String FState) (plan : Thunk Plan) (post : Option FState) : Plan × TreeGuardMemo.Memo :=
  match state,post with
  | .ok st,some after => TreeGuardPost.finish (TreeGuardPost.decision m checked base st after) plan
  | _,_ => TreeGuardMemo.guard m checked base state plan.get

theorem admitted_eq (m : TreeGuardMemo.Memo) (checked : Bool) (base : Option Base)
    (state : Except String FState) (r : LandPacket.Result)
    (h : ∀ st, state = .ok st → LandPacket.Certified st r) :
    admitted m checked base state r.plan r.post = TreeGuardMemo.guard m checked base state r.value.1 := by
  unfold admitted
  cases hs : state with
  | error e => cases r.post <;> rfl
  | ok st =>
    cases hp : r.post with
    | none => rfl
    | some after =>
      obtain ⟨b,hb,he⟩ := h st hs after hp
      dsimp only
      rw [TreeGuardPost.finish_decision _ _ _ _ _ _ b hb]
      apply TreeGuardPost.guard_eq
      intro b' hb'
      cases Option.some.inj (hb.symm.trans hb')
      exact he

def guarded (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanViews.Memo :=
  let w := ReplanViews.warm m.views (if prov then ReplanViews.keys req S else [])
  let r := LandPacket.mk (TreeScene.readers w) m.old.align prov rows kept tab now req S
  let align := r.memo
  let chk := admitted m.old.trees (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st r.plan r.post
  (chk.1,⟨⟨align,chk.2⟩,w⟩)

theorem guarded_eq (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    guarded m prov rows kept tab now req S = ReplanViews.guardedU m prov rows kept tab now req S := by
  unfold guarded ReplanViews.guardedU
  dsimp only
  rw [admitted_eq _ _ _ _ _ (fun st hs => LandPacket.mk_certified _ _ _ _ _ _ _ _ _ st hs)]
  change _ = _
  have he := LandPacket.mk_eq (TreeScene.readers (ReplanViews.warm m.views (if prov then ReplanViews.keys req S else []))) m.old.align prov rows kept tab now req S
  have hm := congrArg Prod.snd he
  simp only [LandPacket.Result.value] at hm
  rw [hm]
  simp only [LandPacket.mk_eq]

theorem guarded_compiler : @ReplanViews.guardedU = @guarded := by
  funext m prov rows kept tab now req S
  exact (guarded_eq m prov rows kept tab now req S).symm

/-- Replace the shell's actual entry point; other request kinds retain their
existing byte-queue specializations. -/
def memoPlan (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanViews.Memo :=
  match req with
  | .agent (.land ..) _ => guarded m prov rows kept tab now req S
  | _ => Mochi.Foot.QueueBytes.memoPlan m prov rows kept tab now req S

theorem memoPlan_eq (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    memoPlan m prov rows kept tab now req S = Mochi.Foot.QueueBytes.memoPlan m prov rows kept tab now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    rw [Mochi.Foot.QueueBytes.memoPlan_eq]
    exact guarded_eq ..

@[csimp] theorem memoPlan_compiler : @Mochi.Foot.QueueBytes.memoPlan = @memoPlan := by
  funext m prov rows kept tab now req S
  exact (memoPlan_eq m prov rows kept tab now req S).symm

#print axioms admitted_eq
#print axioms guarded_eq
#print axioms guarded_compiler
#print axioms memoPlan_eq
#print axioms memoPlan_compiler
end Mochi.Remote.LandGuardPost
