import Mochi.Hot.ReplyShapeWith
import Mochi.Hot.ReplanReplyClean

namespace Mochi.Impl.Agent.ReplyShapePlan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge
open ReplanAlign ReplyShapeWith

def raw (st : FState) : List CObj :=
  st.storeOrder.toList.filterMap fun i => st.changes[i]?

theorem thin_raw (st : FState) : Thin.storeOfT st = (raw st).map Thin.expandT := by
  simp only [Thin.storeOfT, raw, List.map_filterMap]

def covered (st : FState) (c : Change R) : Bool :=
  let P := inPastQ st c.id (pastQ st (ordOK st) c.id)
  (raw st).all fun o => !(inMainBut st c.id o.id && o.id != c.id && !P o.id)

theorem covered_sound (st : FState) (c : Change R) (h : covered st c = true) :
    ((Thin.storeOfT st).filter fun d => inMainBut st c.id d.id && d.id != c.id &&
      !inPastQ st c.id (pastQ st (ordOK st) c.id) d.id) = [] := by
  rw [thin_raw]
  apply List.filter_eq_nil_iff.2
  intro d hd
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hd
  have hn := List.all_eq_true.1 h o ho
  apply Bool.eq_false_iff.1
  simpa only [Thin.expandT, Bool.not_eq_true'] using hn

/-- The callback's type records that it does not inspect the history store. -/
def reply (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action × Memo :=
  match rep with
  | .ok (st,c,r) =>
    if !c.edits.isEmpty && r.conflicts.isEmpty && r.staleBy.isEmpty && covered st c then
      (ready (ReplyShape.store st) ([],[]) inp json ws dir cid extra dropped retry st c r, bound m)
    else ReplanReplyClean.reply m inp json ws dir cid (fun st _ c r => extra st c r) dropped retry rep
  | .error _ => ReplanReplyClean.reply m inp json ws dir cid (fun st _ c r => extra st c r) dropped retry rep

theorem reply_eq (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra0) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    reply m inp json ws dir cid extra dropped retry rep =
      ReplanReplyFast.reply m inp json ws dir cid (fun st _ c r => extra st c r) dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok pair =>
    obtain ⟨st,c,r⟩ := pair
    unfold reply
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hc := List.isEmpty_iff.1 h.1.1.2
      have hs := List.isEmpty_iff.1 h.1.2
      have he : c.edits.isEmpty = false := by
        cases hh : c.edits.isEmpty <;> simp_all
      rw [ReplyShape.store_eq, ready_shape _ _ _ _ _ _ _ _ _ _ _ _ _ (covered_sound st c h.2),
        ready_old, DeclWitnessLazy.replyWith_eq]
      simp only [ReplanReplyFast.reply, he, Bool.false_eq_true, ↓reduceIte,
        ReplanReplyClean.report_empty m st _ c r hc hs, List.nil_append]
    · exact ReplanReplyClean.reply_eq ..

end Mochi.Impl.Agent.ReplyShapePlan
