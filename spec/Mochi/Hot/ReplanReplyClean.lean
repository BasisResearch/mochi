import Mochi.Hot.ReplanReplyFast

/-! A report with no stale paths or conflicts has no hunks. Test that before
constructing the two file caches and the source used only by the hunk pass. -/
namespace Mochi.Impl.Agent.ReplanReplyClean
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge
open ReplanAlign

theorem report_empty (m : Memo) (st : FState) (src : Repo.Src) (c : Change R)
    (r : Report) (hc : r.conflicts = []) (hs : r.staleBy = []) :
    ReplanAlign.report m st src c r = (([], []), []) := by
  simp [ReplanAlign.report, ReplanAlign.withHunks, ReplanAlign.mapReport, hc, hs]

def reply (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action × Memo :=
  match rep with
  | .ok (_, c, r) =>
    if !c.edits.isEmpty && r.conflicts.isEmpty && r.staleBy.isEmpty then
      (ReplanReplyFast.replyWith ([], []) inp json ws dir cid extra dropped retry rep, bound m)
    else ReplanReplyFast.reply m inp json ws dir cid extra dropped retry rep
  | .error _ => ReplanReplyFast.reply m inp json ws dir cid extra dropped retry rep

theorem reply_eq (m : Memo) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : Extra) (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    reply m inp json ws dir cid extra dropped retry rep =
      ReplanReplyFast.reply m inp json ws dir cid extra dropped retry rep := by
  cases rep with
  | error e => rfl
  | ok p =>
    obtain ⟨st, c, r⟩ := p
    unfold reply
    dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hc := List.isEmpty_iff.1 h.1.2
      have hs := List.isEmpty_iff.1 h.2
      have he : c.edits.isEmpty = false := by
        cases hh : c.edits.isEmpty <;> simp_all
      simp only [ReplanReplyFast.reply, he, Bool.false_eq_true, ↓reduceIte,
        report_empty m st _ c r hc hs, List.nil_append]
    · rfl

@[csimp] theorem reply_compiler : @ReplanReplyFast.reply = @reply := by
  funext m inp json ws dir cid extra dropped retry rep
  exact (reply_eq m inp json ws dir cid extra dropped retry rep).symm

end Mochi.Impl.Agent.ReplanReplyClean
