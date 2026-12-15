import Mochi.Foot.SnapshotPlan
import Mochi.Hot.ResolvePost

/-! The prefix is constructed by the existing encoder. Its append certificate
therefore asks only whether the reply adds any more object/log bytes. -/
namespace Mochi.Foot.LandAppend
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def emptyFor (f : String) (as : List Action) : Bool :=
  as.all fun a => match a with
    | .append g b => if g == f then b.isEmpty else true
    | _ => true

theorem emptyFor_eq (f : String) (as : List Action) :
    emptyFor f as = (appendedTo f as).isEmpty := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp only [emptyFor,List.all_cons,appendedTo,List.filterMap_cons,
      Bool.true_and] at * <;> try exact ih
    split <;> simp_all
    rename_i g bs h
    cases bs <;> rfl

theorem prefix_obj (o : CObj) (on : Option ChangeId) (json : Bool) :
    appendedTo objFile (noOut json (PreviewRd.landActions o on)) = frames [cobjC.enc o] := by
  rw [ResolvePost.appended_noOut]
  cases on <;> simp [PreviewRd.landActions,snapshotActionsRd,appendedTo,objFile,logFile,say,frames]

theorem prefix_log (o : CObj) (on : Option ChangeId) (json : Bool) :
    appendedTo logFile (noOut json (PreviewRd.landActions o on)) =
      frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc) := by
  rw [ResolvePost.appended_noOut]
  cases on <;> simp [PreviewRd.landActions,snapshotActionsRd,appendedTo,objFile,logFile,say,writeRecords,frames]

theorem append_self (a b : Bytes) : ((a ++ b) == a) = b.isEmpty := by
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq,List.isEmpty_iff]
  induction a with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append,List.cons.injEq,true_and] using ih

/-- The reply is evaluated before the encoded prefix is materialized. -/
@[noinline] def attach (o : CObj) (on : Option ChangeId) (json : Bool) (post : List Action) :
    List Action × Bool :=
  (noOut json (PreviewRd.landActions o on) ++ post,
    emptyFor objFile post && emptyFor logFile post)

theorem attach_acts (o : CObj) (on : Option ChangeId) (json : Bool) (post : List Action) :
    (attach o on json post).1 = noOut json (PreviewRd.landActions o on) ++ post := rfl

theorem attach_check (o : CObj) (on : Option ChangeId) (json : Bool) (post : List Action) :
    (attach o on json post).2 =
      ((appendedTo objFile (attach o on json post).1 == frames [cobjC.enc o]) &&
       (appendedTo logFile (attach o on json post).1 ==
         frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc))) := by
  simp only [attach,ResolvePost.appended_append,prefix_obj,prefix_log,append_self,emptyFor_eq]

end Mochi.Foot.LandAppend
