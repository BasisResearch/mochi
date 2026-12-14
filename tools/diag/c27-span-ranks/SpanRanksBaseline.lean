import Mochi.Hot.DeclLinesCached
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent
namespace SpanRanksBaseline
@[noinline] def fwd (ops : List Lines.Op) (st : List Nat) := fwdOK ops st
@[noinline] def prep (ops : List Lines.Op) := spanPrep ops
@[noinline] def use (pr : Option (List Nat) × List Nat) (ids : List Nat) := spanUse pr ids
@[noinline] def withTable (tab : List (List String × Thunk (Option (List Nat) × List Nat)))
    (p : List String) (ids : List Nat) := spanWith tab p ids
/-- The old grouped preparation and current996 declaration cache, compiled
before the new span substitutions. -/
@[noinline] def groupedSpans (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let past := Thunk.mk fun _ => (S.filter fun d => d.id == c.id || P d.id).map fun d => groupEdits d.edits
    (liveFiles tops t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (past.get.flatMap fun g => lopsIn g (fileKey f)))

@[noinline] def declarations (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :=
  DeclLinesCached.reads (st.changeView c.id) c (spanWith (groupedSpans st S c P))
end SpanRanksBaseline
