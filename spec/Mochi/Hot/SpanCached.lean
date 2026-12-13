import Mochi.Hot.ReplyF

/-!
The lazy span table previously rebuilt every past change's `writes` for each
requested file, and regrouped a writer's edits for every file it wrote. Keep
one write set and one lazy edit grouping per past change. The group remains
lazy: a change whose files are never asked for is never grouped.
-/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

abbrev SpanPast := List (Std.HashSet Path × Thunk EMap)

def spanPast (S : List (Change R)) : SpanPast :=
  S.map fun d => (Std.HashSet.ofList d.writes, Thunk.mk fun _ => groupEdits d.edits)

def spanOps (past : SpanPast) (k : Path) : List Lines.Op :=
  past.flatMap fun (w,g) => if w.contains k then lopsIn g.get k else []

theorem spanOps_eq (S : List (Change R)) (k : Path) :
    spanOps (spanPast S) k = S.flatMap (fun d => lopsIn (groupEdits d.edits) k) := by
  induction S with
  | nil => rfl
  | cons d S ih =>
    simp only [spanPast, List.map_cons, spanOps, List.flatMap_cons] at ih ⊢
    change (if (Std.HashSet.ofList d.writes).contains k then
      lopsIn (groupEdits d.edits) k else []) ++ _ = _
    rw [Std.HashSet.contains_ofList, List.contains_eq_mem]
    by_cases h : k ∈ d.writes
    · simp only [h, decide_true, ite_true, ih]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, lopsIn_not_writes d k h, ih]

def spanTabCached (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let past := spanPast (S.filter fun d => d.id == c.id || P d.id)
    (liveFiles tops t).map fun (f,p) =>
      (p, Thunk.mk fun _ => spanPrep (spanOps past (fileKey f)))

/-- The entire table agrees, including the value of every delayed span. No
history, uniqueness, cache-validity or hash-injectivity premise is needed. -/
theorem spanTabCached_eq (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    spanTabCached st S c P = spanTabH st S c P := by
  unfold spanTabCached spanTabH
  simp only [spanOps_eq, List.flatMap_map]
  rfl

@[csimp] theorem spanTabF_eq_cached : @spanTabF = @spanTabCached := by
  funext st S c P
  exact ((congrFun (congrFun (congrFun (congrFun spanTabH_eq_F st) S) c) P).symm).trans
    (spanTabCached_eq st S c P).symm

#print axioms spanOps_eq
#print axioms spanTabCached_eq
#print axioms spanTabF_eq_cached
end Mochi.Impl.Agent
