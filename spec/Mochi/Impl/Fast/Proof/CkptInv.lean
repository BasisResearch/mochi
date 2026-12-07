import Mochi.Impl.Fast.Proof.CkptStep

/-!
# Extra bookkeeping of fully loaded states

Beyond `FState.Inv`, a checkpoint rebuild needs:

* `Shape`: snapshots at the tree key are trees, at line keys lines;
* `SubOK`: submitting the changes without their texts, in store order, from
  the empty state rebuilds the submit bookkeeping exactly (`SubEq`);
* `TKeys`: only submitted changes have tree ops.

All three are kept by `submit` and `land`.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

namespace FState

def ShapeOK : Path → FRC → Prop
  | [], r => ∃ ops has, r = .tree ops has
  | _ :: _, r => ∃ s, r = .lines s

def Shape (B : FState) : Prop := (∀ p, ShapeOK p (B.head.get p)) ∧ ∀ i p, ShapeOK p (B.snapAt i p)

def SubEq (S B : FState) : Prop :=
  S.env = B.env ∧ S.treeOps = B.treeOps ∧ S.treeIds = B.treeIds ∧ S.lineOps = B.lineOps ∧
    S.storeOrder = B.storeOrder ∧ S.nextId = B.nextId ∧ S.nextChange = B.nextChange ∧
    ∀ c : ChangeId, S.changes[c]? = (B.changes[c]?).map CObj.strip

/-- The changes a checkpoint keeps. -/
def stripped (B : FState) : List CObj := B.storeOrder.toList.filterMap fun c => (B.changes[c]?).map CObj.strip

def SubOK (B : FState) : Prop :=
  ∃ S, (stripped B).foldlM (fun st o => st.submit o) default = some S ∧ SubEq S B

def TKeys (B : FState) : Prop := ∀ c, B.treeOps.contains c = true → B.changes.contains c = true

theorem shapeOK_empty : ∀ p, ShapeOK p (FRC.empty p)
  | [] => ⟨_, _, rfl⟩
  | _ :: _ => ⟨_, rfl⟩

theorem shapeOK_applyOwn (st : FState) (i : ChangeId) : ∀ (p : Path) (x : FRC), ShapeOK p (st.applyOwn i p x)
  | [], x => by
    unfold FState.applyOwn
    rw [FRC.applyTree_eq_fold]; exact ⟨_, _, rfl⟩
  | _ :: _, _ => ⟨_, rfl⟩

theorem empty_get (p : Path) : (({} : PMapF)).get p = FRC.empty p := by
  unfold PMapF.get; simp

/-! ## Submit -/

theorem SubEq.submit {S B B' : FState} (E : SubEq S B) {o : CObj} (h : B.submit o = some B') :
    ∃ S', S.submit o.strip = some S' ∧ SubEq S' B' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := E
  have hcont : S.changes.contains o.id = B.changes.contains o.id := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, e8,
      Option.isSome_map]
  unfold FState.submit at h ⊢
  split at h
  · cases h
  · next hc =>
    cases h
    rw [if_neg (show ¬ S.changes.contains o.strip.id = true from hcont ▸ hc)]
    refine ⟨_, rfl, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c => ?_⟩
    all_goals dsimp only [CObj.strip]
    any_goals simp only [e1, e2, e3, e4, e5, e6, e7]
    · rfl
    · rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact e8 c

theorem stripped_submit {B B' : FState} (I : B.Inv) {o : CObj} (h : B.submit o = some B') :
    stripped B' = stripped B ++ [o.strip] := by
  have F := submit_facts h
  unfold stripped
  rw [F.storeOrder, Array.toList_push, List.filterMap_append]
  congr 1
  · refine filterMap_congr' fun c hc => ?_
    rw [F.changes, Std.HashMap.getElem?_insert]
    have : (o.id == c) = false := by
      have hcc := (I.ordMem c).1 hc
      cases h' : (o.id == c)
      · rfl
      · simp at h'; subst h'; rw [F.fresh] at hcc; cases hcc
    rw [this]; rfl
  · simp [F.changes]

theorem SubOK.submit {B B' : FState} (I : B.Inv) (G : SubOK B) {o : CObj} (h : B.submit o = some B') :
    SubOK B' := by
  obtain ⟨S, hS, E⟩ := G
  obtain ⟨S', hS', E'⟩ := E.submit h
  refine ⟨S', ?_, E'⟩
  rw [stripped_submit I h, List.foldlM_append, hS]
  simp [hS']

theorem TKeys.submit {B B' : FState} (G : TKeys B) {o : CObj} (h : B.submit o = some B') : TKeys B' := by
  have F := submit_facts h
  intro c hc
  rw [F.treeOps, Std.HashMap.contains_insert] at hc
  rw [F.changes, Std.HashMap.contains_insert]
  cases h1 : (o.id == c)
  · rw [h1, Bool.false_or] at hc; rw [Bool.false_or]; exact G c hc
  · rfl

theorem Shape.submit {B B' : FState} (G : Shape B) {o : CObj} (h : B.submit o = some B') : Shape B' := by
  have F := submit_facts h
  refine ⟨fun p => ?_, fun i p => ?_⟩
  · rw [F.head]; exact G.1 p
  · unfold snapAt; rw [F.snaps]; exact G.2 i p

/-! ## Land -/

theorem stripped_land {B B' : FState} {i : ChangeId} (h : B.land i = some B') : stripped B' = stripped B := by
  obtain ⟨_, _, _, _, rfl⟩ := land_facts h
  rfl

theorem SubOK.land {B B' : FState} (G : SubOK B) {i : ChangeId} (h : B.land i = some B') : SubOK B' := by
  obtain ⟨S, hS, E⟩ := G
  refine ⟨S, by rw [stripped_land h]; exact hS, ?_⟩
  obtain ⟨_, _, _, _, rfl⟩ := land_facts h
  exact E

theorem TKeys.land {B B' : FState} (G : TKeys B) {i : ChangeId} (h : B.land i = some B') : TKeys B' := by
  obtain ⟨_, _, _, _, rfl⟩ := land_facts h
  exact G

theorem shape_landMap {B : FState} (G : Shape B) (i : ChangeId) (deps : List ChangeId) (p : Path) :
    ShapeOK p ((B.landMap i deps).get p) := by
  unfold FState.landMap
  split
  · rw [getD_foldl_insert]
    split
    · exact shapeOK_applyOwn _ _ _ _
    · exact G.2 _ p
  · rw [getD_foldl_insert]
    split
    · exact shapeOK_applyOwn _ _ _ _
    · rw [empty_get]; exact shapeOK_empty p

theorem shape_headApply {B : FState} (G : Shape B) (i : ChangeId) (p : Path) :
    ShapeOK p ((B.headApply i).get p) := by
  rw [headApply_get]
  split
  · exact shapeOK_applyOwn _ _ _ _
  · exact G.1 p

theorem Shape.land {B B' : FState} (G : Shape B) {i : ChangeId} (h : B.land i = some B') : Shape B' := by
  obtain ⟨o, _, _, _, rfl⟩ := land_facts h
  refine ⟨fun p => ?_, fun j p => ?_⟩
  · rcases landHead_cases B i o.deps (B.landMap i o.deps) with ⟨he, _⟩ | he
    · show ShapeOK p ((B.landHead i o.deps (B.landMap i o.deps)).1.get p)
      rw [he]; exact shape_landMap G i o.deps p
    · show ShapeOK p ((B.landHead i o.deps (B.landMap i o.deps)).1.get p)
      rw [he]; exact shape_headApply G i p
  · show ShapeOK p (((B.snaps.insert i (B.landMap i o.deps)).getD j {}).get p)
    rw [Std.HashMap.getD_insert]
    split
    · exact shape_landMap G i o.deps p
    · exact G.2 j p

/-! ## Objects and log do not matter -/

theorem Shape.with_ol {B : FState} (G : Shape B) (Y : ObjStore Cli.Hash) (L : List (Record Cli.Hash)) :
    Shape { B with objs := Y, log := L } := G

theorem SubOK.with_ol {B : FState} (G : SubOK B) (Y : ObjStore Cli.Hash) (L : List (Record Cli.Hash)) :
    SubOK { B with objs := Y, log := L } := G

theorem TKeys.with_ol {B : FState} (G : TKeys B) (Y : ObjStore Cli.Hash) (L : List (Record Cli.Hash)) :
    TKeys { B with objs := Y, log := L } := G

end FState

end Mochi.Impl.Fast
