import Mochi.Foot.TreeReadMapState
import Mochi.Forge.HeadTreeD

namespace Mochi.Foot.TreePastSafe
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree

/-- Original ids are cut; fresh candidate ids retain their original pasts. -/
def retain (index : Std.HashMap Nat Tree.Inode) (o : Tree.Op) : Tree.Op :=
  match index[o.id]? with
  | some _ => TreePastCut.cut index o
  | none => o

theorem retain_id (index : Std.HashMap Nat Tree.Inode) (o : Tree.Op) : (retain index o).id = o.id := by
  unfold retain
  split <;> rfl

theorem retain_raw (index : Std.HashMap Nat Tree.Inode) (o : Tree.Op) : (retain index o).raw = o.raw := by
  unfold retain
  split <;> rfl

def SafeOp (index : Std.HashMap Nat Tree.Inode) (limit : Nat) (o : Tree.Op) : Prop :=
  (index[o.id]? = some o.inode ∧ ∀ i ∈ o.past, i < limit) ∨
    (limit ≤ o.id ∧ index[o.id]? = none)

theorem keeps (index : Std.HashMap Nat Tree.Inode) (limit : Nat) (ops : List Tree.Op)
    (H : ∀ o ∈ ops, SafeOp index limit o) : Keeps ops (retain index) := by
  refine ⟨retain_id index,retain_raw index,?_⟩
  intro a ha b hb hab
  have A := H a ha
  rcases H b hb with ⟨hi,hpast⟩ | ⟨_,hi⟩
  · simp only [Tree.hb,retain_id]
    simp only [retain,hi,TreePastCut.cut]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hm
      rcases A with ⟨hai,_⟩ | ⟨hnew,_⟩
      · exact ⟨hm,by simp only [hai,hab,beq_self_eq_true]⟩
      · have hlt : a.id < limit := hpast a.id hm
        exact (Nat.not_lt_of_ge hnew hlt).elim
  · simp only [Tree.hb,retain_id]
    simp only [retain,hi]

def expand (index : Std.HashMap Nat Tree.Inode) : List Nat → List CEdit → List Tree.Op
  | _, [] => []
  | pre, e::es => retain index ⟨e.id,e.traw,pre⟩ :: expand index (pre ++ [e.id]) es

theorem expand_eq (index : Std.HashMap Nat Tree.Inode) (pre : List Nat) (es : List CEdit) :
    expand index pre es = (treeExp pre es).map (retain index) := by
  induction es generalizing pre with
  | nil => rfl
  | cons e es ih => simp only [expand,treeExp,List.map_cons,ih]

def SafeFRC (index : Std.HashMap Nat Tree.Inode) (limit : Nat) (x : FRC) : Prop :=
  ∀ o ∈ x.treeOps.toList, SafeOp index limit o

def ReadsSafe (index : Std.HashMap Nat Tree.Inode) (limit : Nat) (R : Rd) : Prop :=
  SafeFRC index limit (R.head treePath) ∧ ∀ i, SafeFRC index limit (R.snap i treePath)

theorem valid {index : Std.HashMap Nat Tree.Inode} {limit : Nat} {R : Rd}
    (H : ReadsSafe index limit R) : TreeReadMap.Valid (retain index) R :=
  ⟨keeps index limit _ H.1,fun i => keeps index limit _ (H.2 i)⟩

theorem apply_safe {index : Std.HashMap Nat Tree.Inode} {limit : Nat} {xs : Array Tree.Op} {r : FRC}
    (hr : SafeFRC index limit r) (hx : ∀ o ∈ xs.toList, SafeOp index limit o) :
    SafeFRC index limit (FRC.applyTree xs r) := by
  intro o ho
  cases r with
  | tree ops has =>
    rw [applyTree_tree] at ho
    change o ∈ (xs.toList.foldl tstepT (ops,has)).1.toList at ho
    rcases fold_mem _ ops has o ho with h | h
    · exact hr o h
    · exact hx o h
  | lines s =>
    have he : FRC.applyTree xs (.lines s) = FRC.applyTree xs (.tree #[] {}) := rfl
    rw [he,applyTree_tree] at ho
    change o ∈ (xs.toList.foldl tstepT (#[],{})).1.toList at ho
    rcases fold_mem _ #[] {} o ho with h | h
    · simp at h
    · exact hx o h

theorem merge_safe {index : Std.HashMap Nat Tree.Inode} {limit : Nat}
    (op : LandState.OpRead) (anc : LandState.AncRead) (get : Nat → FRC)
    (H : ∀ i, SafeFRC index limit (get i)) (ds : List Nat) :
    SafeFRC index limit (LandState.merge op anc [] get ds) := by
  induction ds with
  | nil => intro o ho; cases ho
  | cons d ds ih =>
    cases ds with
    | nil => exact H d
    | cons e es => exact apply_safe (H d) ih

theorem snapshot_safe {index : Std.HashMap Nat Tree.Inode} {limit : Nat} {R : Rd}
    (H : ReadsSafe index limit R) (o : CObj)
    (ho : ∀ x ∈ (LandState.treeOps R o).toList, SafeOp index limit x) :
    SafeFRC index limit (LandState.snapshot R o []) :=
  apply_safe (merge_safe _ _ _ H.2 o.deps) ho

theorem after_safe {index : Std.HashMap Nat Tree.Inode} {limit : Nat} {R : Rd}
    (H : ReadsSafe index limit R) (o : CObj)
    (ho : ∀ x ∈ (LandState.treeOps R o).toList, SafeOp index limit x)
    (has : Cli.Hash → Bool) (log : List (Record Cli.Hash)) :
    ReadsSafe index limit (LandState.afterLand R o has log) := by
  constructor
  · change SafeFRC index limit (LandState.head R o [])
    unfold LandState.head
    split
    · exact snapshot_safe H o ho
    · unfold LandState.headApply
      split
      · exact apply_safe H.1 ho
      · exact H.1
  · intro i
    change SafeFRC index limit (if o.id == i then LandState.snapshot R o [] else R.snap i [])
    split
    · exact snapshot_safe H o ho
    · exact H.2 i

def KeyBound (index : Std.HashMap Nat Tree.Inode) (limit : Nat) : Prop :=
  ∀ i f, index[i]? = some f → i < limit

theorem treeOp_fresh {R : Rd} {o : CObj} {limit : Nat}
    (hf : ∀ e ∈ o.edits, limit ≤ e.id) {x : Tree.Op} (hx : x ∈ (LandState.treeOps R o).toList) :
    limit ≤ x.id := by
  have hi := List.mem_map_of_mem (f := fun q : Tree.Op => q.id) hx
  simp only [LandState.treeOps,List.toList_toArray,treeExp_ids] at hi
  obtain ⟨e,he,hi⟩ := List.mem_map.mp hi
  rw [← hi]
  exact hf e (atKey_sub he).1

theorem fresh_absent {index : Std.HashMap Nat Tree.Inode} {limit i : Nat}
    (H : KeyBound index limit) (hi : limit ≤ i) : index[i]? = none := by
  cases h : index[i]? with
  | none => rfl
  | some f => have := H i f h; omega

theorem fresh_safe {index : Std.HashMap Nat Tree.Inode} {limit : Nat} {R : Rd} {o : CObj}
    (H : KeyBound index limit) (hf : ∀ e ∈ o.edits, limit ≤ e.id) :
    ∀ x ∈ (LandState.treeOps R o).toList, SafeOp index limit x := by
  intro x hx
  have hi := treeOp_fresh hf hx
  exact .inr ⟨hi,fresh_absent H hi⟩

theorem fresh_fixed {index : Std.HashMap Nat Tree.Inode} {limit : Nat} {R : Rd} {o : CObj}
    (H : KeyBound index limit) (hf : ∀ e ∈ o.edits, limit ≤ e.id) :
    (LandState.treeOps R o).map (retain index) = LandState.treeOps R o := by
  apply Array.ext'
  rw [Array.toList_map]
  have he : (LandState.treeOps R o).toList.map (retain index) = (LandState.treeOps R o).toList.map id := by
    apply List.map_congr_left
    intro x hx
    simp only [retain,fresh_absent H (treeOp_fresh hf hx),id_eq]
  exact he.trans (List.map_id _)

#print axioms keeps
#print axioms after_safe
#print axioms fresh_fixed
end Mochi.Foot.TreePastSafe
