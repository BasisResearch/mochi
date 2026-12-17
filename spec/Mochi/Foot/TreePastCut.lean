import Mochi.Forge.HeadTree
import Mochi.Impl.Agent.Dropped
import Mochi.Impl.Fast.SnapshotBA
import Mochi.Impl.Fast.Proof.StoreBase
import Std.Data.HashMap.Lemmas

/-! Tree observations need happens-before only between ops on one inode.
Build those pasts one operation at a time, rather than allocating all full
prefixes and discarding them after expansion. -/
namespace Mochi.Foot.TreePastCut
open Mochi Mochi.Tree Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Impl.TreeK Mochi.Forge.HeadTree

def cut (index : Std.HashMap Nat Inode) (o : Tree.Op) : Tree.Op :=
  {o with past := o.past.filter fun i => index[i]? == some o.inode}

def IndexOK (index : Std.HashMap Nat Inode) (ops : List Tree.Op) : Prop :=
  ∀ o ∈ ops, index[o.id]? = some o.inode

theorem keeps (index : Std.HashMap Nat Inode) (ops : List Tree.Op) (h : IndexOK index ops) :
    Keeps ops (cut index) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro a ha b hb hab
  apply Bool.eq_iff_iff.mpr
  simp only [Tree.hb,cut,List.contains_iff_mem,List.mem_filter]
  constructor
  · exact fun h => h.1
  · intro hp
    exact ⟨hp,by simp only [h a ha,hab,beq_self_eq_true]⟩

def expand (index : Std.HashMap Nat Inode) : List Nat → List CEdit → List Tree.Op
  | _, [] => []
  | pre, e::es => cut index ⟨e.id,e.traw,pre⟩ :: expand index (pre ++ [e.id]) es

theorem expand_eq (index : Std.HashMap Nat Inode) (pre : List Nat) (es : List CEdit) :
    expand index pre es = (treeExp pre es).map (cut index) := by
  induction es generalizing pre with
  | nil => rfl
  | cons e es ih => simp only [expand,treeExp,List.map_cons,ih]

section
variable {T : List Tree.Op} {g : Tree.Op → Tree.Op} (K : Keeps T g)
include K

theorem modeKind_map (o : Tree.Op) : (g o).modeKind = o.modeKind := by
  unfold Tree.Op.modeKind
  rw [K.raw]

theorem modeTargets_map (f : Inode) : modeTargets (T.map g) f = modeTargets T f := by
  unfold modeTargets
  have hf : (T.map g).filter (fun o => o.inode == f && o.modeKind.isSome) =
      (T.filter fun o => o.inode == f && o.modeKind.isSome).map g := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro o _
    simp only [Function.comp_def,inode_g K.id K.raw,modeKind_map K]
  rw [hf]
  dsimp only
  rw [List.filterMap_map]
  congr 1
  apply filterMapC
  intro a ha
  have haT := (List.mem_filter.mp ha).1
  have haf : a.inode = f := by
    have hh := (List.mem_filter.mp ha).2
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    exact hh.1
  have he : ((T.filter fun o => o.inode == f && o.modeKind.isSome).map g).any (Tree.hb (g a) ·) =
      (T.filter fun o => o.inode == f && o.modeKind.isSome).any (Tree.hb a ·) := by
    rw [List.any_map]
    apply anyC
    intro b hb
    have hbT := (List.mem_filter.mp hb).1
    have hbf : b.inode = f := by
      have hh := (List.mem_filter.mp hb).2
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      exact hh.1
    exact K.hb a haT b hbT (haf.trans hbf.symm)
  simp only [Function.comp_def,he,modeKind_map K]

theorem modeOf_map (f : Inode) : modeOf (T.map g) f = modeOf T f := by
  simp only [modeOf,modeTargets_map K]

theorem modeConflict_map (f : Inode) : modeConflict (T.map g) f = modeConflict T f := by
  simp only [modeConflict,modeTargets_map K]

theorem modeConflicts_map : modeConflicts (T.map g) = modeConflicts T := by
  simp only [modeConflicts,support_map K,modeConflict_map K]

theorem lenientPlaces_map : lenientPlaces (T.map g) = lenientPlaces T := by
  simp only [lenientPlaces,support_map K,placeOf_map K]

theorem treeConflicts_map : treeConflicts (T.map g) = treeConflicts T := by
  simp only [treeConflicts,lenientPlaces_map K,support_map K,placeOf_map K]

theorem lenientTree_map : lenientTree (T.map g) = lenientTree T := by
  simp only [lenientTree,lenientPlaces_map K]

theorem readKeys_map (rd : List (List String)) : Impl.readKeys (T.map g) rd = Impl.readKeys T rd := by
  simp only [Impl.readKeys,flatten_map K]

theorem kindMap_map : kindMapT (T.map g) = kindMapT T := by
  simp only [kindMapT,List.foldr_map,Function.comp_def,K.raw,K.id]

theorem liveOf_tree_map {α : Type} (v : FView) (lines : Inode → Option α) :
    Fast.liveOf v (T.map g) lines = Fast.liveOf v T lines := by
  simp only [Fast.liveOf,kindMap_map K,flatten_map K]

theorem snapCore_tree_map {α : Type} (v : FView) (W : WorkspaceB) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String))
    (live : List (Inode × List String × Bool × Option α))
    (step : BuildF → Inode → α → ByteArray → BuildF) :
    snapCore v W cid deps info next rd (T.map g) live step =
      snapCore v W cid deps info next rd T live step := by
  simp only [snapCore,flatten_map K,support_map K,aliveTargets_map K,readKeys_map K]

end

def frc (g : Tree.Op → Tree.Op) : FRC → FRC
  | .tree ops has => .tree (ops.map g) has
  | .lines s => .lines s

theorem frc_treeOps (g : Tree.Op → Tree.Op) (x : FRC) :
    (frc g x).treeOps = x.treeOps.map g := by cases x <;> simp only [frc,FRC.treeOps,Array.map_empty]

theorem frc_asLines (g : Tree.Op → Tree.Op) (x : FRC) :
    (frc g x).asLines = x.asLines := by cases x <;> rfl

theorem frc_empty (g : Tree.Op → Tree.Op) (p : Path) : frc g (FRC.empty p) = FRC.empty p := by
  cases p <;> simp only [FRC.empty,frc,Array.map_empty]

def treeStep (s : Array Tree.Op × Std.HashSet Nat) (x : Tree.Op) : Array Tree.Op × Std.HashSet Nat :=
  if s.2.contains x.id then s else (s.1.push x,s.2.insert x.id)

theorem fold_map (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (xs : List Tree.Op) (ops : Array Tree.Op) (has : Std.HashSet Nat) :
    (xs.map g).foldl treeStep (ops.map g,has) =
      let s := xs.foldl treeStep (ops,has)
      (s.1.map g,s.2) := by
  induction xs generalizing ops has with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,treeStep,hid]
    split
    · exact ih ops has
    · simpa only [Array.map_push] using ih (ops.push x) (has.insert x.id)

theorem frc_applyTree (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (xs : Array Tree.Op) (x : FRC) :
    frc g (FRC.applyTree xs x) = FRC.applyTree (xs.map g) (frc g x) := by
  cases x with
  | tree ops has =>
    unfold FRC.applyTree
    change frc g (.tree (xs.foldl treeStep (ops,has)).1 (xs.foldl treeStep (ops,has)).2) =
      .tree ((xs.map g).foldl treeStep (ops.map g,has)).1 ((xs.map g).foldl treeStep (ops.map g,has)).2
    rw [← Array.foldl_toList,← Array.foldl_toList,Array.toList_map,fold_map g hid]
    rfl
  | lines s =>
    unfold FRC.applyTree
    change frc g (.tree (xs.foldl treeStep (#[],{})).1 (xs.foldl treeStep (#[],{})).2) =
      .tree ((xs.map g).foldl treeStep (#[],{})).1 ((xs.map g).foldl treeStep (#[],{})).2
    rw [← Array.foldl_toList,← Array.foldl_toList,Array.toList_map]
    have he := fold_map g hid xs.toList #[] {}
    simp only [Array.map_empty] at he
    rw [he]
    rfl

theorem lastLoc_map {g : Tree.Op → Tree.Op} (hid : ∀ o, (g o).id = o.id)
    (hraw : ∀ o, (g o).raw = o.raw) (T : List Tree.Op) (f : Inode) :
    lastLoc (T.map g) f = lastLoc T f := by
  simp only [lastLoc,List.foldl_map,Function.comp_def,hid,hraw]

theorem lastPath_map {g : Tree.Op → Tree.Op} (hid : ∀ o, (g o).id = o.id)
    (hraw : ∀ o, (g o).raw = o.raw) (T : List Tree.Op) (n : Nat) (f : Inode) :
    lastPath (T.map g) n f = lastPath T n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [lastPath,lastLoc_map hid hraw,ih]

#print axioms keeps
#print axioms expand_eq
#print axioms modeTargets_map
#print axioms treeConflicts_map
#print axioms lastPath_map
#print axioms snapCore_tree_map
#print axioms frc_applyTree
end Mochi.Foot.TreePastCut
