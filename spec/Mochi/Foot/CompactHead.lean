import Mochi.Foot.CompactKeys
import Mochi.Foot.OpIndex
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def ChangeKeys.treeObj (m : ChangeKeys) : CObj := {(default : CObj) with id := m.id, deps := m.deps, edits := m.tree}
def treeObj (o : CObj) : CObj := {(default : CObj) with id := o.id,deps := o.deps,edits := atKey o.edits []}
def treeObjects (R : Rd) : Rd := {R with obj := fun i => (R.obj i).map treeObj}

theorem tree_filter_idem (es : List CEdit) : atKey (atKey es []) [] = atKey es [] := by
  simp [atKey,List.filter_filter]

theorem tree_any (es : List CEdit) :
    (atKey es []).any (fun e => match e with | .tree .. => true | .line .. => false) =
      es.any (fun e => match e with | .tree .. => true | .line .. => false) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | tree i r =>
      rw [atKey_cons_eq (p := []) rfl]
      rfl
    | line k ks i r =>
      rw [atKey_cons_ne (p := []) (by simp [CEdit.key])]
      exact ih

theorem tidsOf_treeObjects (R : Rd) : tidsOf (treeObjects R) = tidsOf R := by
  funext i
  cases h : R.obj i <;> simp [tidsOf,treeObjects,treeObj,h,tree_filter_idem]

theorem topsOf_treeObjects (R : Rd) (i : Nat) : topsOf (treeObjects R) i = topsOf R i := by
  simp only [topsOf,baseNilOf,tidsOf_treeObjects]
  cases h : R.obj i with
  | none => simp only [treeObjects,h,Option.map_none]
  | some o =>
    simp only [treeObjects,treeObj,h,Option.map_some,tree_filter_idem]
    exact congrArg (fun b : Bool => if b then
      (treeExp (sortIds (((R.anc i).getD {}).toList.flatMap (tidsOf R)))
        (atKey o.edits [])).toArray else #[]) (tree_any o.edits)

theorem head_treeObjects (R : Rd) : headSelected (treeObjects R) [] = headSelected R [] := by
  simp only [headSelected,ownHead,topsOf_treeObjects]
  rfl

def compactIds (R : Rd) (get : Nat → Option ChangeKeys) (p : Path) : List Nat :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.toList.flatMap fun i => if writers.contains i then keyLineIds get i p else []

theorem compactIds_eq (R : Rd) (p : Path) :
    compactIds R (fun i => (R.obj i).map changeKeys) p = lineHeadIds R p := by
  simp only [compactIds,keyLineIds_eq,lineHeadIds]

/-- SharedLines uses the exact direct op reader for stamps and work. -/
def compactLines (R : Rd) (get : Nat → Option ChangeKeys) (p : Path) : FL :=
  let ids := compactIds R get p
  let tags := fun x => (R.op x).map opStamp
  let work := ids.filterMap fun i => (R.op i).map (makeWork tags i)
  applyWork tags R.anc work

theorem compactLines_eq (R : Rd) (p : Path) :
    compactLines R (fun i => (R.obj i).map changeKeys) p =
      applyFunctional R.op R.anc (lineHeadIds R p) FL.empty := by
  simp only [compactLines,compactIds_eq]
  exact applyWork_eq R.op R.anc _ (fun _ => rfl) _

def compactLinesTagged (R : Rd) (get : Nat → Option ChangeKeys)
    (tags : Nat → Option OpStamp) (p : Path) : FL :=
  let ids := compactIds R get p
  let work := ids.filterMap fun i => (R.op i).map (makeWork tags i)
  applyWork tags R.anc work

theorem compactLinesTagged_eq (R get tags)
    (h : tags = fun x => (R.op x).map opStamp) :
    compactLinesTagged R get tags = compactLines R get := by
  subst tags
  rfl

/-- Retain the root as data, and build only the requested key's line graph. -/
@[noinline] def compactHeadReader (R : Rd) (get : Nat → Option ChangeKeys) : Rd :=
  let treeR := {R with obj := fun i => (get i).map ChangeKeys.treeObj}
  let tree := headSelected treeR []
  {R with head := fun p => match p with | [] => tree | _::_ => .lines (compactLines R get p)}

@[noinline] def compactHeadTagged (R : Rd) (get : Nat → Option ChangeKeys)
    (tags : Nat → Option OpStamp) : Rd :=
  let treeR := {R with obj := fun i => (get i).map ChangeKeys.treeObj}
  let tree := headSelected treeR []
  {R with head := fun p => match p with | [] => tree | _::_ => .lines (compactLinesTagged R get tags p)}

/-! ## The head's tree, built by the first head read (C31-G7-mapped-indexes)

Both readers above bind the head's whole tree when the reader **record is
constructed**: `let tree := headSelected treeR []`. Measured on a clone of
today's production (1,175 landings, 140 MB objects, 10,897 tree ops at the head),
forcing `(R.head []).treeOps` costs **+1,567 MB and 9.6 s** over the mapped
tables -- so every mapped reader pays that whether or not anything ever reads the
head, and that is the mapped daemon's 444 MB -> 2,181 MB boot step.

Behind a `Thunk` the fold is paid by the first head read instead, and memoised
after it. `Thunk.get ⟨fun _ => e⟩` is `e`, so each variant is the reader it
stands for by `rfl`, and a `@[csimp]` routes compiled code to it without any
caller changing and without either original's statement moving. -/

@[noinline] def compactHeadReaderLazy (R : Rd) (get : Nat → Option ChangeKeys) : Rd :=
  let treeR := {R with obj := fun i => (get i).map ChangeKeys.treeObj}
  let tree : Thunk FRC := Thunk.mk fun _ => headSelected treeR []
  {R with head := fun p => match p with | [] => tree.get | _::_ => .lines (compactLines R get p)}

@[csimp] theorem compactHeadReader_eq_lazy : @compactHeadReader = @compactHeadReaderLazy := by
  funext R get
  rfl

@[noinline] def compactHeadTaggedLazy (R : Rd) (get : Nat → Option ChangeKeys)
    (tags : Nat → Option OpStamp) : Rd :=
  let treeR := {R with obj := fun i => (get i).map ChangeKeys.treeObj}
  let tree : Thunk FRC := Thunk.mk fun _ => headSelected treeR []
  {R with head := fun p => match p with | [] => tree.get | _::_ => .lines (compactLinesTagged R get tags p)}

@[csimp] theorem compactHeadTagged_eq_lazy : @compactHeadTagged = @compactHeadTaggedLazy := by
  funext R get tags
  rfl

#print axioms compactHeadReader_eq_lazy
#print axioms compactHeadTagged_eq_lazy

theorem compactHeadTagged_eq (R get tags)
    (h : tags = fun x => (R.op x).map opStamp) :
    compactHeadTagged R get tags = compactHeadReader R get := by
  unfold compactHeadTagged compactHeadReader
  rw [compactLinesTagged_eq R get tags h]

theorem compactHeadReader_eq {R : Rd} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) :
    compactHeadReader R (fun i => (R.obj i).map changeKeys) = R := by
  have hhead : (fun p => match p with
      | [] => headSelected {R with obj := fun i => ((R.obj i).map changeKeys).map ChangeKeys.treeObj} []
      | _::_ => FRC.lines (compactLines R (fun i => (R.obj i).map changeKeys) p)) = R.head := by
    funext p
    cases p with
    | nil =>
      simp only [Option.map_map,Function.comp_def]
      change headSelected (treeObjects R) [] = R.head []
      rw [head_treeObjects]
      exact (headSelected_eq hl I hR.main hR.obj hR.op hR.anc hR.writers []).trans (hR.head []).symm
    | cons k ks =>
      simp only [compactLines_eq]
      rw [← headFunctional_lines R k ks]
      have hE := KeyEnv.load_ids (by rw [← loadB_eq]; exact hl)
      rw [headFunctional_eq hE hR.op hR.anc]
      exact (headSelected_eq hl I hR.main hR.obj hR.op hR.anc hR.writers (k::ks)).trans (hR.head _).symm
  unfold compactHeadReader
  dsimp only
  rw [hhead]

#print axioms compactHeadReader_eq
end Mochi.Foot
