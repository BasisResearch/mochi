import Mochi.Foot.ReplyWriters
import Mochi.Hot.KeyEnv

/-! A declaration span can visit the same writer in many files. Share
one lazy group per writer for this reply. Only requested writers are
decoded. Lookups outside the store order still use the same reader. -/
namespace Mochi.Foot.LandSpan
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

abbrev Group := Nat × Thunk EMap

@[noinline] def editGroup (es : List (Edit Mochi.Impl.R)) : Thunk EMap :=
  Thunk.mk fun _ => groupEdits es

theorem editGroup_get (es : List (Edit Mochi.Impl.R)) :
    (editGroup es).get = groupEdits es := rfl

def makeGroup (o : CObj) : Group :=
  let d := Mochi.Forge.Thin.expandT o
  (d.id,editGroup d.edits)

@[noinline] def cacheGroup (get : ChangeId → Option CObj) (tag : Nat) : Thunk (Option Group) :=
  Thunk.mk fun _ => (get tag).map makeGroup

def groupRead (R : Rd) (tag : Nat) (cached : Thunk (Option Group)) (i : Nat) : Option Group :=
  if tag == i then cached.get else (R.obj i).map makeGroup

theorem groupRead_eq (R : Rd) (tag i : Nat) :
    groupRead R tag (cacheGroup R.obj tag) i = (R.obj i).map makeGroup := by
  by_cases h : tag = i <;> simp [groupRead,cacheGroup,h] <;> rfl

abbrev Groups := Std.HashMap Nat (Thunk (Option Group))

@[noinline] def groups (get : Nat → Option Group) (order : List Nat) : Groups :=
  KeyEnv.buildMap (fun i => some (Thunk.mk fun _ => get i)) order

def lookup (get : Nat → Option Group) (memo : Groups) (i : Nat) : Option Group :=
  match memo[i]? with
  | some t => t.get
  | none => get i

theorem lookup_groups (get : Nat → Option Group) (order : List Nat) :
    lookup get (groups get order) = get := by
  funext i
  let fill := fun i => some (Thunk.mk fun _ => get i)
  have h := KeyEnv.buildMap_inv fill order {} (fun _ => .inl (by simp)) i
  change (groups get order)[i]? = none ∨ (groups get order)[i]? = fill i at h
  unfold lookup
  rcases h with h | h <;> rw [h] <;> rfl

def collect (get : Nat → Option Group) (cid : Nat)
    (P : ChangeId → Bool) (key : Path) (ids : List Nat) : List Lines.Op :=
  ids.flatMap fun i => match get i with
    | none => []
    | some (id,g) => if id == cid || P id then lopsIn g.get key else []

def ops (R : Rd) (tag : Nat) (cached : Thunk (Option Group)) (cid : Nat)
    (P : ChangeId → Bool) (key : Path) (ids : List Nat) : List Lines.Op :=
  collect (groupRead R tag cached) cid P key ids

theorem ops_eq (R : Rd) (tag cid : Nat) (P : ChangeId → Bool) (key : Path) (ids : List Nat) :
    ops R tag (cacheGroup R.obj tag) cid P key ids =
      (((ids.filterMap fun i => (R.obj i).map Mochi.Forge.Thin.expandT).filter
        fun d => d.id == cid || P d.id).flatMap fun d => lopsIn (groupEdits d.edits) key) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [ops,collect,List.flatMap_cons,groupRead_eq] at ih ⊢
    cases ho : R.obj i with
    | none => simp only [ho,Option.map_none,List.filterMap_cons,List.nil_append,ih]
    | some o =>
      simp only [ho,Option.map_some,List.filterMap_cons,List.filter_cons]
      rw [ih]
      by_cases h : (o.id == cid || P o.id) = true
      · simp [makeGroup,Mochi.Forge.Thin.expandT,h,editGroup_get]
      · simp [makeGroup,Mochi.Forge.Thin.expandT,h,editGroup_get]

@[noinline] def spanFrom (R : Rd) (tag : Nat) (cached : Thunk (Option Group))
    (v : ReplyRd.View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t =>
    let get := groupRead R tag cached
    let memo := groups get R.storeOrder.toList
    (liveFiles v.tree t).map fun (f,p) =>
      (p,Thunk.mk fun _ => spanPrep (collect (lookup get memo) c.id P (fileKey f) (R.writers (fileKey f))))

def spanTab (R : Rd) (v : ReplyRd.View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  spanFrom R c.id (cacheGroup R.obj c.id) v c P

theorem spanTab_eq (R : Rd) (v : ReplyRd.View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    spanTab R v c P = ReplyRd.spanTabW R v c P := by
  unfold spanTab spanFrom ReplyRd.spanTabW
  have ho := ops_eq R c.id
  unfold ops at ho
  simp only [lookup_groups,ho,ReplyRd.writerChanges]
  rfl

end Mochi.Foot.LandSpan
