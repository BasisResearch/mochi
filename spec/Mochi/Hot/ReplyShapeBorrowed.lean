import Mochi.Hot.ReplyShape

/-! Traverse inherited edit lists without consuming their nodes. Reuse one
line marker while its key is unchanged; all values equal the old shape store. -/
namespace Mochi.Impl.Agent.ReplyShapeBorrowed
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

@[noinline] def sameList (a b : @& List String) : Bool :=
  match a,b with
  | [],[] => true
  | x :: xs,y :: ys => x == y && sameList xs ys
  | _,_ => false

theorem sameList_eq (a b : List String) : sameList a b = (a == b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b <;> simp [sameList,ih,List.beq]

@[noinline] def samePath (p : @& Path) (k : @& String) (ks : @& List String) : Bool :=
  match p with
  | [] => false
  | q :: qs => q == k && sameList qs ks

theorem samePath_eq (p : Path) (k : String) (ks : List String) :
    samePath p k ks = (p == k :: ks) := by
  cases p <;> simp [samePath,sameList_eq,List.beq]

abbrev Cache := Option (Path × Edit R)

def ofKey : Path → Edit R
  | [] => ⟨[],(⟨0,.rm 0,[]⟩ : Tree.Op)⟩
  | k :: ks => ⟨k :: ks,ReplyShape.blank⟩

def Good : Cache → Prop
  | none => True
  | some (p,e) => e = ofKey p

@[noinline] def step (cache : Cache) (e : @& CEdit) : Edit R × Cache :=
  match e with
  | .tree i r => (⟨[],(⟨i,r,[]⟩ : Tree.Op)⟩,cache)
  | .line k ks _ _ =>
    match cache with
    | some (q,v) => if samePath q k ks then (v,cache) else
        let p := k :: ks
        let ed := ofKey p
        (ed,some (p,ed))
    | none =>
      let p := k :: ks
      let ed := ofKey p
      (ed,some (p,ed))

theorem step_spec (cache : Cache) (e : CEdit) (h : Good cache) :
    (step cache e).1 = ReplyShape.compactEdit e ∧ Good (step cache e).2 := by
  cases e with
  | tree i r => exact ⟨rfl,h⟩
  | line k ks i r =>
    cases cache with
    | none => exact ⟨rfl,rfl⟩
    | some pair =>
      obtain ⟨q,v⟩ := pair
      change v = ofKey q at h
      by_cases he : q = k :: ks
      · subst q
        simp only [step,samePath_eq,beq_self_eq_true,↓reduceIte,h]
        exact ⟨rfl,rfl⟩
      · have hb : (q == k :: ks) = false := by simp [he]
        simp only [step,samePath_eq,hb,Bool.false_eq_true,↓reduceIte]
        exact ⟨rfl,rfl⟩

@[noinline] def go (es : @& List CEdit) (cache : Cache) (out : Array (Edit R)) : List (Edit R) :=
  match es with
  | [] => out.toList
  | e :: rest =>
    let s := step cache e
    go rest s.2 (out.push s.1)

theorem go_eq (es : List CEdit) (cache : Cache) (out : Array (Edit R)) (h : Good cache) :
    go es cache out = out.toList ++ es.map ReplyShape.compactEdit := by
  induction es generalizing cache out with
  | nil => simp [go]
  | cons e es ih =>
    have hs := step_spec cache e h
    rw [go,ih _ _ hs.2]
    simp only [Array.toList_push,hs.1,List.map_cons,List.append_assoc,List.singleton_append]

@[noinline] def compact (o : @& CObj) : Change R :=
  ⟨o.id,o.deps,go o.edits none #[],o.reads,o.info⟩

theorem compact_eq (o : CObj) : compact o = ReplyShape.compact o := by
  simp only [compact,go_eq _ _ _ (show Good none from True.intro),Array.toList_empty,List.nil_append]
  rfl

def store (st : FState) : List (Change R) :=
  st.storeOrder.toList.filterMap fun i => st.changes[i]?.map compact

theorem store_eq (st : FState) : store st = ReplyShape.store st := by
  unfold store ReplyShape.store
  rw [show compact = ReplyShape.compact from funext compact_eq]

@[csimp] theorem store_compiler : @ReplyShape.store = @store := by
  funext st
  exact (store_eq st).symm

end Mochi.Impl.Agent.ReplyShapeBorrowed
