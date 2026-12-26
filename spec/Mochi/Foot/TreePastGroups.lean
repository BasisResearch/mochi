import Mochi.Foot.TreePastSafe
namespace Mochi.Foot.TreePastGroups
open Mochi Mochi.Impl Mochi.Impl.Fast

/-! Per-inode groups for `TreePastSafe.expand`, without re-filtering `pre` per op.

Since `treeExp` builds a past NEWEST FIRST, so do these: `m` holds each inode's ids in
exactly the order the op's past wants them, and nothing here reverses anything any more.
-/

def OK (index : Std.HashMap Nat Tree.Inode) (m : Std.HashMap Tree.Inode (List Nat)) (pre : List Nat) : Prop :=
  ∀ f, m.getD f [] = pre.filter fun i => index[i]? == some f

def put (index : Std.HashMap Nat Tree.Inode) (m : Std.HashMap Tree.Inode (List Nat)) (i : Nat) :
    Std.HashMap Tree.Inode (List Nat) :=
  match index[i]? with
  | none => m
  | some f => m.insert f (i :: m.getD f [])

theorem put_get (index : Std.HashMap Nat Tree.Inode) (m : Std.HashMap Tree.Inode (List Nat)) (i f : Nat) :
    (put index m i).getD f [] = if index[i]? == some f then i :: m.getD f [] else m.getD f [] := by
  cases hi : index[i]? with
  | none => simp [put,hi]
  | some g =>
    by_cases h : g = f
    · subst g; simp [put,hi]
    · simp [put,hi,h,Std.HashMap.getD_insert]

/-- Putting an id makes it the NEWEST of its inode, which is the front of the past. -/
theorem put_ok (index : Std.HashMap Nat Tree.Inode) (m : Std.HashMap Tree.Inode (List Nat))
    (pre : List Nat) (h : OK index m pre) (i : Nat) : OK index (put index m i) (i :: pre) := by
  intro f
  rw [put_get,h f]
  by_cases hi : index[i]? == some f
  · simp [hi]
  · simp [hi]

/-- `foldr`, so that the head of `pre` -- the newest id -- is put last and ends up first. -/
def groups (index : Std.HashMap Nat Tree.Inode) (pre : List Nat) : Std.HashMap Tree.Inode (List Nat) :=
  pre.foldr (fun i m => put index m i) {}

theorem groups_ok (index : Std.HashMap Nat Tree.Inode) (pre : List Nat) : OK index (groups index pre) pre := by
  unfold groups
  induction pre with
  | nil => intro f; simp
  | cons i pre ih => exact List.foldr_cons .. ▸ put_ok index _ pre ih i

def top (index : Std.HashMap Nat Tree.Inode) (pre : List Nat)
    (m : Std.HashMap Tree.Inode (List Nat)) (e : CEdit) : Tree.Op :=
  let o : Tree.Op := ⟨e.id,e.traw,[]⟩
  {o with past := match index[e.id]? with
    | none => pre
    | some _ => m.getD o.inode []}

theorem top_eq (index : Std.HashMap Nat Tree.Inode) (pre : List Nat)
    (m : Std.HashMap Tree.Inode (List Nat)) (h : OK index m pre) (e : CEdit) :
    top index pre m e = TreePastSafe.retain index ⟨e.id,e.traw,pre⟩ := by
  unfold OK at h
  unfold top TreePastSafe.retain
  cases hi : index[e.id]? with
  | none => simp [hi]
  | some f => simp only [hi,TreePastCut.cut,h]; rfl

def go (index : Std.HashMap Nat Tree.Inode) (pre : List Nat)
    (m : Std.HashMap Tree.Inode (List Nat)) : List CEdit → List Tree.Op
  | [] => []
  | e::es => top index pre m e :: go index (e.id::pre) (put index m e.id) es

theorem go_eq (index : Std.HashMap Nat Tree.Inode) (pre : List Nat)
    (m : Std.HashMap Tree.Inode (List Nat)) (h : OK index m pre) (es : List CEdit) :
    go index pre m es = TreePastSafe.expand index pre es := by
  induction es generalizing pre m with
  | nil => rfl
  | cons e es ih =>
    rw [go,TreePastSafe.expand,top_eq index pre m h e]
    exact congrArg _ (ih (e.id :: pre) (put index m e.id) (put_ok index m pre h e.id))

def expand (index : Std.HashMap Nat Tree.Inode) (pre : List Nat) (es : List CEdit) : List Tree.Op :=
  go index pre (groups index pre) es

theorem expand_eq (index : Std.HashMap Nat Tree.Inode) (pre : List Nat) (es : List CEdit) :
    expand index pre es = TreePastSafe.expand index pre es :=
  go_eq index pre (groups index pre) (groups_ok index pre) es

#print axioms put_get
#print axioms put_ok
#print axioms groups_ok
#print axioms top_eq
#print axioms go_eq
#print axioms expand_eq
end Mochi.Foot.TreePastGroups
