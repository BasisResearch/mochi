import Mochi.Impl.TreeSnap
import Mochi.Impl.WorkspaceDefs

/-!
# C16-R-disk S2: the head tree with pasts cut to one inode

`TreeK.flatten` and `kindOf` read an op's past only to ask whether another op
on the same inode happened before it. So replacing every op's past by any list
that answers those questions the same way changes neither (`flatten_map`,
`kindOf_map`): the site's head tree can be built with each op's past cut to
the earlier ops on its inode, which is small, instead of the ids of every tree
op in its change's ancestry.
-/

namespace Mochi.Forge.HeadTree

open Mochi.Tree Mochi.Impl.TreeK

/-- `g` keeps ids and raws, and happens-before between ops on one inode. -/
structure Keeps (T : List Op) (g : Op → Op) : Prop where
  id : ∀ o, (g o).id = o.id
  raw : ∀ o, (g o).raw = o.raw
  hb : ∀ a ∈ T, ∀ b ∈ T, a.inode = b.inode → hb (g a) (g b) = hb a b

theorem inode_g {g : Op → Op} (hid : ∀ o, (g o).id = o.id) (hraw : ∀ o, (g o).raw = o.raw) (o : Op) :
    (g o).inode = o.inode := by
  unfold Op.inode; rw [hraw, hid]

theorem effect_g {g : Op → Op} (hraw : ∀ o, (g o).raw = o.raw) (o : Op) : (g o).effect = o.effect := by
  unfold Op.effect; rw [hraw]

theorem anyC {α : Type} {l : List α} {f h : α → Bool} (e : ∀ x ∈ l, f x = h x) : l.any f = l.any h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, e a (List.mem_cons_self ..), ih fun x hx => e x (List.mem_cons_of_mem _ hx)]

theorem filterMapC {α β : Type} {l : List α} {f h : α → Option β} (e : ∀ x ∈ l, f x = h x) :
    l.filterMap f = l.filterMap h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, e a (List.mem_cons_self ..), ih fun x hx => e x (List.mem_cons_of_mem _ hx)]

section
variable {T : List Op} {g : Op → Op} (K : Keeps T g)
include K

theorem support_map : support (T.map g) = support T := by
  unfold support; rw [List.map_map]
  congr 1; apply List.map_congr_left; intro o _; exact inode_g K.id K.raw o

theorem aliveTargets_map (f : Inode) : aliveTargets' (T.map g) f = aliveTargets' T f := by
  unfold aliveTargets'
  simp only
  have hf : (T.map g).filter (·.inode == f) = (T.filter (·.inode == f)).map g := by
    rw [List.filter_map]; congr 1
    apply List.filter_congr; intro o _; simp [Function.comp, inode_g K.id K.raw]
  rw [hf, List.filterMap_map]
  apply filterMapC
  intro o ho
  have hoT := (List.mem_filter.1 ho).1
  have hof : o.inode = f := by simpa using (List.mem_filter.1 ho).2
  have hany : ((T.filter (·.inode == f)).map g).any (hb (g o) ·) = (T.filter (·.inode == f)).any (hb o ·) := by
    rw [List.any_map]
    apply anyC
    intro b hb'
    have hbT := (List.mem_filter.1 hb').1
    have hbf : b.inode = f := by simpa using (List.mem_filter.1 hb').2
    exact K.hb o hoT b hbT (hof.trans hbf.symm)
  simp only [Function.comp, hany, effect_g K.raw]

theorem placeOf_map (f : Inode) : placeOf (T.map g) f = placeOf T f := by
  unfold placeOf; rw [aliveTargets_map K]

theorem placesOf_map : placesOf (T.map g) = placesOf T := by
  unfold placesOf; rw [support_map K]; simp only [placeOf_map K]

/-- **Flattening reads pasts only on one inode.** -/
theorem flatten_map : flatten ⟨T.map g⟩ = flatten ⟨T⟩ := by
  unfold flatten; simp only; rw [placesOf_map K]

end

theorem kindOf_map {g : Op → Op} (hid : ∀ o, (g o).id = o.id) (hraw : ∀ o, (g o).raw = o.raw)
    (T : List Op) (f : Inode) : kindOf (T.map g) f = kindOf T f := by
  unfold kindOf
  rw [List.findSome?_map]
  congr 1; funext o; simp only [Function.comp, hraw, hid]

theorem liveFiles_map {g : Op → Op} (hid : ∀ o, (g o).id = o.id) (hraw : ∀ o, (g o).raw = o.raw)
    (T : List Op) (t : List (Inode × Loc)) :
    Mochi.Impl.liveFiles (T.map g) t = Mochi.Impl.liveFiles T t := by
  unfold Mochi.Impl.liveFiles; simp only [kindOf_map hid hraw]

end Mochi.Forge.HeadTree
