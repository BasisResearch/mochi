import Mochi.Forge.SitePl5

/-!
# C16-R-disk S5: placing lines without copying the gap buffer

`shiftL`, `shiftLT`, `setDead` and `placeT` read a field of their state after (or while) they
update it, so the state is shared when it is updated and the runtime copies its arrays: every
one-line cursor move copies the file. These versions read what they need first and take the
state apart before updating it, so each update is in place when the state is unique. Each is
the same function (`*2_eq`), and `placeRunT` runs as `placeRunT2` in compiled code
(`@[csimp] placeRunT_eq_placeRunT2`).
-/

namespace Mochi.Impl.LinesS
open Mochi.Lines
namespace CS

def shiftL2 (s : CS) : CS :=
  let a := s.pre.back!
  let b := s.preL.back!
  match s with
  | ⟨pre, preL, post, postL, set, last, lastV⟩ => ⟨pre.pop, preL.pop, post.push a, postL.push b, set, last, lastV⟩

def shiftR2 (s : CS) : CS :=
  let a := s.post.back!
  let b := s.postL.back!
  match s with
  | ⟨pre, preL, post, postL, set, last, lastV⟩ => ⟨pre.push a, preL.push b, post.pop, postL.pop, set, last, lastV⟩

theorem shiftL2_eq (s : CS) : shiftL2 s = shiftL s := by cases s; rfl
theorem shiftR2_eq (s : CS) : shiftR2 s = shiftR s := by cases s; rfl

def setDead2 (s : CS) (k : Nat) : CS :=
  if k < s.pre.size then
    match s with
    | ⟨pre, preL, post, postL, set, _, lastV⟩ => ⟨pre, preL.set! k false, post, postL, set, k, lastV⟩
  else
    let j := s.post.size - 1 - (k - s.pre.size)
    match s with
    | ⟨pre, preL, post, postL, set, _, lastV⟩ => ⟨pre, preL, post, postL.set! j false, set, k, lastV⟩

theorem setDead2_eq (s : CS) (k : Nat) : setDead2 s k = setDead s k := by
  cases s; unfold setDead2 setDead; split <;> rfl

namespace CT

def shiftLT2 (t : CT) : CT :=
  let a := t.c.pre.back!
  match t with
  | ⟨c, preS⟩ => ⟨shiftL2 c, preS.erase a⟩

def shiftRT2 (t : CT) : CT :=
  let a := t.c.post.back!
  match t with
  | ⟨c, preS⟩ => ⟨shiftR2 c, preS.insert a⟩

theorem shiftLT2_eq (t : CT) : shiftLT2 t = shiftLT t := by
  cases t; simp only [shiftLT2, shiftLT, shiftL2_eq]
theorem shiftRT2_eq (t : CT) : shiftRT2 t = shiftRT t := by
  cases t; simp only [shiftRT2, shiftRT, shiftR2_eq]

def moveLT2 (t : CT) (i : Nat) : CT :=
  if h : i < t.c.pre.size then moveLT2 (shiftLT2 t) i else t
termination_by t.c.pre.size
decreasing_by rw [shiftLT2_eq]; simp [shiftLT, shiftL]; omega

def moveRT2 (t : CT) (i : Nat) : CT :=
  if h : t.c.pre.size < i ∧ 0 < t.c.post.size then moveRT2 (shiftRT2 t) i else t
termination_by t.c.post.size
decreasing_by rw [shiftRT2_eq]; simp [shiftRT, shiftR]; omega

theorem moveLT2_eq (t : CT) (i : Nat) : moveLT2 t i = moveLT t i := by
  rw [moveLT2, moveLT]
  split
  · rw [shiftLT2_eq, moveLT2_eq]
  · rfl
termination_by t.c.pre.size
decreasing_by simp [shiftLT, shiftL]; omega

theorem moveRT2_eq (t : CT) (i : Nat) : moveRT2 t i = moveRT t i := by
  rw [moveRT2, moveRT]
  split
  · rw [shiftRT2_eq, moveRT2_eq]
  · rfl
termination_by t.c.post.size
decreasing_by simp [shiftRT, shiftR]; omega

def moveToT2 (t : CT) (i : Nat) : CT := if i < t.c.pre.size then moveLT2 t i else moveRT2 t i

theorem moveToT2_eq (t : CT) (i : Nat) : moveToT2 t i = moveToT t i := by
  unfold moveToT2 moveToT; split <;> simp only [moveLT2_eq, moveRT2_eq]

/-- `placeT`, reading the state before moving its cursor. -/
def placeT2 (o : Op) (t : CT) : Option CT :=
  match o.raw with
  | .ins u v =>
    if t.c.set.contains o.id then none else
    match iuT t u with
    | some i =>
      let hv := hintV t.c v
      let lastV := t.c.lastV
      let sz := t.c.size
      let ys := match v with
        | .atom y => t.c.set.contains y
        | _ => false
      let t' := moveToT2 t i
      let ok := match v with
        | .start => false
        | .stop => decide (i < sz + 1)
        | .atom y => decide (i ≤ sz) && ys && !t'.preS.contains y
      if ok then
        match t' with
        | ⟨⟨pre, preL, post, postL, set, _, _⟩, preS⟩ =>
          some ⟨⟨pre.push o.id, preL.push true, post, postL, set.insert o.id, i, (hv.map (· + 1)).getD lastV⟩,
            preS.insert o.id⟩
      else none
    | none => none
  | .del x =>
    if t.c.set.contains x then
      match findT t x with
      | some k =>
        match t with
        | ⟨c, preS⟩ => some ⟨setDead2 c k, preS⟩
      | none => some t
    else none

theorem placeT2_eq (o : Op) (t : CT) : placeT2 o t = placeT o t := by
  rcases o with ⟨oid, raw, past⟩
  cases raw with
  | ins u v =>
    simp only [placeT2, placeT, moveToT2_eq]
    split
    · rfl
    · cases iuT t u with
      | none => rfl
      | some i =>
        simp only []
        cases v <;> simp [okT]
  | del x =>
    simp only [placeT2, placeT]
    split
    · cases findT t x with
      | none => rfl
      | some k => cases t; simp only [setDead2_eq]
    · rfl

def placeRunT2 (l : List Lines.Op) (t : CT) : Option CT := l.foldlM (fun t o => placeT2 o t) t

@[csimp] theorem placeRunT_eq_placeRunT2 : @placeRunT = @placeRunT2 := by
  funext l t
  unfold placeRunT placeRunT2
  simp only [placeT2_eq]

end CT
end CS
end Mochi.Impl.LinesS
