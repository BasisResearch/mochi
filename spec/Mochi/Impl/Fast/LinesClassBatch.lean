import Mochi.Impl.Fast.LinesClass

namespace Mochi.Impl.Fast.FL

def markDirty (d : NSet) (xs : List Nat) : NSet :=
  xs.foldl (fun d x => d.insert x) d

theorem markDirty_true (d : NSet) (xs : List Nat) (x : Nat) :
    (markDirty d xs).contains x = true ↔ d.contains x = true ∨ x ∈ xs := by
  induction xs generalizing d with
  | nil => simp [markDirty]
  | cons y ys ih =>
    simp only [markDirty, List.foldl_cons] at ih ⊢
    rw [ih, pPresent_insert, Bool.or_eq_true, beq_iff_eq]
    simp only [List.mem_cons]
    constructor
    · rintro ((hy | hd) | hl)
      · exact .inr (.inl hy.symm)
      · exact .inl hd
      · exact .inr (.inr hl)
    · rintro (hd | hy | hl)
      · exact .inl (.inr hd)
      · exact .inl (.inl hy.symm)
      · exact .inr hl

theorem markDirty_false (d : NSet) (xs : List Nat) (x : Nat)
    (h : (markDirty d xs).contains x = false) :
    d.contains x = false ∧ x ∉ xs := by
  constructor
  · cases hd : d.contains x with
    | false => rfl
    | true =>
      have ht := (markDirty_true d xs x).2 (.inl hd)
      rw [h] at ht
      cases ht
  · intro hx
    have ht := (markDirty_true d xs x).2 (.inr hx)
    rw [h] at ht
    cases ht

structure PendingClass where
  snap : FL
  memo : ClassMemo
  dirty : NSet := {}

structure PendingClass.OK (p : PendingClass) : Prop where
  live : ∀ x, p.dirty.contains x = false → p.memo.live.contains x = p.snap.alive x
  bad : ∀ x, p.dirty.contains x = false → p.memo.bad.contains x = badAt p.snap x
  covers : p.memo.Covers p.snap

theorem pending_empty_ok {s : FL} {m : ClassMemo} (h : m.OK s) :
    PendingClass.OK ⟨s, m, {}⟩ := ⟨fun x _ => h.live x, fun x _ => h.bad x, h.covers⟩

def pendingMarkDead (p : PendingClass) (k : Nat) : PendingClass :=
  {p with
    snap := markDead p.snap k
    dirty := markDirty p.dirty (p.memo.targetsAt k)}

theorem pendingMarkDead_eq (p : PendingClass) (k : Nat) :
    (pendingMarkDead p k).snap = {p.snap with dead := p.snap.dead.insert k} := rfl

theorem pendingMarkDead_ok {p : PendingClass} (h : p.OK) (k : Nat) :
    (pendingMarkDead p k).OK := by
  refine ⟨?_, ?_, h.covers⟩
  · intro x hx
    obtain ⟨hd, hn⟩ := markDirty_false _ _ x hx
    exact (h.live x hd).trans (markDead_other h.covers k x hn).1
  · intro x hx
    obtain ⟨hd, hn⟩ := markDirty_false _ _ x hx
    exact (h.bad x hd).trans (markDead_other h.covers k x hn).2

def pendingAddEdge (p : PendingClass) (e : FEdge) : PendingClass :=
  {snap := addEdge p.snap e, memo := targetEdge p.memo e,
    dirty := markDirty p.dirty (edgeTargets e)}

theorem pendingAddEdge_eq (p : PendingClass) (e : FEdge) :
    (pendingAddEdge p e).snap = addEdge p.snap e := rfl

theorem pendingAddEdge_ok {p : PendingClass} (h : p.OK) (e : FEdge) :
    (pendingAddEdge p e).OK := by
  refine ⟨?_, ?_, targetEdge_cover h.covers e⟩
  · intro x hx
    obtain ⟨hd, hn⟩ := markDirty_false _ _ x hx
    change (targetEdge p.memo e).live.contains x = (addEdge p.snap e).alive x
    rw [targetEdge_live]
    exact (h.live x hd).trans (addEdge_other p.snap e x hn).1
  · intro x hx
    obtain ⟨hd, hn⟩ := markDirty_false _ _ x hx
    change (targetEdge p.memo e).bad.contains x = badAt (addEdge p.snap e) x
    rw [targetEdge_bad]
    exact (h.bad x hd).trans (addEdge_other p.snap e x hn).2

def pendingAddVert (p : PendingClass) (i : Nat) : PendingClass :=
  {p with snap := addVert p.snap i, dirty := markDirty p.dirty [i]}

theorem pendingAddVert_eq (p : PendingClass) (i : Nat) :
    (pendingAddVert p i).snap = {p.snap with verts := p.snap.verts.insert i} := rfl

theorem pendingAddVert_ok {p : PendingClass} (h : p.OK) (i : Nat) :
    (pendingAddVert p i).OK := by
  refine ⟨?_, ?_, h.covers⟩
  · intro x hx
    obtain ⟨hd, hn⟩ := markDirty_false _ _ x hx
    exact (h.live x hd).trans (addVert_other p.snap i x hn).1
  · intro x hx
    obtain ⟨hd, hn⟩ := markDirty_false _ _ x hx
    exact (h.bad x hd).trans (addVert_other p.snap i x hn).2


def pendingKillIns (E : Env) (o : COp) (p : PendingClass) (e : FEdge) : PendingClass :=
  match e.2.1 with
  | .atom y => if (p.snap.dels.getD y []).any (fun q => match E.ops[q]? with
      | some q => E.hb o q
      | none => false) then pendingMarkDead p (eKey e) else p
  | _ => p

theorem pendingKillIns_eq (E : Env) (o : COp) (p : PendingClass) (e : FEdge) :
    (pendingKillIns E o p e).snap = killIns E o p.snap e := by
  unfold pendingKillIns killIns
  cases e.2.1 <;> simp only
  split
  · next h1 =>
    split
    · rfl
    · next h2 => exact False.elim (h2 h1)
  · next h1 =>
    split
    · next h2 => exact False.elim (h1 h2)
    · rfl

theorem pendingKillIns_ok (E : Env) (o : COp) {p : PendingClass}
    (h : p.OK) (e : FEdge) : (pendingKillIns E o p e).OK := by
  unfold pendingKillIns
  cases e.2.1 <;> simp only
  · exact h
  · split
    · exact pendingMarkDead_ok h _
    · exact h
  · exact h

def pendingDeadFold (p : PendingClass) (es : List FEdge) : PendingClass :=
  es.foldl (fun p e => pendingMarkDead p (eKey e)) p

theorem pendingDeadFold_eq (p : PendingClass) (es : List FEdge) :
    (pendingDeadFold p es).snap =
      {p.snap with dead := es.foldl (fun d e => d.insert (eKey e)) p.snap.dead} := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    simp only [pendingDeadFold, List.foldl_cons] at ih ⊢
    rw [ih]
    rfl

theorem pendingDeadFold_ok {p : PendingClass} (h : p.OK) (es : List FEdge) :
    (pendingDeadFold p es).OK := by
  induction es generalizing p with
  | nil => exact h
  | cons e es ih => exact ih (pendingMarkDead_ok h (eKey e))

def pendingStep (E : Env) (o : COp) (p : PendingClass) : PendingClass :=
  let s := p.snap
  let p := {p with snap := {s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id}}
  match o.raw with
  | .ins u v =>
    let e₁ : FEdge := (u, .atom o.id, o.id, false)
    let e₂ : FEdge := (.atom o.id, v, o.id, true)
    let a := pendingAddVert p o.id
    let b := pendingAddEdge a e₁
    let c := pendingAddEdge b e₂
    let d := pendingKillIns E o c e₁
    pendingKillIns E o d e₂
  | .del x =>
    let s := p.snap
    let p := {p with snap := {s with dels := s.dels.insert x (o.id :: s.dels.getD x [])}}
    let ks := (s.inc.getD x []).filter fun e => match E.ops[e.creator]? with
      | some c => E.hb c o
      | none => false
    pendingDeadFold p ks

theorem pendingStep_eq (E : Env) (o : COp) (p : PendingClass) :
    (pendingStep E o p).snap = step E o p.snap := by
  cases hr : o.raw with
  | ins u v => simp only [pendingStep, step, hr, pendingKillIns_eq, pendingAddEdge_eq,
      pendingAddVert_eq]
  | del x =>
    simp only [pendingStep, step, hr, pendingDeadFold_eq]
    rfl

theorem pendingStep_ok (E : Env) (o : COp) {p : PendingClass} (h : p.OK) :
    (pendingStep E o p).OK := by
  have base : PendingClass.OK {p with snap := {p.snap with
      opsRev := o.id :: p.snap.opsRev, has := p.snap.has.insert o.id}} :=
    ⟨h.live, h.bad, h.covers⟩
  cases hr : o.raw with
  | ins u v =>
    simp only [pendingStep, hr]
    exact pendingKillIns_ok E o
      (pendingKillIns_ok E o
        (pendingAddEdge_ok (pendingAddEdge_ok (pendingAddVert_ok base o.id) _) _) _) _
  | del x =>
    simp only [pendingStep, hr]
    apply pendingDeadFold_ok
    exact ⟨h.live, h.bad, h.covers⟩

def pendingApply (E : Env) (ids : List Nat) (p : PendingClass) : PendingClass :=
  ids.foldl (fun p i => if p.snap.has.contains i then p else match E.ops[i]? with
    | some o => pendingStep E o p
    | none => p) p

theorem pendingApply_eq (E : Env) (ids : List Nat) (p : PendingClass) :
    (pendingApply E ids p).snap = apply E ids p.snap := by
  induction ids generalizing p with
  | nil => rfl
  | cons i ids ih =>
    simp only [pendingApply, apply, List.foldl_cons] at ih ⊢
    split
    · exact ih p
    · cases ho : E.ops[i]? with
      | none => exact ih p
      | some o =>
        simp only
        rw [ih, pendingStep_eq]

theorem pendingApply_ok (E : Env) (ids : List Nat) {p : PendingClass} (h : p.OK) :
    (pendingApply E ids p).OK := by
  induction ids generalizing p with
  | nil => exact h
  | cons i ids ih =>
    simp only [pendingApply, List.foldl_cons]
    split
    · exact ih h
    · cases ho : E.ops[i]? with
      | none => exact ih h
      | some o => exact ih (pendingStep_ok E o h)

def pendingFinish (p : PendingClass) : FL × ClassMemo :=
  (p.snap, touch p.snap p.memo p.dirty.toList)

theorem pendingFinish_ok {p : PendingClass} (h : p.OK) :
    (pendingFinish p).2.OK (pendingFinish p).1 := by
  have hd (x : Nat) (hx : x ∉ p.dirty.toList) : p.dirty.contains x = false := by
    simp only [Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains] at hx
    exact Bool.eq_false_iff.2 hx
  simp only [pendingFinish]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [touch_live]
    split
    · rfl
    · next hn => exact h.live x (hd x hn)
  · intro x
    rw [touch_bad]
    split
    · rfl
    · next hn => exact h.bad x (hd x hn)
  · intro y e he
    rw [touch_targetsAt]
    exact h.covers y e he

def classApplyBatch (E : Env) (ids : List Nat) (s : FL) (m : ClassMemo) : FL × ClassMemo :=
  pendingFinish (pendingApply E ids ⟨s, m, {}⟩)

theorem classApplyBatch_eq (E : Env) (ids : List Nat) (s : FL) (m : ClassMemo) :
    (classApplyBatch E ids s m).1 = apply E ids s := pendingApply_eq E ids _

theorem classApplyBatch_ok (E : Env) (ids : List Nat) {s : FL} {m : ClassMemo}
    (h : m.OK s) : (classApplyBatch E ids s m).2.OK (classApplyBatch E ids s m).1 :=
  pendingFinish_ok (pendingApply_ok E ids (pending_empty_ok h))

#print axioms pendingStep_eq
#print axioms pendingStep_ok
#print axioms pendingApply_eq
#print axioms pendingApply_ok
#print axioms pendingFinish_ok
#print axioms classApplyBatch_eq
#print axioms classApplyBatch_ok
end Mochi.Impl.Fast.FL
