import Mochi.Impl.Fast.LinesOrderCache

namespace Mochi.Impl.Fast.FL
open Mochi.Lines

def badAt (s : FL) (x : Nat) : Bool :=
  s.verts.contains x && (s.incoming x).any (s.deadE) &&
    (s.incoming x).any (fun e => !s.deadE e)

structure ClassMemo where
  live : NSet := {}
  bad : NSet := {}
  targets : NMap (List Nat) := {}

/-- The incoming edge created by an insert targets its creator. Store only
outgoing targets and exceptions; the default is a safe over-approximation. -/
def ClassMemo.targetsAt (m : ClassMemo) (k : Nat) : List Nat :=
  if k % 2 = 0 then k / 2 :: m.targets.getD k [] else m.targets.getD k []

def ClassMemo.Covers (m : ClassMemo) (s : FL) : Prop :=
  ∀ y e, e ∈ s.incoming y → y ∈ m.targetsAt (eKey e)

structure ClassMemo.OK (m : ClassMemo) (s : FL) : Prop where
  live : ∀ x, m.live.contains x = s.alive x
  bad : ∀ x, m.bad.contains x = badAt s x
  covers : m.Covers s

def setBit (s : NSet) (x : Nat) (b : Bool) : NSet :=
  if b then s.insert x else s.erase x

theorem setBit_contains (s : NSet) (x y : Nat) (b : Bool) :
    (setBit s x b).contains y = if x = y then b else s.contains y := by
  cases b <;> simp only [setBit, Bool.false_eq_true, ↓reduceIte]
  · rw [Std.TreeSet.contains_erase]
    by_cases h : x = y <;> simp [h, Std.compare_eq_iff_eq, Ne.symm]
  · rw [pPresent_insert]
    by_cases h : x = y <;> simp [h]

def touchOne (s : FL) (m : ClassMemo) (x : Nat) : ClassMemo :=
  {m with live := setBit m.live x (s.alive x), bad := setBit m.bad x (badAt s x)}

def touch (s : FL) (m : ClassMemo) (xs : List Nat) : ClassMemo :=
  xs.foldl (touchOne s) m

theorem touch_live (s : FL) (m : ClassMemo) (xs : List Nat) (y : Nat) :
    (touch s m xs).live.contains y = if y ∈ xs then s.alive y else m.live.contains y := by
  induction xs generalizing m with
  | nil => simp [touch]
  | cons x xs ih =>
    simp only [touch, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [touchOne, setBit_contains, List.mem_cons]
    by_cases hx : x = y <;> by_cases hy : y ∈ xs <;> simp [hx, hy, Ne.symm]

theorem touch_bad (s : FL) (m : ClassMemo) (xs : List Nat) (y : Nat) :
    (touch s m xs).bad.contains y = if y ∈ xs then badAt s y else m.bad.contains y := by
  induction xs generalizing m with
  | nil => simp [touch]
  | cons x xs ih =>
    simp only [touch, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [touchOne, setBit_contains, List.mem_cons]
    by_cases hx : x = y <;> by_cases hy : y ∈ xs <;> simp [hx, hy, Ne.symm]

theorem touch_targets (s : FL) (m : ClassMemo) (xs : List Nat) :
    (touch s m xs).targets = m.targets := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih (touchOne s m x)


theorem touch_targetsAt (s : FL) (m : ClassMemo) (xs : List Nat) (k : Nat) :
    (touch s m xs).targetsAt k = m.targetsAt k := by
  simp only [ClassMemo.targetsAt, touch_targets]

theorem touch_ok {s t : FL} {m : ClassMemo} (h : m.OK s) (xs : List Nat)
    (hc : m.Covers t)
    (hl : ∀ x, x ∉ xs → s.alive x = t.alive x)
    (hb : ∀ x, x ∉ xs → badAt s x = badAt t x) : (touch t m xs).OK t := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [touch_live]
    split
    · rfl
    · next hn => rw [h.live, hl x hn]
  · intro x
    rw [touch_bad]
    split
    · rfl
    · next hn => rw [h.bad, hb x hn]
  · intro y e he
    rw [touch_targetsAt]
    exact hc y e he


theorem any_mem_congr {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, (h x hx) ▸ hp⟩
  · rintro ⟨x, hx, hq⟩
    exact ⟨x, hx, (h x hx).symm ▸ hq⟩

theorem all_mem_congr {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro hp x hx
    exact (h x hx) ▸ hp x hx
  · intro hq x hx
    exact (h x hx).symm ▸ hq x hx

def markDead (s : FL) (k : Nat) : FL := {s with dead := s.dead.insert k}

theorem markDead_other {s : FL} {m : ClassMemo} (h : m.Covers s)
    (k x : Nat) (hx : x ∉ m.targetsAt k) :
    s.alive x = (markDead s k).alive x ∧ badAt s x = badAt (markDead s k) x := by
  have hd (e : FEdge) (he : e ∈ s.incoming x) :
      s.deadE e = (markDead s k).deadE e := by
    have hn : k ≠ eKey e := by
      intro hk
      exact hx (hk ▸ h x e he)
    simp only [deadE, markDead, pPresent_insert, Bool.or_eq_right_iff_imp]
    simp [hn]
  have hal := all_mem_congr (s.incoming x) (fun e => !s.deadE e)
    (fun e => !(markDead s k).deadE e) (fun e he => congrArg not (hd e he))
  have had := any_mem_congr (s.incoming x) s.deadE (markDead s k).deadE hd
  have han := any_mem_congr (s.incoming x) (fun e => !s.deadE e)
    (fun e => !(markDead s k).deadE e) (fun e he => congrArg not (hd e he))
  constructor
  · change (s.verts.contains x && _) = (s.verts.contains x && _)
    exact congrArg (fun b => s.verts.contains x && b) hal
  · unfold badAt
    change (s.verts.contains x && _ && _) = (s.verts.contains x && _ && _)
    rw [had, han]
    rfl

def targetAdd (m : ClassMemo) (k y : Nat) : ClassMemo :=
  {m with targets := m.targets.insert k (y :: m.targets.getD k [])}

theorem tree_getD_insert {β : Type} (m : NMap β) (k x : Nat) (v d : β) :
    (m.insert k v).getD x d = if k = x then v else m.getD x d := by
  rw [Std.TreeMap.getD_insert]
  simp only [Std.compare_eq_iff_eq]

theorem targetAdd_raw_old (m : ClassMemo) (k y j x : Nat)
    (h : x ∈ m.targets.getD j []) : x ∈ (targetAdd m k y).targets.getD j [] := by
  simp only [targetAdd, tree_getD_insert]
  split
  · next he => subst j; exact List.mem_cons_of_mem _ h
  · exact h

theorem targetAdd_new (m : ClassMemo) (k y : Nat) :
    y ∈ (targetAdd m k y).targets.getD k [] := by
  simp [targetAdd, tree_getD_insert]


theorem raw_target_mem (m : ClassMemo) (k x : Nat) (h : x ∈ m.targets.getD k []) :
    x ∈ m.targetsAt k := by
  unfold ClassMemo.targetsAt
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem targetAdd_old (m : ClassMemo) (k y j x : Nat)
    (h : x ∈ m.targetsAt j) : x ∈ (targetAdd m k y).targetsAt j := by
  unfold ClassMemo.targetsAt at h ⊢
  by_cases he : j % 2 = 0 <;> simp only [he, ↓reduceIte] at h ⊢
  · rcases List.mem_cons.1 h with h | h
    · exact List.mem_cons.2 (.inl h)
    · exact List.mem_cons.2 (.inr (targetAdd_raw_old _ _ _ _ _ h))
  · exact targetAdd_raw_old _ _ _ _ _ h

def edgeTargets (e : FEdge) : List Nat :=
  match e.2.1 with
  | .atom y => [y]
  | _ => []

def targetEdge (m : ClassMemo) (e : FEdge) : ClassMemo :=
  match e.2.1 with
  | .atom y => if !e.2.2.2 && y == e.creator then m else targetAdd m (eKey e) y
  | _ => m

theorem targetEdge_old (m : ClassMemo) (e : FEdge) (k x : Nat)
    (h : x ∈ m.targetsAt k) : x ∈ (targetEdge m e).targetsAt k := by
  cases ht : e.2.1 with
  | start => simpa only [targetEdge, ht] using h
  | stop => simpa only [targetEdge, ht] using h
  | atom y =>
    simp only [targetEdge, ht]
    split
    · exact h
    · exact targetAdd_old _ _ _ _ _ h

theorem targetEdge_new (m : ClassMemo) (e : FEdge) (y : Nat)
    (ht : e.2.1 = .atom y) : y ∈ (targetEdge m e).targetsAt (eKey e) := by
  simp only [targetEdge, ht]
  split
  · next hc =>
    have good : e.2.2.2 = false ∧ y = e.creator := by
      simpa only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] using hc
    rw [good.2]
    simp [ClassMemo.targetsAt, eKey, FEdge.creator, good.1, Nat.mul_comm]
  · exact raw_target_mem _ _ _ (targetAdd_new m (eKey e) y)

theorem targetEdge_live (m : ClassMemo) (e : FEdge) :
    (targetEdge m e).live = m.live := by
  cases ht : e.2.1 <;> simp only [targetEdge, ht]
  split <;> rfl

theorem targetEdge_bad (m : ClassMemo) (e : FEdge) :
    (targetEdge m e).bad = m.bad := by
  cases ht : e.2.1 <;> simp only [targetEdge, ht]
  split <;> rfl

theorem targetEdge_ok {s : FL} {m : ClassMemo} (h : m.OK s) (e : FEdge) :
    (targetEdge m e).OK s := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [targetEdge_live]; exact h.live x
  · intro x; rw [targetEdge_bad]; exact h.bad x
  · intro y f hf; exact targetEdge_old m e _ _ (h.covers y f hf)

theorem targetEdge_cover {s : FL} {m : ClassMemo} (h : m.Covers s) (e : FEdge) :
    (targetEdge m e).Covers (addEdge s e) := by
  intro y f hf
  cases ht : e.2.1 with
  | start =>
    simp only [addEdge, incoming, ht] at hf
    exact targetEdge_old _ _ _ _ (h y f hf)
  | stop =>
    simp only [addEdge, incoming, ht] at hf
    exact targetEdge_old _ _ _ _ (h y f hf)
  | atom d =>
    simp only [addEdge, incoming, ht] at hf
    rw [tree_getD_insert] at hf
    split at hf
    · next hd =>
      subst y
      rcases List.mem_cons.1 hf with rfl | hf
      · exact targetEdge_new m f d ht
      · exact targetEdge_old _ _ _ _ (h d f hf)
    · exact targetEdge_old _ _ _ _ (h y f hf)

theorem addEdge_other (s : FL) (e : FEdge) (x : Nat) (hx : x ∉ edgeTargets e) :
    s.alive x = (addEdge s e).alive x ∧ badAt s x = badAt (addEdge s e) x := by
  have hin : (addEdge s e).incoming x = s.incoming x := by
    cases ht : e.2.1 with
    | start => simp [addEdge, incoming, ht]
    | stop => simp [addEdge, incoming, ht]
    | atom d =>
      have hn : d ≠ x := by intro hd; exact hx (by simp [edgeTargets, ht, hd])
      simp [addEdge, incoming, ht, tree_getD_insert, hn]
  constructor
  · unfold alive
    rw [hin]
    cases ht : e.2.1 <;> simp only [addEdge, ht, deadE] <;> rfl
  · unfold badAt
    rw [hin]
    cases ht : e.2.1 <;> simp only [addEdge, ht, deadE] <;> rfl

def addVert (s : FL) (i : Nat) : FL := {s with verts := s.verts.insert i}

theorem addVert_other (s : FL) (i x : Nat) (hx : x ∉ [i]) :
    s.alive x = (addVert s i).alive x ∧ badAt s x = badAt (addVert s i) x := by
  have hn : i ≠ x := by intro h; exact hx (by simp [h])
  have hv : (s.verts.insert i).contains x = s.verts.contains x := by
    rw [pPresent_insert]
    simp [hn]
  constructor
  · unfold alive
    simp only [addVert, hv]
    rfl
  · unfold badAt
    simp only [addVert, hv]
    rfl

theorem class_empty_ok : ClassMemo.OK {} FL.empty := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [empty, alive]
  · intro x
    simp [empty, badAt]
  · intro y e he
    simp [empty, incoming] at he

def classLive (m : ClassMemo) (ord : Array Nat) : Array (Nat × Nat) :=
  ((withRank ord.toList 1).filter fun p => m.live.contains p.1).toArray

theorem classLive_eq {s : FL} {m : ClassMemo} (h : m.OK s) (ord : Array Nat) :
    classLive m ord = liveOf s ord := by
  simp only [classLive, liveOf, h.live]

def classZombie (m : ClassMemo) : Bool := !m.bad.isEmpty

theorem classZombie_eq {s : FL} {m : ClassMemo} (h : m.OK s) :
    classZombie m = zombie s := by
  apply Bool.eq_iff_iff.2
  change (classZombie m = true) ↔ (zombie s = true)
  simp only [classZombie, Bool.not_eq_true',
    Std.TreeSet.isEmpty_eq_false_iff_exists_contains_eq_true, zombie, List.any_eq_true,
    h.bad, badAt, Bool.and_eq_true, Std.TreeSet.mem_toList,
    Std.TreeSet.mem_iff_contains, and_assoc]

#print axioms touch_ok
#print axioms markDead_other
#print axioms targetEdge_cover
#print axioms addEdge_other
#print axioms addVert_other
#print axioms class_empty_ok
#print axioms classLive_eq
#print axioms classZombie_eq
end Mochi.Impl.Fast.FL
