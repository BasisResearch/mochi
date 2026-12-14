import Mochi.Impl.Fast.LinesSharedEq

namespace Mochi.Impl.Fast.FL
open Mochi.Lines

def ReachIncl (a b : Std.HashSet Nat) : Prop := ∀ x, a.contains x = true → b.contains x = true

def reachStep (s : FL) (y : Nat) (r : Std.HashSet Nat) : Std.HashSet Nat :=
  if (s.incoming y).any (fun e => r.contains (aKey e.1)) then r.insert (aKey (.atom y)) else r

theorem reachStep_grows (s : FL) (y : Nat) (r : Std.HashSet Nat) : ReachIncl r (reachStep s y r) := by
  intro x hx
  unfold reachStep
  split
  · simp only [Std.HashSet.contains_insert, Bool.or_eq_true]
    exact Or.inr hx
  · exact hx

theorem incoming_mono (s : FL) (y : Nat) (a b : Std.HashSet Nat) (h : ReachIncl a b)
    (ha : (s.incoming y).any (fun e => a.contains (aKey e.1)) = true) :
    (s.incoming y).any (fun e => b.contains (aKey e.1)) = true := by
  obtain ⟨e, he, ha⟩ := List.any_eq_true.1 ha
  exact List.any_eq_true.2 ⟨e, he, h _ ha⟩

theorem reachStep_mono (s : FL) (y : Nat) (a b : Std.HashSet Nat) (h : ReachIncl a b) :
    ReachIncl (reachStep s y a) (reachStep s y b) := by
  unfold reachStep
  by_cases ha : (s.incoming y).any (fun e => a.contains (aKey e.1)) = true
  · rw [if_pos ha, if_pos (incoming_mono s y a b h ha)]
    intro x hx
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (h x hx)
  · rw [if_neg ha]
    intro x hx
    exact reachStep_grows s y b x (h x hx)

theorem segLoop_mono (s : FL) (ord : Array Nat) (n k : Nat) (a b : Std.HashSet Nat)
    (h : ReachIncl a b) : ReachIncl (segLoop s ord n k a) (segLoop s ord n k b) := by
  induction n generalizing k a b with
  | zero => exact h
  | succ n ih => exact ih (k+1) _ _ (reachStep_mono s ord[k]! a b h)

theorem segLoop_add (s : FL) (ord : Array Nat) (a b k : Nat) (r : Std.HashSet Nat) :
    segLoop s ord (a+b) k r = segLoop s ord b (k+a) (segLoop s ord a k r) := by
  induction a generalizing k r with
  | zero => simp [segLoop]
  | succ a ih =>
    rw [Nat.succ_add, segLoop, ih]
    simp only [segLoop]
    congr 1 <;> omega

theorem segReachF_trans (s : FL) (ord : Array Nat) (ra rb rc : Nat)
    (hab : ra < rb) (hbc : rb < rc) (ha : segReachF s ord ra rb = true)
    (hb : segReachF s ord rb rc = true) : segReachF s ord ra rc = true := by
  let start : Std.HashSet Nat := ({} : Std.HashSet Nat).insert (aKey (.atom ord[ra-1]!))
  let mid := segLoop s ord (rb-1-ra) ra start
  have step : segLoop s ord 1 (rb-1) mid = mid.insert (aKey (.atom ord[rb-1]!)) := by
    change reachStep s ord[rb-1]! mid = _
    unfold reachStep
    exact if_pos ha
  have incl : ReachIncl (({} : Std.HashSet Nat).insert (aKey (.atom ord[rb-1]!)))
      (mid.insert (aKey (.atom ord[rb-1]!))) := by
    intro x hx
    simp only [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false] at hx
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true]
    exact Or.inl hx
  have hl : rc-1-ra = (rb-1-ra)+1+(rc-1-rb) := by omega
  have hk : ra+(rb-1-ra) = rb-1 := by omega
  have hk2 : ra+((rb-1-ra)+1) = rb := by omega
  unfold segReachF
  rw [hl, segLoop_add s ord ((rb-1-ra)+1),
    segLoop_add s ord (rb-1-ra) 1, hk, hk2]
  change (s.incoming ord[rc-1]!).any (fun e =>
    (segLoop s ord (rc-1-rb) rb (segLoop s ord 1 (rb-1) mid)).contains (aKey e.1)) = true
  rw [step]
  exact incoming_mono s ord[rc-1]! _ _ (segLoop_mono s ord (rc-1-rb) rb _ _ incl) hb

def chainRanks (s : FL) (ord : Array Nat) : List Nat → Bool
  | a::b::xs => segReachF s ord a b && chainRanks s ord (b::xs)
  | _ => true

theorem chainRanks_pairwise (s : FL) (ord : Array Nat) : ∀ (xs : List Nat),
    xs.Pairwise (· < ·) → chainRanks s ord xs = true →
      xs.Pairwise (fun a b => segReachF s ord a b = true)
  | [], _, _ => .nil
  | a::xs, hm, hc => by
    cases xs with
    | nil => exact List.pairwise_cons.2 ⟨by simp, .nil⟩
    | cons b bs =>
      have hm := List.pairwise_cons.1 hm
      have hh : segReachF s ord a b = true ∧ chainRanks s ord (b::bs) = true := by
        simpa only [chainRanks, Bool.and_eq_true] using hc
      have ih := chainRanks_pairwise s ord (b::bs) hm.2 hh.2
      apply List.pairwise_cons.2
      refine ⟨?_, ih⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hh.1
      · exact segReachF_trans s ord a b c (hm.1 b List.mem_cons_self)
          ((List.pairwise_cons.1 hm.2).1 c hc) hh.1 ((List.pairwise_cons.1 ih).1 c hc)

theorem chainRanks_of_pairwise (s : FL) (ord : Array Nat) : ∀ (xs : List Nat),
    xs.Pairwise (fun a b => segReachF s ord a b = true) → chainRanks s ord xs = true
  | [], _ => rfl
  | a::xs, hp => by
    cases xs with
    | nil => rfl
    | cons b bs =>
      have hp := List.pairwise_cons.1 hp
      change (segReachF s ord a b && chainRanks s ord (b::bs)) = true
      rw [Bool.and_eq_true]
      exact ⟨hp.1 b List.mem_cons_self, chainRanks_of_pairwise s ord _ hp.2⟩

theorem chainRanks_thin (s : FL) (ord : Array Nat) (xs ys : List Nat)
    (hs : xs.Sublist ys) (hm : ys.Pairwise (· < ·)) (hc : chainRanks s ord ys = true) :
    chainRanks s ord xs = true :=
  chainRanks_of_pairwise s ord xs ((chainRanks_pairwise s ord ys hm hc).sublist hs)

theorem reachList_mono (s : FL) (xs : List Nat) (a b : Std.HashSet Nat)
    (h : ReachIncl a b) : ReachIncl (xs.foldl (fun r y => reachStep s y r) a)
      (xs.foldl (fun r y => reachStep s y r) b) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons y xs ih => exact ih _ _ (reachStep_mono s y a b h)

theorem reachList_sublist (s : FL) {xs ys : List Nat} (hs : xs.Sublist ys)
    (r : Std.HashSet Nat) : ReachIncl (xs.foldl (fun r y => reachStep s y r) r)
      (ys.foldl (fun r y => reachStep s y r) r) := by
  induction hs generalizing r with
  | slnil => exact fun _ h => h
  | cons y hs ih =>
    intro x hx
    exact reachList_mono s _ r (reachStep s y r) (reachStep_grows s y r) x (ih r x hx)
  | cons_cons y hs ih => exact ih (reachStep s y r)

def IncIncl (s t : FL) : Prop := ∀ y e, e ∈ s.incoming y → e ∈ t.incoming y

theorem reachStep_expand (s t : FL) (y : Nat) (a b : Std.HashSet Nat)
    (hi : IncIncl s t) (hr : ReachIncl a b) : ReachIncl (reachStep s y a) (reachStep t y b) := by
  unfold reachStep
  by_cases ha : (s.incoming y).any (fun e => a.contains (aKey e.1)) = true
  · have hb : (t.incoming y).any (fun e => b.contains (aKey e.1)) = true := by
      obtain ⟨e, he, ha⟩ := List.any_eq_true.1 ha
      exact List.any_eq_true.2 ⟨e, hi y e he, hr _ ha⟩
    rw [if_pos ha, if_pos hb]
    intro x hx
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hr _ hx)
  · rw [if_neg ha]
    intro x hx
    exact reachStep_grows t y b x (hr x hx)

theorem reachList_expand (s t : FL) (xs : List Nat) (a b : Std.HashSet Nat)
    (hi : IncIncl s t) (hr : ReachIncl a b) :
    ReachIncl (xs.foldl (fun r y => reachStep s y r) a)
      (xs.foldl (fun r y => reachStep t y r) b) := by
  induction xs generalizing a b with
  | nil => exact hr
  | cons y xs ih => exact ih _ _ (reachStep_expand s t y a b hi hr)

theorem chainRange_eq (s : FL) (ord : Array Nat) : ∀ xs : List (Nat × Nat),
    (List.range (xs.length-1)).all (fun k => segReachF s ord xs[k]!.2 xs[k+1]!.2) =
      chainRanks s ord (xs.map Prod.snd) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.range_succ_eq_map,
        List.all_cons, List.all_map, List.map_cons, chainRanks]
      simpa [Function.comp_def, List.getElem!_eq_getElem?_getD] using congrArg (fun z => segReachF s ord a.2 b.2 && z) ih

theorem chainF_ranks (s : FL) (ord : Array Nat) (live : Array (Nat × Nat)) :
    chainF s ord live = chainRanks s ord (live.toList.map Prod.snd) := by
  have h := chainRange_eq s ord live.toList
  simpa only [chainF, Array.length_toList, Array.getElem!_toList] using h

theorem chainF_thin (s : FL) (ord : Array Nat) (old current : Array (Nat × Nat))
    (hs : (current.toList.map Prod.snd).Sublist (old.toList.map Prod.snd))
    (hm : (old.toList.map Prod.snd).Pairwise (· < ·)) (hc : chainF s ord old = true) :
    chainF s ord current = true := by
  rw [chainF_ranks] at hc ⊢
  exact chainRanks_thin s ord _ _ hs hm hc

theorem chainF_inc (s t : FL) (ord : Array Nat) (live : Array (Nat × Nat))
    (hi : s.inc = t.inc) : chainF s ord live = chainF t ord live := by
  have hh : s.incoming = t.incoming := by funext y; unfold incoming; rw [hi]
  have loop : ∀ (n k : Nat) (r : Std.HashSet Nat), segLoop s ord n k r = segLoop t ord n k r := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro k r; simp only [segLoop, hh, ih]
  simp only [chainF, segReachF, loop, hh]

def ranksSub (xs : List Nat) : List Nat → Bool
  | [] => xs.isEmpty
  | y::ys => match xs with
    | [] => true
    | x::xs => if x == y then ranksSub xs ys else ranksSub (x::xs) ys

theorem ranksSub_true (xs ys : List Nat) : ranksSub xs ys = true ↔ xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [ranksSub]
  | cons y ys ih =>
    cases xs with
    | nil => simp [ranksSub]
    | cons x xs =>
      by_cases h : x = y
      · subst x; simpa [ranksSub] using ih xs
      · simp only [ranksSub, beq_iff_eq, h, ↓reduceIte, ih, List.sublist_cons_iff]
        constructor
        · exact Or.inl
        · intro hr
          rcases hr with hr | ⟨r, he, _⟩
          · exact hr
          · cases he; exact (h rfl).elim

theorem ranksSub_eq (xs ys : List Nat) : ranksSub xs ys = decide (xs.Sublist ys) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ranksSub_true xs ys

theorem rankedPair_ge : ∀ {xs : List Nat} {i : Nat} {p : Nat × Nat},
    p ∈ withRank xs i → i ≤ p.2
  | [], _, _, h => by simp [withRank] at h
  | y::ys, i, p, h => by
    simp only [withRank, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (rankedPair_ge h)

theorem rankedPairs_sorted : ∀ {xs : List Nat} {i : Nat},
    (withRank xs i).Pairwise (fun p q => p.2 < q.2)
  | [], _ => .nil
  | _::xs, i => by
    exact List.Pairwise.cons (fun _ h => rankedPair_ge h) rankedPairs_sorted

theorem liveRanks_sorted (s : FL) (ord : Array Nat) :
    ((liveOf s ord).toList.map Prod.snd).Pairwise (· < ·) := by
  simp only [liveOf, List.toList_toArray, List.pairwise_map]
  exact rankedPairs_sorted.filter _

#print axioms segReachF_trans
#print axioms chainF_thin
#print axioms chainF_inc
#print axioms ranksSub_eq
#print axioms liveRanks_sorted
end Mochi.Impl.Fast.FL
