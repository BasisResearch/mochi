import Mochi.Hot.Past

/-!
# Every change's causal past as one bit row (C16-R-disk S2)

`pastOf` answers one change's past in a pass over the store. A site that asks
it for every writer of every file would make billions of steps on Cove, and
keeping a set per change is `env.anc` again (142.7 M entries). One bit row per
change, in store order, is small (Cove: 16.9 k rows of 16.9 k bits, 36 MB):
a change's row is its dependencies' rows and bits (`ancRowOf`), and a bit is set
exactly when the change at that position is in the causal past (`pastBits_eq`).
Rows are `Nat`s, so the bit lemmas are `Nat.testBit`'s.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-- A change's row from its dependencies `ds`, the earlier rows `A` and positions `pos`. -/
def ancRowOf (A : Array Nat) (pos : ChangeId → Option Nat) (ds : List ChangeId) : Nat :=
  ds.foldl (fun r d => match pos d with
    | some k => r ||| A.getD k 0 ||| (1 <<< k)
    | none => r) 0

/-- Every change's row, in the order of `L`. -/
def ancRows (deps : ChangeId → List ChangeId) (pos : ChangeId → Option Nat) (L : List ChangeId) : Array Nat :=
  L.foldl (fun A c => A.push (ancRowOf A pos (deps c))) #[]

/-- Is `b` in `a`'s causal past, by their rows. -/
def pastBits (A : Array Nat) (pos : ChangeId → Option Nat) (a b : ChangeId) : Bool :=
  match pos a, pos b with
  | some i, some k => (A.getD i 0).testBit k
  | _, _ => false

theorem testBit_shift (i k : Nat) : (1 <<< i).testBit k = decide (k = i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [eq_comm]

theorem ancRowOf_go (A : Array Nat) (pos : ChangeId → Option Nat) (k : Nat) : ∀ (ds : List ChangeId) (r : Nat),
    (ds.foldl (fun r d => match pos d with
      | some k => r ||| A.getD k 0 ||| (1 <<< k)
      | none => r) r).testBit k = true ↔
      (r.testBit k = true ∨ ∃ d ∈ ds, ∃ k', pos d = some k' ∧ ((A.getD k' 0).testBit k = true ∨ k = k'))
  | [], r => by simp
  | d :: ds, r => by
    simp only [List.foldl_cons]
    rw [ancRowOf_go A pos k ds]
    cases hd : pos d with
    | none =>
      constructor
      · intro h
        rcases h with h | ⟨d', hd', k', h1, h2⟩
        · exact .inl h
        · exact .inr ⟨d', List.mem_cons_of_mem _ hd', k', h1, h2⟩
      · intro h
        rcases h with h | ⟨d', hd', k', h1, h2⟩
        · exact .inl h
        · rcases List.mem_cons.1 hd' with e | hd'
          · rw [e, hd] at h1; cases h1
          · exact .inr ⟨d', hd', k', h1, h2⟩
    | some kd =>
      simp only [Nat.testBit_or, testBit_shift, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        rcases h with ((h | h) | h) | ⟨d', hd', k', h1, h2⟩
        · exact .inl h
        · exact .inr ⟨d, List.mem_cons_self .., kd, hd, .inl h⟩
        · exact .inr ⟨d, List.mem_cons_self .., kd, hd, .inr h⟩
        · exact .inr ⟨d', List.mem_cons_of_mem _ hd', k', h1, h2⟩
      · intro h
        rcases h with h | ⟨d', hd', k', h1, h2⟩
        · exact .inl (.inl (.inl h))
        · rcases List.mem_cons.1 hd' with e | hd'
          · rw [e, hd] at h1
            have e2 : kd = k' := Option.some.inj h1
            rw [← e2] at h2
            rcases h2 with h2 | h2
            · exact .inl (.inl (.inr h2))
            · exact .inl (.inr h2)
          · exact .inr ⟨d', hd', k', h1, h2⟩

theorem ancRowOf_testBit (A : Array Nat) (pos : ChangeId → Option Nat) (ds : List ChangeId) (k : Nat) :
    (ancRowOf A pos ds).testBit k = true ↔
      ∃ d ∈ ds, ∃ k', pos d = some k' ∧ ((A.getD k' 0).testBit k = true ∨ k = k') := by
  unfold ancRowOf; rw [ancRowOf_go]; simp

section
variable {deps : ChangeId → List ChangeId} {L : List ChangeId} {pos : ChangeId → Option Nat}
  (hnd : L.Nodup) (hord : ∀ j (hj : j < L.length), ∀ d ∈ deps L[j], d ∈ L.take j)
  (hpos : ∀ d k, pos d = some k ↔ ∃ h : k < L.length, L[k] = d)
include hnd hord hpos

omit hnd in
theorem pos_earlier {j : Nat} (hj : j < L.length) {d : ChangeId} (hd : d ∈ deps L[j]) :
    ∃ k, pos d = some k ∧ k < j := by
  obtain ⟨k, hk, hkd⟩ := List.mem_iff_getElem.1 (hord j hj d hd)
  have hk' : k < j := by have := List.length_take_le j L; simp at hk; omega
  refine ⟨k, (hpos d k).2 ⟨by omega, ?_⟩, hk'⟩
  rw [List.getElem_take] at hkd; exact hkd

omit hnd in
theorem ancRows_step : ∀ {n : Nat} (hn : n + 1 ≤ L.length) (A : Array Nat), A.size = n →
      (∀ i (hi : i < n) k, (A.getD i 0).testBit k = true ↔ ∃ d, pos d = some k ∧ Path' (edgesOf deps L) (L[i]'(by omega)) d) →
      (A.push (ancRowOf A pos (deps (L[n]'(by omega))))).size = n + 1 ∧
      ∀ i (hi : i < n + 1) k, ((A.push (ancRowOf A pos (deps (L[n]'(by omega))))).getD i 0).testBit k = true ↔
        ∃ d, pos d = some k ∧ Path' (edgesOf deps L) (L[i]'(by omega)) d := by
  intro n hn A hs ih
  refine ⟨by simp [hs], fun i hi k => ?_⟩
  rcases Nat.lt_or_ge i n with hin | hin
  · have e : (A.push (ancRowOf A pos (deps (L[n]'(by omega))))).getD i 0 = A.getD i 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt (by omega),
        Array.getElem?_eq_getElem (by omega)]
    rw [e]; exact ih i hin k
  · have hi' : i = n := by omega
    subst hi'
    have e : (A.push (ancRowOf A pos (deps (L[i]'(by omega))))).getD i 0 = ancRowOf A pos (deps (L[i]'(by omega))) := by
      rw [Array.getD_eq_getD_getElem?]; simp [hs, Array.getElem_push]
    rw [e, ancRowOf_testBit]
    constructor
    · rintro ⟨d, hd, k', hk', h⟩
      obtain ⟨k'', hk'', hlt⟩ := pos_earlier hord hpos (by omega) hd
      have ekk : k' = k'' := Option.some.inj (hk'.symm.trans hk'')
      subst ekk
      have hedge : (L[i]'(by omega), d) ∈ edgesOf deps L :=
        mem_edgesOf.2 ⟨List.getElem_mem _, hd⟩
      rcases h with h | h
      · obtain ⟨d', hd', hp⟩ := (ih k' hlt k).1 h
        have hLd : L[k'] = d := by
          obtain ⟨_, e⟩ := (hpos d k').1 hk''; exact e
        refine ⟨d', hd', .trans (.edge hedge) ?_⟩
        rw [← hLd]; exact hp
      · subst h; exact ⟨d, hk'', .edge hedge⟩
    · rintro ⟨d', hd', hp⟩
      obtain ⟨v, hv, hvd⟩ := path'_first hp
      obtain ⟨-, hvdep⟩ := mem_edgesOf.1 hv
      obtain ⟨kv, hkv, hlt⟩ := pos_earlier hord hpos (by omega) hvdep
      refine ⟨v, hvdep, kv, hkv, ?_⟩
      rcases hvd with rfl | hvd
      · right; rw [hkv] at hd'; exact (Option.some.inj hd').symm
      · left
        have hLv : L[kv]'(by omega) = v := by
          obtain ⟨_, e⟩ := (hpos v kv).1 hkv; exact e
        exact (ih kv hlt k).2 ⟨d', hd', by rw [hLv]; exact hvd⟩

omit hnd in
/-- The rows of a prefix: each bit is a change the row's change reaches. -/
theorem ancRows_take : ∀ n (hn : n ≤ L.length),
    ((L.take n).foldl (fun (A : Array Nat) c => A.push (ancRowOf A pos (deps c))) #[]).size = n ∧
    ∀ i (hi : i < n) k, (((L.take n).foldl (fun (A : Array Nat) c => A.push (ancRowOf A pos (deps c))) #[]).getD i 0).testBit k = true ↔
      ∃ d, pos d = some k ∧ Path' (edgesOf deps L) (L[i]'(by omega)) d
  | 0, _ => ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    obtain ⟨hs, ih⟩ := ancRows_take n (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega : n < L.length), Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ancRows_step hord hpos hn _ hs ih
omit hnd in
theorem ancRows_spec (i : Nat) (hi : i < L.length) (k : Nat) :
    ((ancRows deps pos L).getD i 0).testBit k = true ↔ ∃ d, pos d = some k ∧ Path' (edgesOf deps L) L[i] d := by
  have := (ancRows_take hord hpos L.length (Nat.le_refl _)).2 i hi k
  rw [List.take_length] at this
  exact this

omit hnd hpos in
theorem path_mem {u b : ChangeId} (hp : Path' (edgesOf deps L) u b) : b ∈ L := by
  induction hp with
  | @edge u b he =>
    obtain ⟨hu, hb⟩ := mem_edgesOf.1 he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hu
    exact List.mem_of_mem_take (hord j hj b hb)
  | trans _ _ _ ih2 => exact ih2

/-- **A change's row is its causal past.** -/
theorem pastBits_eq {a : ChangeId} (ha : a ∈ L) (b : ChangeId) :
    pastBits (ancRows deps pos L) pos a b = (pastOf deps L a).contains b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  apply Bool.eq_iff_iff.2
  rw [mem_pastOf hnd hord ha]
  have hpa : pos L[i] = some i := (hpos _ i).2 ⟨hi, rfl⟩
  unfold pastBits
  rw [hpa]
  cases hb : pos b with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (path_mem hord hp)
    rw [(hpos _ k).2 ⟨hk, rfl⟩] at hb; cases hb
  | some k =>
    simp only
    rw [ancRows_spec hord hpos i hi k]
    constructor
    · rintro ⟨d, hd, hp⟩
      obtain ⟨_, e1⟩ := (hpos d k).1 hd
      obtain ⟨_, e2⟩ := (hpos b k).1 hb
      rw [← e2, e1]; exact hp
    · intro hp; exact ⟨b, hb, hp⟩

end

/-! ## Positions -/

def posGo : List ChangeId → Nat → Std.HashMap ChangeId Nat → Std.HashMap ChangeId Nat
  | [], _, m => m
  | c :: L, n, m => posGo L (n + 1) (m.insert c n)

/-- Each change's position in `L`. -/
def posMap (L : List ChangeId) : Std.HashMap ChangeId Nat := posGo L 0 {}

theorem posGo_get : ∀ (L : List ChangeId) (n : Nat) (m : Std.HashMap ChangeId Nat), L.Nodup →
    ∀ d, (posGo L n m)[d]? = if d ∈ L then some (n + L.idxOf d) else m[d]?
  | [], _, _, _, d => by simp [posGo]
  | c :: L, n, m, hnd, d => by
    simp only [posGo]
    rw [posGo_get L (n + 1) _ (List.nodup_cons.1 hnd).2 d]
    by_cases hdc : d = c
    · subst hdc
      have hn := (List.nodup_cons.1 hnd).1
      simp [hn, List.idxOf_cons_self]
    · have hcd : (c == d) = false := by simpa using fun h => hdc h.symm
      by_cases hdL : d ∈ L
      · simp [hdL, List.idxOf_cons, hcd]; omega
      · simp [hdL, hdc, Std.HashMap.getElem?_insert, hcd]

theorem posMap_spec {L : List ChangeId} (hnd : L.Nodup) (d : ChangeId) (k : Nat) :
    (posMap L)[d]? = some k ↔ ∃ h : k < L.length, L[k] = d := by
  unfold posMap
  rw [posGo_get L 0 {} hnd d]
  by_cases hd : d ∈ L
  · simp only [hd, ↓reduceIte, Nat.zero_add, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨List.idxOf_lt_length_of_mem hd, List.getElem_idxOf _⟩
    · rintro ⟨hk, rfl⟩; exact List.Nodup.idxOf_getElem hnd k hk
  · simp only [hd, ↓reduceIte, Std.HashMap.getElem?_empty, reduceCtorEq, false_iff]
    rintro ⟨hk, rfl⟩; exact hd (List.getElem_mem _)

end Mochi.Impl.Agent
