import Mochi.Forge.SiteOut

/-!
# C16-R-scale: placing lines with a cursor

`placeB` (`Forge/SitePl2.lean`) keeps a file's lines in one array of pairs: each op searches it
for its anchors (`idxA`) and for its own id (`any`), and an insert shifts every later line
(`Array.insertIdx`). On kitty's 4,000 landings and on Cove these scans and shifts are the whole
cold build. `CS` keeps the ids and live marks in flat arrays split at a cursor (`pre`, then `post`
last first), with the ids as a set and two position hints:

* an insert moves the cursor to its place and pushes (`moveTo_same`: a move keeps the lines);
* an anchor is looked up at the hint and next to it, else searched (`findD_eq`: it is the first
  position, as the ids are distinct);
* the down context is checked at its hint, else searched forward (`ok_eq`);
* a delete marks one line (`setDead_lv`, `zip_set_dead`).

`placeD_ok`: on a state with distinct ids, the same arrays as `placeB` (`toA`), and the
invariant kept. The chain and the answers are copied over it (`siteTextD_eq`,
`siteIncTextD_eq`: the same answers as `siteText` and `siteIncText`).
-/

namespace Mochi.Impl.LinesS
open Mochi.Lines

/-- A placement state with a cursor: the lines before it in `pre` (ids) and `preL` (live), the
lines after it in `post` and `postL`, last first; the ids as a set; and two position hints. -/
structure CS where
  pre : Array Nat
  preL : Array Bool
  post : Array Nat
  postL : Array Bool
  set : Std.HashSet OpId
  last : Nat
  lastV : Nat

namespace CS

def ids (s : CS) : List Nat := s.pre.toList ++ s.post.toList.reverse
def lv (s : CS) : List Bool := s.preL.toList ++ s.postL.toList.reverse
def toA (s : CS) : AState := (s.ids.zip s.lv).toArray
def size (s : CS) : Nat := s.pre.size + s.post.size

theorem size_eq (s : CS) : s.size = s.ids.length := by
  simp [size, ids]

/-- The id at a position. -/
def get (s : CS) (i : Nat) : Nat :=
  if h : i < s.pre.size then s.pre[i]
  else if h2 : s.post.size - 1 - (i - s.pre.size) < s.post.size then s.post[s.post.size - 1 - (i - s.pre.size)]
  else 0

theorem get_eq (s : CS) (i : Nat) (hi : i < s.size) : s.ids[i]? = some (s.get i) := by
  unfold get ids
  split
  · rename_i h
    rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rename_i h
    have hl : s.pre.toList.length ≤ i := by simp; omega
    have hi' : i < s.pre.size + s.post.size := hi
    rw [List.getElem?_append_right hl, List.getElem?_reverse (by simp; omega)]
    rw [dif_pos (by omega)]
    simp only [Array.length_toList, Array.getElem?_toList]
    rw [Array.getElem?_eq_getElem (by omega)]

/-- The first position holding `x`, from `k`. -/
def findGo (s : CS) (x : Nat) (k : Nat) : Option Nat :=
  if k < s.size then (if s.get k == x then some k else findGo s x (k + 1)) else none
termination_by s.size - k

/-- Whether `y` is at a position `≥ k`. -/
def findFrom (s : CS) (y : Nat) (k : Nat) : Bool :=
  if k < s.size then (s.get k == y || findFrom s y (k + 1)) else false
termination_by s.size - k

theorem ids_drop (s : CS) (k : Nat) (hk : k < s.size) :
    s.ids.drop k = s.get k :: s.ids.drop (k + 1) := by
  have h := get_eq s k hk
  have hl : k < s.ids.length := by rw [← size_eq]; exact hk
  rw [List.drop_eq_getElem_cons hl]
  rw [List.getElem?_eq_getElem hl] at h
  simp only [Option.some.injEq] at h
  rw [h]

theorem drop_size (s : CS) (k : Nat) (hk : ¬ k < s.size) : s.ids.drop k = [] := by
  rw [size_eq] at hk
  exact List.drop_eq_nil_of_le (by omega)

theorem findGo_eq (s : CS) (x : Nat) : ∀ n k, s.size - k = n →
    findGo s x k = ((s.ids.drop k).findIdx? (· == x)).map (· + k)
  | 0, k, hn => by
    unfold findGo
    rw [if_neg (by omega), drop_size s k (by omega)]
    rfl
  | n + 1, k, hn => by
    unfold findGo
    rw [if_pos (by omega), ids_drop s k (by omega), List.findIdx?_cons, findGo_eq s x n (k + 1) (by omega)]
    split
    · simp
    · simp [Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1 k]

theorem findFrom_eq (s : CS) (y : Nat) : ∀ n k, s.size - k = n →
    findFrom s y k = (s.ids.drop k).any (· == y)
  | 0, k, hn => by
    unfold findFrom
    rw [if_neg (by omega), drop_size s k (by omega)]
    rfl
  | n + 1, k, hn => by
    unfold findFrom
    rw [if_pos (by omega), ids_drop s k (by omega), List.any_cons, findFrom_eq s y n (k + 1) (by omega)]

/-- The invariant: id and live arrays of equal sizes, distinct ids, and the set holds the ids. -/
structure Inv (s : CS) : Prop where
  pre : s.pre.size = s.preL.size
  post : s.post.size = s.postL.size
  nodup : s.ids.Nodup
  set : ∀ x, s.set.contains x = s.ids.contains x

theorem len_eq {s : CS} (h : Inv s) : s.ids.length = s.lv.length := by
  simp [ids, lv, h.pre, h.post]

/-! ### Moving the cursor -/

/-- The last line before the cursor moved after it. -/
def shiftL (s : CS) : CS :=
  ⟨s.pre.pop, s.preL.pop, s.post.push (s.pre.back!), s.postL.push (s.preL.back!), s.set, s.last, s.lastV⟩

/-- The first line after the cursor moved before it. -/
def shiftR (s : CS) : CS :=
  ⟨s.pre.push (s.post.back!), s.preL.push (s.postL.back!), s.post.pop, s.postL.pop, s.set, s.last, s.lastV⟩

def moveL (s : CS) (i : Nat) : CS :=
  if h : i < s.pre.size then
    moveL (shiftL s) i
  else s
termination_by s.pre.size
decreasing_by simp [shiftL]; omega

def moveR (s : CS) (i : Nat) : CS :=
  if h : s.pre.size < i ∧ 0 < s.post.size then
    moveR (shiftR s) i
  else s
termination_by s.post.size
decreasing_by simp [shiftR]; omega

def moveTo (s : CS) (i : Nat) : CS := if i < s.pre.size then moveL s i else moveR s i

theorem toList_pop_back {α} [Inhabited α] (a : Array α) (h : a.size ≠ 0) : a.pop.toList ++ [a.back!] = a.toList := by
  conv => rhs; rw [Array.eq_push_pop_back!_of_size_ne_zero h]
  simp

/-- What a move keeps: the lists, the set, and the invariant. -/
structure Same (s t : CS) : Prop where
  ids : t.ids = s.ids
  lv : t.lv = s.lv
  set : t.set = s.set
  inv : Inv s → Inv t

theorem Same.trans {s t u : CS} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨h2.ids.trans h1.ids, h2.lv.trans h1.lv, h2.set.trans h1.set, fun h => h2.inv (h1.inv h)⟩

theorem same_of {s t : CS} (hi : t.ids = s.ids) (hl : t.lv = s.lv) (hs : t.set = s.set)
    (hp : s.pre.size = s.preL.size → s.post.size = s.postL.size →
      t.pre.size = t.preL.size ∧ t.post.size = t.postL.size) : Same s t := by
  refine ⟨hi, hl, hs, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hp h.pre h.post
  exact ⟨h1, h2, hi ▸ h.nodup, fun x => by rw [hs, hi]; exact h.set x⟩

theorem shiftL_same (s : CS) (h : s.pre.size ≠ 0) (hs : s.pre.size = s.preL.size) : Same s (shiftL s) := by
  have hl : s.preL.size ≠ 0 := by omega
  apply same_of
  · simp only [shiftL, ids, Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [← toList_pop_back s.pre h]; simp
  · simp only [shiftL, lv, Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [← toList_pop_back s.preL hl]; simp
  · rfl
  · intro h1 h2; simp [shiftL, h1, h2]

theorem shiftR_same (s : CS) (h : s.post.size ≠ 0) (hs : s.post.size = s.postL.size) : Same s (shiftR s) := by
  have hl : s.postL.size ≠ 0 := by omega
  apply same_of
  · simp only [shiftR, ids, Array.toList_push, Array.toList_pop]
    conv => rhs; rw [← toList_pop_back s.post h]
    simp
  · simp only [shiftR, lv, Array.toList_push, Array.toList_pop]
    conv => rhs; rw [← toList_pop_back s.postL hl]
    simp
  · rfl
  · intro h1 h2; simp [shiftR, h1, h2]

theorem moveL_same (i : Nat) : ∀ (s : CS), s.pre.size = s.preL.size →
    Same s (moveL s i) ∧ (i ≤ s.pre.size → (moveL s i).pre.size = i) := by
  intro s
  induction s using moveL.induct (i := i) with
  | case1 s h ih =>
    intro hs
    rw [moveL, dif_pos h]
    have st := shiftL_same s (by omega) hs
    have hs' : (shiftL s).pre.size = (shiftL s).preL.size := by simp [shiftL, hs]
    obtain ⟨h1, h2⟩ := ih hs'
    exact ⟨st.trans h1, fun _ => h2 (by simp [shiftL]; omega)⟩
  | case2 s h =>
    intro _
    rw [moveL, dif_neg h]
    exact ⟨⟨rfl, rfl, rfl, id⟩, fun hi => by omega⟩

theorem moveR_same (i : Nat) : ∀ (s : CS), s.post.size = s.postL.size →
    Same s (moveR s i) ∧ (s.pre.size ≤ i → i ≤ s.size → (moveR s i).pre.size = i) := by
  intro s
  induction s using moveR.induct (i := i) with
  | case1 s h ih =>
    intro hs
    rw [moveR, dif_pos h]
    have st := shiftR_same s (by omega) hs
    have hs' : (shiftR s).post.size = (shiftR s).postL.size := by simp [shiftR, hs]
    obtain ⟨h1, h2⟩ := ih hs'
    refine ⟨st.trans h1, fun _ hi => h2 (by simp [shiftR]; omega) ?_⟩
    simp only [size, shiftR, Array.size_push, Array.size_pop] at hi ⊢; omega
  | case2 s h =>
    intro _
    rw [moveR, dif_neg h]
    refine ⟨⟨rfl, rfl, rfl, id⟩, fun h1 h2 => ?_⟩
    simp only [size] at h2
    omega

theorem moveTo_same (s : CS) (i : Nat) (hv : Inv s) :
    Same s (moveTo s i) ∧ (i ≤ s.size → (moveTo s i).pre.size = i) := by
  unfold moveTo
  split
  · obtain ⟨h1, h2⟩ := moveL_same i s hv.pre
    exact ⟨h1, fun _ => h2 (by omega)⟩
  · rename_i h
    obtain ⟨h1, h2⟩ := moveR_same i s hv.post
    exact ⟨h1, fun hi => h2 (by omega) hi⟩

/-! ### List facts -/

theorem uniq_idx {α} [DecidableEq α] : ∀ {l : List α} {i j : Nat} {x : α}, l.Nodup → l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, h, _ => by simp at h
  | y :: l, 0, 0, _, _, _, _ => rfl
  | y :: l, 0, j + 1, x, hN, h1, h2 => by
    simp at h1; subst h1
    have : y ∈ l := List.mem_of_getElem? h2
    exact absurd this (List.nodup_cons.1 hN).1
  | y :: l, i + 1, 0, x, hN, h1, h2 => by
    simp at h2; subst h2
    have : y ∈ l := List.mem_of_getElem? h1
    exact absurd this (List.nodup_cons.1 hN).1
  | y :: l, i + 1, j + 1, x, hN, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    rw [uniq_idx (List.nodup_cons.1 hN).2 h1 h2]

theorem findIdx_of_get {l : List Nat} {c x : Nat} (hN : l.Nodup) (h : l[c]? = some x) :
    l.findIdx? (· == x) = some c := by
  have hc : c < l.length := by
    rcases (List.getElem?_eq_some_iff).1 h with ⟨hc, _⟩; exact hc
  have hx : x ∈ l := List.mem_of_getElem? h
  cases hf : l.findIdx? (· == x) with
  | none =>
    rw [List.findIdx?_eq_none_iff] at hf
    exact absurd (hf x hx) (by simp)
  | some k =>
    have := List.findIdx?_eq_some_iff_getElem.1 hf
    obtain ⟨hk, hp, _⟩ := this
    have : l[k]? = some x := by rw [List.getElem?_eq_getElem hk]; simpa using hp
    rw [uniq_idx hN this h]

theorem findIdx_none {l : List Nat} {x : Nat} (h : l.findIdx? (· == x) = none) : x ∉ l := by
  rw [List.findIdx?_eq_none_iff] at h
  intro hx; exact absurd (h x hx) (by simp)

theorem findIdx_some {l : List Nat} {x k : Nat} (h : l.findIdx? (· == x) = some k) : l[k]? = some x := by
  obtain ⟨hk, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem hk]; simpa using hp

theorem zip_findIdx {β} (x : Nat) : ∀ (l1 : List Nat) (l2 : List β), l1.length = l2.length →
    (l1.zip l2).findIdx? (fun p => p.1 == x) = l1.findIdx? (· == x)
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.zip_cons_cons, List.findIdx?_cons]
    rw [zip_findIdx x l1 l2 (by simpa using h)]

theorem zip_any {β} (x : Nat) : ∀ (l1 : List Nat) (l2 : List β), l1.length = l2.length →
    (l1.zip l2).any (fun p => x == p.1) = l1.contains x
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.zip_cons_cons, List.any_cons, List.contains_cons, zip_any x l1 l2 (by simpa using h)]

theorem drop_any {l : List Nat} {y i : Nat} (hN : l.Nodup) :
    (l.drop i).any (· == y) = match l.findIdx? (· == y) with
      | some k => decide (i ≤ k)
      | none => false := by
  cases hf : l.findIdx? (· == y) with
  | none =>
    have hy := findIdx_none hf
    rw [Bool.eq_false_iff]; intro h
    rw [List.any_eq_true] at h
    obtain ⟨z, hz, hz'⟩ := h
    simp at hz'; subst hz'
    exact hy (List.mem_of_mem_drop hz)
  | some k =>
    have hk := findIdx_some hf
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq, exists_eq_right]
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := List.mem_drop_iff_getElem.1 h
      have : l[i + t]? = some y := by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some he
      have := uniq_idx hN this hk
      omega
    · intro h
      apply List.mem_drop_iff_getElem.2
      have hkl : k < l.length := by rcases (List.getElem?_eq_some_iff).1 hk with ⟨h, _⟩; exact h
      refine ⟨k - i, by omega, ?_⟩
      have : i + (k - i) = k := by omega
      rw [List.getElem?_eq_getElem hkl] at hk
      simp only [this]; simpa using hk

theorem insertIdx_mid {α} (x : α) : ∀ (l1 l2 : List α), (l1 ++ l2).insertIdx l1.length x = l1 ++ x :: l2
  | [], l2 => by simp
  | a :: l1, l2 => by
    simp only [List.cons_append, List.length_cons, List.insertIdx_succ_cons, insertIdx_mid x l1 l2]

def dead (x : Nat) (p : Nat × Bool) : Nat × Bool := if p.1 == x then (p.1, false) else p

theorem map_dead_of_not_mem {x : Nat} : ∀ (l1 : List Nat) (l2 : List Bool), x ∉ l1 →
    (l1.zip l2).map (dead x) = l1.zip l2
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l1, b :: l2, h => by
    have ha : a ≠ x := fun e => h (e ▸ List.mem_cons_self ..)
    have : (a == x) = false := beq_eq_false_iff_ne.2 ha
    simp only [List.zip_cons_cons, List.map_cons, dead, this, Bool.false_eq_true, ite_false]
    rw [show (l1.zip l2).map (dead x) = l1.zip l2 from map_dead_of_not_mem l1 l2 (fun h' => h (List.mem_cons_of_mem _ h'))]

theorem zip_set_dead {x : Nat} : ∀ (l1 : List Nat) (l2 : List Bool) (k : Nat), l1.Nodup → l1[k]? = some x →
    l1.zip (l2.set k false) = (l1.zip l2).map (dead x)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, _ => by simp
  | a :: l1, b :: l2, 0, hN, h => by
    simp at h; subst h
    simp only [List.set_cons_zero, List.zip_cons_cons, List.map_cons, dead, beq_self_eq_true, ite_true]
    rw [map_dead_of_not_mem l1 l2 (List.nodup_cons.1 hN).1]
  | a :: l1, b :: l2, k + 1, hN, h => by
    simp only [List.getElem?_cons_succ] at h
    have ha : a ≠ x := fun e => (List.nodup_cons.1 hN).1 (e ▸ List.mem_of_getElem? h)
    have : (a == x) = false := beq_eq_false_iff_ne.2 ha
    simp only [List.set_cons_succ, List.zip_cons_cons, List.map_cons, dead, this, Bool.false_eq_true, ite_false]
    rw [zip_set_dead l1 l2 k (List.nodup_cons.1 hN).2 h]

theorem set_reverse {α} (v : α) : ∀ (l : List α) (j : Nat), j < l.length →
    (l.set j v).reverse = l.reverse.set (l.length - 1 - j) v := by
  intro l j hj
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < l.length := by simpa using h1
    simp only [List.getElem_reverse, List.getElem_set, List.length_set]
    by_cases h3 : j = l.length - 1 - n
    · rw [if_pos h3, if_pos (by omega)]
    · rw [if_neg h3, if_neg (by omega)]

/-! ### Lookups with hints -/

/-- `x` at `h` or next to it, if it is there. -/
def near (s : CS) (h x : Nat) : Option Nat :=
  if h < s.size ∧ s.get h = x then some h
  else if h + 1 < s.size ∧ s.get (h + 1) = x then some (h + 1)
  else if 0 < h ∧ h - 1 < s.size ∧ s.get (h - 1) = x then some (h - 1)
  else none

theorem near_some {s : CS} {h x c : Nat} (hn : near s h x = some c) : s.ids[c]? = some x := by
  unfold near at hn
  split at hn
  · rename_i h1; simp only [Option.some.injEq] at hn; subst hn; rw [get_eq s _ h1.1, h1.2]
  · split at hn
    · rename_i h1; simp only [Option.some.injEq] at hn; subst hn; rw [get_eq s _ h1.1, h1.2]
    · split at hn
      · rename_i h1; simp only [Option.some.injEq] at hn; subst hn; rw [get_eq s _ h1.2.1, h1.2.2]
      · simp at hn

/-- The position of `x`: the hint's, else a search. -/
def findD (s : CS) (x : Nat) : Option Nat :=
  match near s s.last x with
  | some k => some k
  | none => findGo s x 0

theorem findD_eq (s : CS) (hv : Inv s) (x : Nat) : findD s x = s.ids.findIdx? (· == x) := by
  unfold findD
  split
  · rename_i k hk
    exact (findIdx_of_get hv.nodup (near_some hk)).symm
  · rw [findGo_eq s x _ 0 rfl]
    simp

/-- The ids of a cursor state with `x` before the cursor. -/
theorem push_ids (t : CS) (x : Nat) (L : Array Bool) (S : Std.HashSet OpId) (a b : Nat) :
    (⟨t.pre.push x, L, t.post, t.postL, S, a, b⟩ : CS).ids =
      t.ids.insertIdx t.pre.size x := by
  simp only [ids, Array.toList_push, List.append_assoc, List.singleton_append]
  rw [← Array.length_toList, insertIdx_mid]

theorem push_lv (t : CS) (hp : t.pre.size = t.preL.size) (P : Array Nat) (S : Std.HashSet OpId) (a b : Nat) :
    (⟨P, t.preL.push true, t.post, t.postL, S, a, b⟩ : CS).lv =
      t.lv.insertIdx t.pre.size true := by
  simp only [lv, Array.toList_push, List.append_assoc, List.singleton_append]
  rw [hp, ← Array.length_toList, insertIdx_mid]

/-- Line `k` marked deleted. -/
def setDead (s : CS) (k : Nat) : CS :=
  if k < s.pre.size then ⟨s.pre, s.preL.set! k false, s.post, s.postL, s.set, k, s.lastV⟩
  else ⟨s.pre, s.preL, s.post, s.postL.set! (s.post.size - 1 - (k - s.pre.size)) false, s.set, k, s.lastV⟩

theorem setDead_ids (s : CS) (k : Nat) : (setDead s k).ids = s.ids := by
  unfold setDead; split <;> rfl

theorem setDead_lv (s : CS) (hv : Inv s) (k : Nat) (hk : k < s.size) : (setDead s k).lv = s.lv.set k false := by
  unfold setDead lv
  split
  · rename_i h
    have hpl := hv.pre
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    rw [List.set_append_left _ _ (by simp; omega)]
  · rename_i h
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    have hpl := hv.pre; have hql := hv.post
    have hk' : k < s.pre.size + s.post.size := hk
    rw [List.set_append_right _ _ (by simp; omega), set_reverse _ _ _ (by simp; omega)]
    congr 2
    simp; omega

theorem setDead_inv (s : CS) (hv : Inv s) (k : Nat) : Inv (setDead s k) := by
  unfold setDead
  split
  · exact ⟨by simp [hv.pre], hv.post, hv.nodup, hv.set⟩
  · exact ⟨hv.pre, by simp [hv.post], hv.nodup, hv.set⟩

theorem toA_size (s : CS) (hv : Inv s) : (toA s).size = s.size := by
  simp [toA, size_eq, len_eq hv]

theorem toA_any (s : CS) (hv : Inv s) (x : Nat) : (toA s).any (fun p => x == p.1) = s.set.contains x := by
  rw [hv.set, toA, ← Array.any_toList, List.toList_toArray, zip_any x _ _ (len_eq hv)]

theorem toA_idx (s : CS) (hv : Inv s) (x : Nat) : idxA (toA s) (.atom x) = (findD s x).map (· + 1) := by
  simp only [idxA, toA, List.findIdx?_toArray, zip_findIdx x _ _ (len_eq hv), findD_eq s hv]

theorem zip_insertIdx {α β} (x : α) (y : β) : ∀ (i : Nat) (A : List α) (B : List β), A.length = B.length →
    i ≤ A.length → (A.insertIdx i x).zip (B.insertIdx i y) = (A.zip B).insertIdx i (x, y)
  | 0, A, B, _, _ => by simp
  | i + 1, [], B, _, h => by simp at h
  | i + 1, _ :: _, [], h, _ => by simp at h
  | i + 1, a :: A, b :: B, h1, h2 => by
    simp only [List.insertIdx_succ_cons, List.zip_cons_cons]
    rw [zip_insertIdx x y i A B (by simpa using h1) (by simpa using h2)]

/-! ### One op -/

def iuOf (s : CS) : Anchor → Option Nat
  | .start => some 0
  | .stop => some (s.size + 1)
  | .atom x => (findD s x).map (· + 1)

def hintV (s : CS) : Anchor → Option Nat
  | .atom y => near s s.lastV y
  | _ => none

def okOf (s : CS) (i : Nat) (v : Anchor) (hv : Option Nat) : Bool :=
  match v with
  | .start => false
  | .stop => decide (i < s.size + 1)
  | .atom y => match hv with
    | some c => decide (i ≤ c)
    | none => findFrom s y i

/-- `placeB`, on a cursor state. -/
def placeD (o : Op) (s : CS) : Option CS :=
  match o.raw with
  | .ins u v =>
    if s.set.contains o.id then none else
    match iuOf s u with
    | some i =>
      let hv := hintV s v
      if okOf s i v hv then
        let t := moveTo s i
        some ⟨t.pre.push o.id, t.preL.push true, t.post, t.postL, t.set.insert o.id, i, (hv.map (· + 1)).getD s.lastV⟩
      else none
    | none => none
  | .del x =>
    if s.set.contains x then
      match findD s x with
      | some k => some (setDead s k)
      | none => some s
    else none

theorem iu_eq (s : CS) (hv : Inv s) (u : Anchor) : iuOf s u = idxA (toA s) u := by
  cases u with
  | start => rfl
  | stop => simp [iuOf, idxA, toA_size s hv]
  | atom x => rw [toA_idx s hv]; rfl

theorem ok_eq (s : CS) (hv : Inv s) (i : Nat) (v : Anchor) :
    okOf s i v (hintV s v) = match idxA (toA s) v with
      | some j => decide (i < j)
      | none => false := by
  cases v with
  | start => simp [okOf, idxA]
  | stop => simp [okOf, idxA, toA_size s hv]
  | atom y =>
    rw [toA_idx s hv, findD_eq s hv]
    simp only [okOf, hintV]
    split
    · rename_i c hc
      rw [findIdx_of_get hv.nodup (near_some hc)]
      simp only [Option.map_some]
      exact decide_eq_decide.2 (by omega)
    · rw [findFrom_eq s y _ i rfl, drop_any hv.nodup]
      cases s.ids.findIdx? (· == y) with
      | none => rfl
      | some k => simp only [Option.map_some]; exact decide_eq_decide.2 (by omega)

theorem idxA_le (s : CS) (hv : Inv s) (v : Anchor) (j : Nat) (h : idxA (toA s) v = some j) : j ≤ s.size + 1 := by
  cases v with
  | start => simp [idxA] at h; omega
  | stop => simp [idxA, toA_size s hv] at h; omega
  | atom y =>
    rw [toA_idx s hv, findD_eq s hv] at h
    cases hf : s.ids.findIdx? (· == y) with
    | none => rw [hf] at h; simp at h
    | some k =>
      rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
      have := findIdx_some hf
      have hk : k < s.ids.length := by rcases (List.getElem?_eq_some_iff).1 this with ⟨h, _⟩; exact h
      rw [size_eq]; omega

theorem placeD_ok (o : Op) (s : CS) (hv : Inv s) :
    (placeD o s).map toA = placeB o (toA s) ∧ ∀ t, placeD o s = some t → Inv t := by
  rcases o with ⟨oid, raw, past⟩
  cases raw with
  | ins u v =>
    simp only [placeD, placeB, toA_any s hv]
    by_cases hc : s.set.contains oid = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ite_false, ← iu_eq s hv u]
      cases hiu : iuOf s u with
      | none => simp
      | some i =>
        have hok := ok_eq s hv i v
        cases hj : idxA (toA s) v with
        | none =>
          rw [hj] at hok
          simp only [hok, Bool.false_eq_true, ite_false]
          simp
        | some j =>
          rw [hj] at hok
          simp only [hok, decide_eq_true_eq]
          by_cases hij : i < j
          · simp only [hij, ite_true, Option.map_some]
            have hjs := idxA_le s hv v j hj
            have his : i ≤ s.size := by omega
            obtain ⟨hsame, hpos⟩ := moveTo_same s i hv
            have ht := hsame.inv hv
            have hp := hpos his
            have hnot : oid ∉ s.ids := by
              intro hm; apply hc; rw [hv.set]; simpa using hm
            have hids : (⟨(moveTo s i).pre.push oid, (moveTo s i).preL.push true, (moveTo s i).post,
                (moveTo s i).postL, (moveTo s i).set.insert oid, i,
                ((hintV s v).map (· + 1)).getD s.lastV⟩ : CS).ids = s.ids.insertIdx i oid := by
              rw [push_ids, hp, hsame.ids]
            have hlv : (⟨(moveTo s i).pre.push oid, (moveTo s i).preL.push true, (moveTo s i).post,
                (moveTo s i).postL, (moveTo s i).set.insert oid, i,
                ((hintV s v).map (· + 1)).getD s.lastV⟩ : CS).lv = s.lv.insertIdx i true := by
              rw [push_lv _ ht.pre, hp, hsame.lv]
            refine ⟨?_, ?_⟩
            · simp only [Option.some.injEq]
              unfold insA
              rw [dif_pos (by rw [toA_size s hv]; exact his)]
              simp only [toA, hids, hlv]
              rw [zip_insertIdx _ _ _ _ _ (len_eq hv) (by rw [← size_eq]; exact his), List.insertIdx_toArray]
            · intro t' ht'
              simp only [Option.some.injEq] at ht'
              subst ht'
              have hperm : (s.ids.insertIdx i oid).Perm (oid :: s.ids) :=
                List.perm_insertIdx _ _ (by rw [← size_eq]; exact his)
              refine ⟨by simp [ht.pre], ht.post, ?_, ?_⟩
              · rw [hids]; exact hperm.nodup_iff.2 (List.nodup_cons.2 ⟨hnot, hv.nodup⟩)
              · intro y
                rw [hids, Std.HashSet.contains_insert, hsame.set, hv.set]
                apply Bool.eq_iff_iff.2
                simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, hperm.mem_iff, List.mem_cons]
                constructor
                · rintro (h | h)
                  · exact .inl h.symm
                  · exact .inr h
                · rintro (h | h)
                  · exact .inl h.symm
                  · exact .inr h
          · simp [hij]
  | del x =>
    simp only [placeD, placeB, toA_any s hv]
    by_cases hc : s.set.contains x = true
    · simp only [hc, ite_true]
      have hx : x ∈ s.ids := by rw [hv.set] at hc; simpa using hc
      rw [findD_eq s hv]
      cases hf : s.ids.findIdx? (· == x) with
      | none => exact absurd hx (findIdx_none hf)
      | some k =>
        have hk := findIdx_some hf
        have hkl : k < s.size := by
          rw [size_eq]; rcases (List.getElem?_eq_some_iff).1 hk with ⟨h, _⟩; exact h
        refine ⟨?_, fun t ht => ?_⟩
        · simp only [Option.map_some, Option.some.injEq, toA, setDead_ids, setDead_lv s hv k hkl]
          rw [zip_set_dead _ _ _ hv.nodup hk, List.map_toArray]
          rfl
        · simp only [Option.some.injEq] at ht; subst ht; exact setDead_inv s hv k
    · simp [hc]

end CS

end Mochi.Impl.LinesS

namespace Mochi.Impl.LinesS
namespace CS

/-- The empty state. -/
def empty : CS := ⟨#[], #[], #[], #[], {}, 0, 0⟩

theorem empty_inv : Inv empty := ⟨rfl, rfl, List.nodup_nil, fun x => by simp [empty, ids]⟩

theorem empty_toA : toA empty = #[] := rfl

def placeRunD (l : List Lines.Op) (s : CS) : Option CS := l.foldlM (fun s o => placeD o s) s

theorem placeRunD_ok : ∀ (l : List Lines.Op) (s : CS), Inv s →
    (placeRunD l s).map toA = placeRunB l (toA s) ∧ ∀ t, placeRunD l s = some t → Inv t
  | [], s, hv => ⟨rfl, fun t h => by simp [placeRunD] at h; exact h ▸ hv⟩
  | o :: l, s, hv => by
    unfold placeRunD placeRunB
    rw [List.foldlM_cons, List.foldlM_cons]
    obtain ⟨h1, h2⟩ := placeD_ok o s hv
    cases hp : placeD o s with
    | none =>
      rw [hp] at h1
      simp only [Option.map_none] at h1
      rw [← h1]
      exact ⟨rfl, fun t h => by simp at h⟩
    | some t =>
      rw [hp] at h1
      simp only [Option.map_some] at h1
      rw [← h1]
      exact placeRunD_ok l t (h2 t hp)

theorem bind_placeRunD (sb : Option CS) (hs : ∀ t, sb = some t → Inv t) (l : List Lines.Op) :
    (sb.bind (placeRunD l)).map toA = (sb.map toA).bind (placeRunB l) ∧
      ∀ t, sb.bind (placeRunD l) = some t → Inv t := by
  cases sb with
  | none => exact ⟨rfl, fun t h => by simp at h⟩
  | some s =>
    obtain ⟨h1, h2⟩ := placeRunD_ok l s (hs s rfl)
    exact ⟨h1, fun t h => h2 t h⟩

end CS
end Mochi.Impl.LinesS

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT)
open Mochi.Impl.LinesS (CS)

/-- `chainGoB`, on cursor states. -/
def chainGoD (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    Nat × Option CS → List (Change R) → List (ChangeId × Option (List (Nat × LineKind)))
  | _, [] => []
  | (k, sb), c :: cs =>
    let L := pastAt es adj fuel W c
    let m := commonLen (L.map (·.id)) (W.map (·.id))
    if k ≤ m then
      let sm := sb.bind (CS.placeRunD (opsW ops ((W.take m).drop k)))
      let st' := sm.bind (CS.placeRunD (opsW ops (L.drop m)))
      (c.id, st'.map fun t => postDiffO (ops c) t.toA.toList) :: chainGoD es adj fuel ops W (m, sm) cs
    else
      (c.id, (CS.placeRunD (opsW ops L) CS.empty).map fun t => postDiffO (ops c) t.toA.toList) ::
        chainGoD es adj fuel ops W (k, sb) cs

theorem chainGoD_eq (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    ∀ (cs : List (Change R)) (k : Nat) (sb : Option CS), (∀ t, sb = some t → CS.Inv t) →
      chainGoD es adj fuel ops W (k, sb) cs = chainGoB es adj fuel ops W (k, sb.map CS.toA) cs
  | [], _, _, _ => by simp [chainGoD, chainGoB]
  | c :: cs, k, sb, hs => by
    unfold chainGoD chainGoB
    dsimp only
    generalize commonLen ((pastAt es adj fuel W c).map (·.id)) (W.map (·.id)) = m
    split
    · obtain ⟨h1, h2⟩ := CS.bind_placeRunD sb hs (opsW ops ((W.take m).drop k))
      obtain ⟨h3, _⟩ := CS.bind_placeRunD _ h2 (opsW ops ((pastAt es adj fuel W c).drop m))
      have e1 := chainGoD_eq es adj fuel ops W cs m _ h2
      rw [e1, ← h1, ← h3, Option.map_map]
      rfl
    · obtain ⟨h1, _⟩ := CS.placeRunD_ok (opsW ops (pastAt es adj fuel W c)) CS.empty CS.empty_inv
      have e1 := chainGoD_eq es adj fuel ops W cs k sb hs
      rw [e1, ← CS.empty_toA, ← h1, Option.map_map]
      rfl

def chainMapD (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups)
    (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) (p : Path) :
    Std.HashMap ChangeId (Option (List (Nat × LineKind))) :=
  let W := B.getD p []
  (chainGoD es adj fuel (opsBy GM p) W (0, some CS.empty) (W.filter fun c => decide (c.id ∈ M))).foldr
    (fun x m => m.insert x.1 x.2) {}

theorem chainMapD_eq : @chainMapD = @chainMapB := by
  funext es adj fuel GM M B p
  unfold chainMapD chainMapB
  dsimp only
  rw [chainGoD_eq _ _ _ _ _ _ 0 (some CS.empty) (fun t h => by simp at h; exact h ▸ CS.empty_inv)]
  rfl

def placeMapD (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups) (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) :
    Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind)))) :=
  B.fold (fun m p _ => match p with
    | ["f", _] => m.insert p (chainMapD es adj fuel GM M B p)
    | _ => m) {}

theorem placeMapD_eq : @placeMapD = @placeMapB := by
  funext es adj fuel GM M B
  unfold placeMapD placeMapB
  rw [chainMapD_eq]
  try rfl

def siteIncFD (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let M := mainOf st
  let todo := M.filter fun i => !C.contains i
  let D := placeMapD es adj fuel (opsMap SG) todo (buckets S)
  siteIncW st fl (rowsF C D es adj fuel SG)

theorem siteIncFD_eq : @siteIncFD = @siteIncFB := by
  funext st fl C
  unfold siteIncFD siteIncFB
  rw [placeMapD_eq]

def siteIncJFD (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteIncFD st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJT st fl), ("cache", .null)]

theorem siteIncJFD_eq : @siteIncJFD = @siteIncJFB := by
  funext st fl prev
  unfold siteIncJFD siteIncJFB
  rw [siteIncFD_eq]

def siteJPD (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  if nodupGo {} ((storeOfT st).map (·.id)) then (siteIncFD st fl {}).1 else siteJT st fl

theorem siteJPD_eq : @siteJPD = @siteJPB := by
  funext st fl
  unfold siteJPD siteJPB
  rw [siteIncFD_eq]

/-- `siteText`, placing on cursor states. -/
def siteTextD (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineS (siteJPD st (flagsK noFlags log st kept))), [])

theorem siteTextD_eq : @siteTextD = @siteText := by
  funext noFlags kept ck log objs
  unfold siteTextD siteText
  rw [siteJPD_eq]
  try rfl

/-- `siteIncText`, placing on cursor states. -/
def siteIncTextD (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineS (siteIncJFD st (flagsK noFlags log st kept) prev)), [])

theorem siteIncTextD_eq : @siteIncTextD = @siteIncText := by
  funext noFlags kept prev ck log objs
  unfold siteIncTextD siteIncText
  rw [siteIncJFD_eq]
  try rfl

end Mochi.Forge.Site
