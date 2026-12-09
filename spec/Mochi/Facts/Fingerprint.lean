import Mochi.Facts.FromEnv
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Statement fingerprints: what a pinned statement means, and when that changed

A pinned statement's *meaning* is its elaborated type and everything Lean may
unfold while reading it: the definitions, abbreviations, instances,
structures and inductive types it mentions, with their bodies, transitively.
A theorem's proof is not part of it (proof irrelevance): a theorem mentioned
by a statement contributes its type only.

Each constant is a **node** (`FNode`): its kind, universe parameters, the
hash of its elaborated type (`stmtOf`, injective up to SHA-256 by
`exprHash_inj`), the hash of its body when Lean may unfold it, and the
constants its type (and body) mention. `nodeOf` reads one off a
`ConstantInfo`, so nodes come from `.olean` files without elaborating
anything (`Shell/Olean.lean`).

A landing compares the nodes **before** (`E`) and **after** (`E'`).
`Flag E E' p` says some node `p` reaches in `E` differs between the two.
The laws:

* `unflagged_same`: if `p` is not flagged, then `p` reaches exactly the same
  constants in both, and every one of them is the same node. Nothing `p`'s
  meaning is made of changed, so its fingerprint (`fp`, a function of those
  nodes alone) is the same: `fp_eq_of_unflagged`.
* `flag_symm`: it does not matter which side the walk is taken on.
* `mem_flagged`: the executable check (`flagged`) reports every pinned name
  that is flagged (`flagged_complete`), and when its fixpoint closes, which
  it reports, only those (`flagged_exact`). If it ever ran out of fuel it
  would report every pinned name, which is still never a missed change.

So: **if a pinned statement's meaning could have changed, it is flagged.**
A proof-only landing changes no node (a theorem's node has no proof in it),
so nothing is flagged, and the check costs a walk over the changed nodes.
-/

namespace Mochi.Facts.Fp

open Mochi.Facts

/-- One constant, as far as meaning goes. -/
structure FNode where
  kind : Kind
  levels : List String
  /-- `stmtOf` of the elaborated type. -/
  stmt : String
  /-- `stmtOf` of the body, for what Lean may unfold (definitions, opaque
  constants); `none` for theorems, axioms and the rest. -/
  body : Option String
  /-- The constants the type mentions, and the body's for a definition; an
  inductive type's constructors. -/
  deps : List String
  deriving DecidableEq, Repr, Inhabited

/-- A constant's node: what a statement mentioning it depends on. -/
def nodeOf (ci : Lean.ConstantInfo) : FNode :=
  let levels := ci.levelParams.map toString
  match ci with
  | .defnInfo v => ⟨kindOf ci, levels, stmtOf v.type, some (stmtOf v.value),
      (constsAux v.type (constsOf v.value)).map nameStr⟩
  | .opaqueInfo v => ⟨kindOf ci, levels, stmtOf v.type, some (stmtOf v.value),
      (constsAux v.type (constsOf v.value)).map nameStr⟩
  | .inductInfo v => ⟨kindOf ci, levels, stmtOf v.type, none, (constsAux v.type v.ctors).map nameStr⟩
  | _ => ⟨kindOf ci, levels, stmtOf ci.type, none, (constsOf ci.type).map nameStr⟩

abbrev Nodes := Std.HashMap String FNode

/-- `a` mentions `b`. -/
def Step (E : Nodes) (a b : String) : Prop := ∃ nd, E[a]? = some nd ∧ b ∈ nd.deps

/-- `m` is a different node after than before (or exists on one side only). -/
def Changed (E E' : Nodes) (m : String) : Prop := E[m]? ≠ E'[m]?

/-- `a` reaches `b` in zero or more steps. -/
inductive Reach (E : Nodes) : String → String → Prop
  | refl (a : String) : Reach E a a
  | tail {a b c : String} : Reach E a b → Step E b c → Reach E a c

theorem Reach.head {E : Nodes} {a b c : String} (h : Step E a b) (hbc : Reach E b c) :
    Reach E a c := by
  induction hbc with
  | refl => exact .tail (.refl a) h
  | tail _ hs ih => exact .tail ih hs

/-- Something `p` reaches changed. -/
def Flag (E E' : Nodes) (p : String) : Prop :=
  ∃ m, Reach E p m ∧ Changed E E' m

/-! ## What an unflagged statement keeps -/

theorem unflagged_fwd {E E' : Nodes} {p : String} (h : ¬ Flag E E' p) :
    ∀ {m}, Reach E p m →
      Reach E' p m ∧ E[m]? = E'[m]? := by
  intro m hm
  induction hm with
  | refl =>
    refine ⟨.refl _, ?_⟩
    exact Classical.byContradiction fun hc => h ⟨p, .refl _, hc⟩
  | @tail a b hpa hab ih =>
    obtain ⟨hpa', hea⟩ := ih
    obtain ⟨nd, hnd, hb⟩ := hab
    have hb' : E[b]? = E'[b]? :=
      Classical.byContradiction fun hc => h ⟨b, hpa.tail ⟨nd, hnd, hb⟩, hc⟩
    exact ⟨hpa'.tail ⟨nd, hea ▸ hnd, hb⟩, hb'⟩

theorem unflagged_bwd {E E' : Nodes} {p : String} (h : ¬ Flag E E' p) :
    ∀ {m}, Reach E' p m → Reach E p m := by
  intro m hm
  induction hm with
  | refl => exact .refl _
  | @tail a b _ hab ih =>
    obtain ⟨nd, hnd, hb⟩ := hab
    have hea := (unflagged_fwd h ih).2
    exact ih.tail ⟨nd, hea.trans hnd, hb⟩

/-- **An unflagged statement means what it meant.** It reaches the same
constants before and after, and each is the same node: the same type, the
same body where Lean may unfold it, the same mentions. -/
theorem unflagged_same {E E' : Nodes} {p : String} (h : ¬ Flag E E' p) (m : String) :
    (Reach E p m ↔ Reach E' p m) ∧
    (Reach E p m → E[m]? = E'[m]?) :=
  ⟨⟨fun hm => (unflagged_fwd h hm).1, unflagged_bwd h⟩, fun hm => (unflagged_fwd h hm).2⟩

theorem changed_symm {E E' : Nodes} {m : String} : Changed E E' m ↔ Changed E' E m := by
  unfold Changed; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

theorem flag_swap {E E' : Nodes} {p : String} (hf : Flag E E' p) : Flag E' E p := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨m, hm, hc⟩ := hf
  -- not flagged walking `E'`: the `E`-path is an `E'`-path, along which nothing changed
  exact hc (unflagged_fwd hn (unflagged_bwd hn hm)).2.symm

/-- The flag does not depend on which side is walked. -/
theorem flag_symm {E E' : Nodes} {p : String} : Flag E E' p ↔ Flag E' E p :=
  ⟨flag_swap, flag_swap⟩

/-! ## The fingerprint -/

/-- A statement's fingerprint, given the constants it reaches: each with its
node, in a fixed order. `fp` is any function of that list (the shell hashes
it); the point is what it is a function *of*. -/
def closureNodes (E : Nodes) (reach : List String) : List (String × Option FNode) :=
  reach.map fun n => (n, E[n]?)

/-- When `p` is unflagged and the shell's walk lists the same constants on
both sides (`unflagged_same` says the reachable sets agree), the fingerprint
inputs are equal, so any fingerprint of them is. -/
theorem fp_eq_of_unflagged {E E' : Nodes} {p : String} (h : ¬ Flag E E' p)
    (reach : List String) (hr : ∀ m ∈ reach, Reach E p m)
    {β : Type} (fp : List (String × Option FNode) → β) :
    fp (closureNodes E reach) = fp (closureNodes E' reach) := by
  congr 1
  unfold closureNodes
  apply List.map_congr_left
  intro m hm
  rw [(unflagged_fwd h (hr m hm)).2]

/-! ## The check -/

/-- Every name whose node differs, on either side. -/
def changedSet (E E' : Nodes) : Std.HashSet String :=
  let s := E.toList.foldl (fun s (n, nd) => if E'[n]? == some nd then s else s.insert n) {}
  E'.toList.foldl (fun s (n, nd) => if E[n]? == some nd then s else s.insert n) s

/-- One round: add every constant that mentions something already in. -/
def grow (E : Nodes) (F : Std.HashSet String) : Std.HashSet String :=
  E.toList.foldl (fun s (a, nd) => if nd.deps.any F.contains then s.insert a else s) F

/-- `F` is closed: nothing outside it mentions something inside it. -/
def closed (E : Nodes) (F : Std.HashSet String) : Bool :=
  E.toList.all fun (a, nd) => F.contains a || !(nd.deps.any F.contains)

/-- Grow until closed, at most `fuel` rounds; `none` if the fuel ran out. -/
def fix (E : Nodes) : Nat → Std.HashSet String → Option (Std.HashSet String)
  | 0, F => if closed E F then some F else none
  | k + 1, F => if closed E F then some F else fix E k (grow E F)

/-- The pinned names whose meaning may have changed. `exact` is whether the
fixpoint closed; if it did not, every pinned name is reported. -/
def flagged (E E' : Nodes) (pinned : List String) : List String × Bool :=
  match fix E (E.size + 1) (changedSet E E') with
  | some F => (pinned.filter F.contains, true)
  | none => (pinned, false)

/-! ### Its laws -/

theorem mem_foldl_insert_if {α : Type} (l : List α) (key : α → String) (c : α → Bool)
    (s : Std.HashSet String) (x : String) :
    x ∈ l.foldl (fun s a => if c a then s.insert (key a) else s) s ↔
      x ∈ s ∨ ∃ a ∈ l, c a = true ∧ key a = x := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    by_cases hc : c a = true
    · simp only [hc, ite_true, Std.HashSet.mem_insert, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨b, hb, hcb, hk⟩)
        · exact .inr ⟨a, .inl rfl, hc, by simpa using h⟩
        · exact .inl h
        · exact .inr ⟨b, .inr hb, hcb, hk⟩
      · rintro (h | ⟨b, (rfl | hb), hcb, hk⟩)
        · exact .inl (.inr h)
        · exact .inl (.inl (by simpa using hk))
        · exact .inr ⟨b, hb, hcb, hk⟩
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨b, hb, hcb, hk⟩)
        · exact .inl h
        · exact .inr ⟨b, .inr hb, hcb, hk⟩
      · rintro (h | ⟨b, (rfl | hb), hcb, hk⟩)
        · exact .inl h
        · exact absurd hcb hc
        · exact .inr ⟨b, hb, hcb, hk⟩

theorem mem_changedSet {E E' : Nodes} {n : String} : n ∈ changedSet E E' ↔ Changed E E' n := by
  unfold changedSet Changed
  have h1 := mem_foldl_insert_if E'.toList (·.1) (fun p => !(E[p.1]? == some p.2))
    (E.toList.foldl (fun s p => if !(E'[p.1]? == some p.2) then s.insert p.1 else s) {}) n
  have h2 := mem_foldl_insert_if E.toList (·.1) (fun p => !(E'[p.1]? == some p.2)) {} n
  have e1 : (fun (s : Std.HashSet String) (p : String × FNode) =>
      if E'[p.1]? == some p.2 then s else s.insert p.1) =
      (fun s p => if !(E'[p.1]? == some p.2) then s.insert p.1 else s) := by
    funext s p; cases (E'[p.1]? == some p.2) <;> rfl
  have e2 : (fun (s : Std.HashSet String) (p : String × FNode) =>
      if E[p.1]? == some p.2 then s else s.insert p.1) =
      (fun s p => if !(E[p.1]? == some p.2) then s.insert p.1 else s) := by
    funext s p; cases (E[p.1]? == some p.2) <;> rfl
  simp only [e1, e2]
  rw [h1, h2]
  simp only [Std.HashSet.not_mem_empty, false_or, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ((⟨⟨a, v⟩, hm, hc, rfl⟩) | ⟨⟨a, v⟩, hm, hc, rfl⟩)
    · have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm
      intro he; simp only at hm hc; rw [hm] at he; exact hc he.symm
    · have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm
      intro he; simp only at hm hc; rw [hm] at he; exact hc he
  · intro hne
    cases hE : E[n]? with
    | some v =>
      exact .inl ⟨⟨n, v⟩, Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hE,
        fun h => hne (hE.trans h.symm), rfl⟩
    | none =>
      cases hE' : E'[n]? with
      | some v => exact .inr ⟨⟨n, v⟩, Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hE', by simp [hE], rfl⟩
      | none => exact absurd (hE.trans hE'.symm) hne

theorem mem_grow {E : Nodes} {F : Std.HashSet String} {x : String} :
    x ∈ grow E F ↔ x ∈ F ∨ ∃ nd, E[x]? = some nd ∧ ∃ d ∈ nd.deps, d ∈ F := by
  unfold grow
  rw [mem_foldl_insert_if E.toList (·.1) (fun p => p.2.deps.any F.contains) F x]
  simp only [List.any_eq_true, Std.HashSet.contains_iff_mem]
  constructor
  · rintro (h | ⟨⟨a, nd⟩, hm, ⟨d, hd, hdF⟩, rfl⟩)
    · exact .inl h
    · exact .inr ⟨nd, Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm, d, hd, hdF⟩
  · rintro (h | ⟨nd, hm, d, hd, hdF⟩)
    · exact .inl h
    · exact .inr ⟨⟨x, nd⟩, Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hm, ⟨d, hd, hdF⟩, rfl⟩

theorem closed_spec {E : Nodes} {F : Std.HashSet String} (h : closed E F = true) {a b : String}
    (hab : Step E a b) (hb : b ∈ F) : a ∈ F := by
  unfold closed at h
  obtain ⟨nd, hnd, hdep⟩ := hab
  have := List.all_eq_true.1 h ⟨a, nd⟩ (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hnd)
  simp only [Bool.or_eq_true, Std.HashSet.contains_iff_mem, Bool.not_eq_true',
    List.any_eq_false] at this
  rcases this with h1 | h1
  · exact h1
  · exact absurd (by simpa using hb) (h1 b hdep)

/-- What the fixpoint holds: everything changed, only flagged names, and
closed. -/
theorem fix_spec (E E' : Nodes) :
    ∀ (k : Nat) (F R : Std.HashSet String), fix E k F = some R →
      (∀ x, Changed E E' x → x ∈ F) → (∀ x ∈ F, Flag E E' x) →
      (∀ x, Changed E E' x → x ∈ R) ∧ (∀ x ∈ R, Flag E E' x) ∧ closed E R = true
  | 0, F, R, h, hc, hf => by
    unfold fix at h
    split at h
    · cases h; exact ⟨hc, hf, by assumption⟩
    · cases h
  | k + 1, F, R, h, hc, hf => by
    unfold fix at h
    split at h
    · cases h; exact ⟨hc, hf, by assumption⟩
    · refine fix_spec E E' k (grow E F) R h (fun x hx => mem_grow.2 (.inl (hc x hx))) ?_
      intro x hx
      rcases mem_grow.1 hx with hx | ⟨nd, hnd, d, hd, hdF⟩
      · exact hf x hx
      · obtain ⟨m, hm, hcm⟩ := hf d hdF
        exact ⟨m, Reach.head ⟨nd, hnd, hd⟩ hm, hcm⟩

/-- A closed set holding every changed name holds every flagged one. -/
theorem flag_mem_of_closed {E E' : Nodes} {R : Std.HashSet String}
    (hc : ∀ x, Changed E E' x → x ∈ R) (hcl : closed E R = true) {p : String}
    (hp : Flag E E' p) : p ∈ R := by
  obtain ⟨m, hm, hcm⟩ := hp
  -- walk the path back from `m`: each step lands in `R` because `R` is closed
  suffices ∀ a b, Reach E a b → b ∈ R → a ∈ R from this p m hm (hc m hcm)
  intro a b hab
  induction hab with
  | refl => exact id
  | tail _ hs ih => exact fun hc' => ih (closed_spec hcl hs hc')

/-- **Nothing is missed**: every pinned name whose meaning may have changed is
reported. -/
theorem flagged_complete {E E' : Nodes} {pinned : List String} {p : String}
    (hp : p ∈ pinned) (hf : Flag E E' p) : p ∈ (flagged E E' pinned).1 := by
  unfold flagged
  split
  · rename_i R hR
    obtain ⟨hc, _, hcl⟩ := fix_spec E E' _ _ R hR (fun x hx => mem_changedSet.2 hx)
      (fun x hx => ⟨x, .refl _, mem_changedSet.1 hx⟩)
    exact List.mem_filter.2 ⟨hp, by simpa using flag_mem_of_closed hc hcl hf⟩
  · exact hp

/-- **And nothing else**, when the fixpoint closed (`flagged` says so). -/
theorem flagged_exact {E E' : Nodes} {pinned : List String}
    (hx : (flagged E E' pinned).2 = true) (p : String) :
    p ∈ (flagged E E' pinned).1 ↔ p ∈ pinned ∧ Flag E E' p := by
  constructor
  · intro h
    unfold flagged at h hx
    cases hR : fix E (E.size + 1) (changedSet E E') with
    | none => rw [hR] at hx; cases hx
    | some R =>
      rw [hR] at h
      obtain ⟨_, hfl, _⟩ := fix_spec E E' _ _ R hR (fun x hx => mem_changedSet.2 hx)
        (fun x hx => ⟨x, .refl _, mem_changedSet.1 hx⟩)
      obtain ⟨hp, hR'⟩ := List.mem_filter.1 h
      exact ⟨hp, hfl p (by simpa using hR')⟩
  · rintro ⟨hp, hf⟩
    exact flagged_complete hp hf

end Mochi.Facts.Fp
