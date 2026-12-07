import Mochi.Impl.Codec

/-!
# The content-addressed object store

A pure `Hash → Bytes` map, kept as an association list. `put` stores bytes
under their hash; it never overwrites, and it reports a hash collision
instead of hiding it. Theorems (T7/G1), for any hash function:

* `get_put`: what was put can be got back, under its hash.
* `put_none_iff`: `put` fails exactly on a collision with a different object.
* `get_mono`: objects are immutable; `put` never changes an existing entry.
* `get_hash`: every stored object is stored under its own hash.
* `cache_sound`: a cache filled only with values fetched by hash agrees with
  the store, forever after.
* `getObj_putObj`: typed objects round-trip through their codec.
-/

namespace Mochi.Impl

variable {H : Type} [DecidableEq H]

structure ObjStore (H : Type) where
  objs : List (H × Bytes)

namespace ObjStore

def empty : ObjStore H := ⟨[]⟩

def get (s : ObjStore H) (h : H) : Option Bytes := s.objs.lookup h

variable (hash : Bytes → H)

/-- Store `b` under `hash b`. `none` on a collision with different bytes. -/
def put (b : Bytes) (s : ObjStore H) : Option (H × ObjStore H) :=
  match s.get (hash b) with
  | some b' => if b' = b then some (hash b, s) else none
  | none => some (hash b, ⟨(hash b, b) :: s.objs⟩)

/-- Every entry is stored under its own hash. -/
def Inv (s : ObjStore H) : Prop := ∀ p ∈ s.objs, hash p.2 = p.1

/-- A cache holds only values fetched from `s` by hash. -/
def Fetched (s : ObjStore H) (c : List (H × Bytes)) : Prop := ∀ p ∈ c, s.get p.1 = some p.2

def putObj {α} (c : Codec α) (a : α) (s : ObjStore H) : Option (H × ObjStore H) :=
  put hash (c.enc a) s

def getObj {α} (c : Codec α) (s : ObjStore H) (h : H) : Option α :=
  (s.get h).bind c.decode

omit [DecidableEq H] in
theorem inv_empty : Inv hash (empty : ObjStore H) := fun _ h => absurd h List.not_mem_nil

theorem get_put {b : Bytes} {s s' : ObjStore H} {h : H} (hp : put hash b s = some (h, s')) :
    h = hash b ∧ s'.get h = some b := by
  unfold put at hp
  split at hp
  · rename_i b' hg
    split at hp
    · rename_i he
      cases hp
      exact ⟨rfl, he ▸ hg⟩
    · cases hp
  · cases hp
    exact ⟨rfl, by simp [get]⟩

theorem put_none_iff {b : Bytes} {s : ObjStore H} :
    put hash b s = none ↔ ∃ b', s.get (hash b) = some b' ∧ b' ≠ b := by
  unfold put
  split
  · rename_i b' hg
    by_cases he : b' = b
    · subst he; simp [hg]
    · simp [he, hg]
  · rename_i hg
    simp [hg]

theorem get_mono {b : Bytes} {s s' : ObjStore H} {h k : H} {x : Bytes}
    (hp : put hash b s = some (h, s')) (hg : s.get k = some x) : s'.get k = some x := by
  unfold put at hp
  split at hp
  · split at hp
    · cases hp; exact hg
    · cases hp
  · rename_i hn
    cases hp
    by_cases hk : k = hash b
    · subst hk; rw [hn] at hg; cases hg
    · simp only [get, List.lookup_cons] at hg ⊢
      have : (k == hash b) = false := by simp [hk]
      rw [this]; exact hg

theorem inv_put {b : Bytes} {s s' : ObjStore H} {h : H} (hi : Inv hash s)
    (hp : put hash b s = some (h, s')) : Inv hash s' := by
  unfold put at hp
  split at hp
  · split at hp
    · cases hp; exact hi
    · cases hp
  · cases hp
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact hi p hp

theorem get_hash {s : ObjStore H} (hi : Inv hash s) {h : H} {b : Bytes} (hg : s.get h = some b) :
    hash b = h := by
  obtain ⟨objs⟩ := s
  unfold get at hg
  unfold Inv at hi
  simp only at hg hi
  induction objs with
  | nil => cases hg
  | cons p ps ih =>
    rw [List.lookup_cons] at hg
    split at hg
    · rename_i he
      cases hg
      have := hi p (List.mem_cons_self ..)
      rw [this]; exact (beq_iff_eq.1 he).symm
    · exact ih (fun q hq => hi q (List.mem_cons_of_mem _ hq)) hg

theorem fetched_put {b : Bytes} {s s' : ObjStore H} {h : H} {c : List (H × Bytes)}
    (hc : Fetched s c) (hp : put hash b s = some (h, s')) : Fetched s' c :=
  fun p hp' => get_mono hash hp (hc p hp')

theorem fetched_cons {s : ObjStore H} {c : List (H × Bytes)} {k : H} {x : Bytes}
    (hc : Fetched s c) (hg : s.get k = some x) : Fetched s ((k, x) :: c) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact hg
  · exact hc p hp

/-- T7: a cache that only ever held values fetched by hash agrees with the store. -/
theorem cache_sound {s : ObjStore H} {c : List (H × Bytes)} (hc : Fetched s c) {k : H} {x : Bytes}
    (hl : c.lookup k = some x) : s.get k = some x := by
  induction c with
  | nil => cases hl
  | cons p ps ih =>
    rw [List.lookup_cons] at hl
    split at hl
    · rename_i he
      cases hl
      have := hc p (List.mem_cons_self ..)
      rw [beq_iff_eq.1 he]; exact this
    · exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hl

theorem getObj_putObj {α} (c : Codec α) {a : α} {s s' : ObjStore H} {h : H}
    (hp : putObj hash c a s = some (h, s')) : getObj c s' h = some a := by
  unfold getObj
  rw [(get_put hash hp).2]
  exact c.decode_encode a

end ObjStore
end Mochi.Impl
