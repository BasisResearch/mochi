import Mochi.Impl.Agent.Cli

/-!
# Conflict leases

One record covers an entire set of open conflicts. The caller expands the requested
ids at the current head, checks the lease and commits under the same store lock.
Times are server Unix seconds. Tokens fence stale requests from a workspace whose
previous lease expired or was released. They are generation numbers, not secrets.
-/

namespace Mochi.Coord.Claims

open Mochi.Impl.Agent

structure Lease where
  owner : String
  token : Nat
  expires : Nat
  ids : List String
  /-- Number of landed changes at acquisition. Earlier resolutions cannot retire this lease. -/
  since : Nat := 0
  deriving Repr, DecidableEq, BEq

/-- Keep the generation even after the last lease is gone. -/
structure State where
  generation : Nat := 0
  leases : List Lease := []
  deriving Repr, DecidableEq, BEq, Inhabited

def live (s : State) (now : Nat) : List Lease :=
  s.leases.filter fun l => now < l.expires

private def intersects (xs ys : List String) : Bool :=
  xs.any ys.contains

/-- Each open landing links its id to the files keeping it open. The stale flag
does not connect otherwise independent landings. -/
def group (it : Item) : List String :=
  it.id :: (itemOpenBy it).filter (· != "stale")

/-- Consume a whole intersecting group and look again. An earlier group may
become reachable through a file shared with a later one. -/
private def grow (pending : List (List String)) (known : List String) : List String :=
  match _h : pending.find? (fun g => intersects g known) with
  | none => known
  | some g => grow (pending.erase g) (g ++ known)
termination_by pending.length
decreasing_by
  have hm := List.mem_of_find?_eq_some _h
  have hpos := List.length_pos_of_mem hm
  rw [List.length_erase_of_mem hm]
  omega

private def groups (items : List Item) : List (List String) :=
  ((items.filter (·.isOpen)).map group).filter (fun g => g.length > 1)

def expand (items : List Item) (ids : List String) : List String :=
  (grow (groups items) ids).eraseDups

def blocker (s : State) (now : Nat) (ids : List String) : Option Lease :=
  (live s now).find? fun l => intersects l.ids ids

private def busy (l : Lease) : String :=
  s!"conflicts {String.intercalate " " l.ids} claimed by {l.owner} until {l.expires}"

private def validId (id : String) : Bool :=
  match id.toList with
  | c :: ds => (c == 'L' || c == 'F') && ds != [] && ds.all Char.isDigit &&
      (ds.head? != some '0' || ds.length == 1)
  | [] => false

def validGroup (owner : String) (ids : List String) : Bool :=
  validWsName owner && !ids.isEmpty && ids.all validId

private def ttlError := "lease duration must be 1 to 3600 seconds"
private def staleError := "no matching live claim for this workspace and token"

/-- An exact retry recovers the original reply without extending its expiry. -/
def claim (s : State) (now ttl : Nat) (owner : String) (ids : List String) (since : Nat := 0) :
    Except String (State × Lease) :=
  if ttl = 0 ∨ ttl > 3600 then .error ttlError
  else if !validGroup owner ids then .error "expected workspace and conflict ids"
  else match blocker s now ids with
  | some l =>
    if l.owner = owner ∧ l.ids.all ids.contains ∧ ids.all l.ids.contains then .ok (s, l)
    else .error (busy l)
  | none =>
    let l : Lease := ⟨owner, s.generation + 1, now + ttl, ids.eraseDups, since⟩
    .ok (⟨l.token, l :: live s now⟩, l)

private def matchesLease (owner : String) (token : Nat) (l : Lease) : Bool :=
  l.owner == owner && l.token == token

def renew (s : State) (now ttl : Nat) (owner : String) (token : Nat) :
    Except String (State × Lease) :=
  if ttl = 0 ∨ ttl > 3600 then .error ttlError
  else
    let ls := live s now
    match ls.find? (matchesLease owner token) with
    | none => .error staleError
    | some l =>
      let updated := { l with expires := now + ttl }
      .ok (⟨s.generation, updated :: ls.filter (fun a => !matchesLease owner token a)⟩, updated)

def release (s : State) (now : Nat) (owner : String) (token : Nat) : Except String State :=
  let ls := live s now
  if ls.any (matchesLease owner token) then
    .ok ⟨s.generation, ls.filter (fun a => !matchesLease owner token a)⟩
  else .error staleError

def holders (s : State) (now : Nat) (ids : List String) :=
  (live s now).filter fun l => intersects l.ids ids

theorem holders_mono {small large : List String} (s : State) (now : Nat) (sub : small ⊆ large) :
    (holders s now small).length ≤ (holders s now large).length := by
  unfold holders
  generalize live s now = ls
  induction ls with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    by_cases h : intersects a.ids small
    · obtain ⟨i, hi, inSmall⟩ := List.any_eq_true.mp h
      have h' : intersects a.ids large := List.any_eq_true.mpr
        ⟨i, hi, List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp inSmall))⟩
      simp [h, h', ih]
    · by_cases b : intersects a.ids large <;> simp [h, b] <;> omega

/-- A subset must not renew a lease spanning a blocked component. -/
def renewFor (s : State) (now ttl : Nat) (owner : String) (token : Nat) (ids : List String) :
    Except String (State × Lease) := do
  let (next,l) ← renew s now ttl owner token
  unless l.ids.all ids.contains do throw "renew the full claim or release it"
  return (next,l)

theorem renewed_covered {s next : State} {now ttl token : Nat} {owner : String}
    {ids : List String} {l : Lease}
    (ok : renewFor s now ttl owner token ids = .ok (next,l)) :
    renew s now ttl owner token = .ok (next,l) ∧ l.ids ⊆ ids := by
  unfold renewFor at ok
  cases h : renew s now ttl owner token with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok pair =>
    obtain ⟨t,a⟩ := pair
    by_cases all : a.ids.all ids.contains
    · simp [h, all, Bind.bind, Except.bind, pure, Except.pure] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp all i hi)⟩
    · simp [h, all, Bind.bind, Except.bind, throw, Except.error] at ok

/-- A newly linked group can intersect multiple previous leases. Require a match
for every overlap. A stale token also fails when its group is now unclaimed. -/
def checkResolve (s : State) (now : Nat) (owner : String) (token : Option Nat)
    (ids : List String) : Except String Unit :=
  let hits := holders s now ids
  match hits.find? (fun l => l.owner != owner || some l.token != token) with
  | some l => .error (busy l)
  | none => if token.isSome && hits.isEmpty then .error staleError else .ok ()

/-! ## Versioned sidecar

Count the records so truncation at a line boundary fails closed. Reject duplicate
tokens, overlapping groups, invalid workspace names and noncanonical encodings. -/

def encode (s : State) : String :=
  let header := s!"mochi-claims 1 {s.generation} {s.leases.length}\n"
  header ++ String.join (s.leases.map fun l =>
    s!"{l.owner} {l.token} {l.expires} {l.since} {String.intercalate " " l.ids}\n")

private def parseLine (line : String) : Option Lease := do
  let owner :: token :: expires :: since :: ids := line.splitOn " " | none
  guard (validGroup owner ids)
  return ⟨owner, ← token.toNat?, ← expires.toNat?, ids, ← since.toNat?⟩

private def decode (raw : String) : Option State := do
  let header :: lines := raw.splitOn "\n" | none
  let ["mochi-claims", "1", gen, count] := header.splitOn " " | none
  let generation ← gen.toNat?
  let leases ← lines.dropLast.mapM parseLine
  guard (leases.length == (← count.toNat?))
  guard (leases.all fun l => l.token > 0 && l.token <= generation && l.expires > 0)
  guard (leases.map (·.token)).Nodup
  guard (leases.flatMap (·.ids)).Nodup
  return ⟨generation, leases⟩

def parse (raw : String) : Except String State :=
  match decode raw with
  | some s => if encode s = raw then .ok s else .error "noncanonical claims file"
  | none => .error "invalid claims file"

/-! ## Coverage and exclusion -/

private theorem hit {x : String} {a b : List String} (ha : x ∈ a) (hb : x ∈ b) :
    intersects a b = true :=
  List.any_eq_true.mpr ⟨x, ha, List.contains_iff_mem.mpr hb⟩

private theorem grow_spec (pending : List (List String)) (known : List String) :
    known ⊆ grow pending known ∧
    ∀ g ∈ pending, ∀ x ∈ g, x ∈ grow pending known → g ⊆ grow pending known := by
  induction pending, known using grow.induct with
  | case1 p k h =>
    rw [grow, h]
    exact ⟨fun _ hx => hx, fun g hg _ hx hxk =>
      False.elim (List.find?_eq_none.mp h g hg (hit hx hxk))⟩
  | case2 p k g h ih =>
    rw [grow, h]
    refine ⟨fun _ hx => ih.1 (List.mem_append_right _ hx), ?_⟩
    intro a ha x hx hxk
    by_cases he : a = g
    · subst a
      exact fun _ hy => ih.1 (List.mem_append_left _ hy)
    exact ih.2 a ((List.mem_erase_of_ne he).mpr ha) x hx hxk

theorem expand_includes (items : List Item) (ids : List String) : ids ⊆ expand items ids :=
  fun _ h => List.mem_eraseDups.mpr ((grow_spec _ _).1 h)

/-- Naming either an open landing or any of its linked files covers the whole group. -/
theorem expand_closed {items : List Item} {ids : List String} {it : Item}
    (hi : it ∈ items) (ho : it.isOpen) {x : String} (hx : x ∈ group it)
    (he : x ∈ expand items ids) : group it ⊆ expand items ids := by
  intro y hy
  by_cases hlen : (group it).length > 1
  · have hg : group it ∈ groups items := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hi, ho⟩, rfl⟩, decide_eq_true hlen⟩
    exact List.mem_eraseDups.mpr
      ((grow_spec _ _).2 _ hg x hx (List.mem_eraseDups.mp he) hy)
  have heq : x = y := by
    cases h : group it with
    | nil => simp [h] at hx
    | cons a as =>
      cases as with
      | nil => simp [h] at hx hy; exact hx.trans hy.symm
      | cons b bs => simp [h] at hlen
  exact heq ▸ he

private theorem grow_least {pending : List (List String)} {known bound : List String}
    (start : known ⊆ bound)
    (closed : ∀ g ∈ pending, ∀ x ∈ g, x ∈ bound → g ⊆ bound) :
    grow pending known ⊆ bound := by
  induction pending, known using grow.induct with
  | case1 p k h => rw [grow, h]; exact start
  | case2 p k g h ih =>
    rw [grow, h]
    have hhit := List.find?_some h
    change intersects g k = true at hhit
    obtain ⟨x, hx, hk⟩ := List.any_eq_true.mp hhit
    have hg := closed g (List.mem_of_find?_eq_some h) x hx (start (List.contains_iff_mem.mp hk))
    apply ih
    · intro y hy
      exact (List.mem_append.mp hy).elim (fun h => hg h) (fun h => start h)
    · exact fun a ha => closed a (List.mem_of_mem_erase ha)

/-- The expansion never reaches an independent group: every closed superset
of the request contains the result. -/
theorem expand_least {items : List Item} {ids bound : List String} (start : ids ⊆ bound)
    (closed : ∀ it ∈ items, it.isOpen → ∀ x ∈ group it, x ∈ bound → group it ⊆ bound) :
    expand items ids ⊆ bound := by
  have hg : grow (groups items) ids ⊆ bound := by
    apply grow_least start
    intro g h
    obtain ⟨it, hi, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact closed it (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2
  exact fun _ hx => hg (List.mem_eraseDups.mp hx)

variable {s next : State} {l prior : Lease} {owner : String} {now ttl token since : Nat}
  {ids : List String} {x : String}

/-- Every overlapping live lease, even after a group grows, authorized this resolve. -/
theorem resolve_authorized {ticket : Option Nat}
    (ok : checkResolve s now owner ticket ids = .ok ())
    (hl : l ∈ live s now) (hx : x ∈ l.ids) (hi : x ∈ ids) :
    l.owner = owner ∧ some l.token = ticket := by
  unfold checkResolve at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i h
    have good := List.find?_eq_none.mp h l (List.mem_filter.mpr ⟨hl, hit hx hi⟩)
    simpa using good

/-- A successful claim covers the requested set, preserves every live lease and
either leaves the table unchanged or allocates a fresh, disjoint group. -/
theorem claim_atomic (ok : claim s now ttl owner ids since = .ok (next, l)) :
    l ∈ live next now ∧ l.owner = owner ∧ (∀ i, i ∈ l.ids ↔ i ∈ ids) ∧
    (next = s ∨ (l.token = s.generation + 1 ∧ l.since = since ∧
       ∀ a ∈ live s now, a ∈ next.leases ∧ ∀ i ∈ a.ids, i ∉ ids)) := by
  unfold claim at ok
  split at ok
  · contradiction
  · rename_i duration
    split at ok
    · contradiction
    split at ok
    · rename_i found
      split at ok
      · rename_i same
        cases ok
        obtain ⟨own, sub, sup⟩ := same
        refine ⟨List.mem_of_find?_eq_some found, own, fun i =>
          ⟨fun hi => List.contains_iff_mem.mp (List.all_eq_true.mp sub i hi),
           fun hi => List.contains_iff_mem.mp (List.all_eq_true.mp sup i hi)⟩, ?_⟩
        exact Or.inl rfl
      · contradiction
    · rename_i found
      cases ok
      refine ⟨List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true (by dsimp; omega)⟩,
        rfl, fun _ => List.mem_eraseDups, Or.inr ⟨rfl, rfl, fun a ha => ⟨List.mem_cons_of_mem _ ha, ?_⟩⟩⟩
      exact fun _ h1 h2 => List.find?_eq_none.mp found a ha (hit h1 h2)

/-- Renew rewrites exactly one holder's lease and leaves unrelated live leases intact. -/
theorem renew_authorized (ok : renew s now ttl owner token = .ok (next, l)) :
    next.generation = s.generation ∧ l.owner = owner ∧ l.token = token ∧
    l.expires = now + ttl ∧
    (∃ a ∈ live s now, a.owner = owner ∧ a.token = token ∧ a.ids = l.ids ∧ a.since = l.since) ∧
    ∀ a ∈ live s now, a.owner ≠ owner ∨ a.token ≠ token → a ∈ next.leases := by
  unfold renew at ok
  split at ok
  · contradiction
  dsimp only at ok
  split at ok
  · contradiction
  rename_i a found
  cases ok
  have hm := List.find?_some found
  simp only [matchesLease, Bool.and_eq_true, beq_iff_eq] at hm
  refine ⟨rfl, hm.1, hm.2, rfl,
    ⟨a, List.mem_of_find?_eq_some found, hm.1, hm.2, rfl, rfl⟩, ?_⟩
  intro b hb other
  apply List.mem_cons_of_mem
  exact List.mem_filter.mpr ⟨hb, by rcases other with ho | ht <;> simp_all [matchesLease]⟩

/-- Release requires an unexpired matching token and removes exactly that
holder's group from the live set. It never resets the generation. -/
theorem release_authorized (ok : release s now owner token = .ok next) :
    next.generation = s.generation ∧
    (∃ a ∈ live s now, a.owner = owner ∧ a.token = token) ∧
    ∀ a, a ∈ next.leases ↔ a ∈ live s now ∧ ¬(a.owner = owner ∧ a.token = token) := by
  unfold release at ok
  dsimp only at ok
  split at ok
  · rename_i matched
    cases ok
    refine ⟨rfl, ?_, ?_⟩
    · simpa only [List.any_eq_true, matchesLease, Bool.and_eq_true, beq_iff_eq] using matched
    · simp [matchesLease]; grind
  · contradiction

/-- No garbage collector is needed. Even at the expiry second a previously
claimed set can acquire a fresh generation, provided no live holder overlaps. -/
theorem reclaim (since : Nat) (valid : validGroup owner ids) (duration : 0 < ttl ∧ ttl ≤ 3600)
    (free : ∀ a ∈ s.leases, ∀ i ∈ a.ids, i ∈ ids → a.expires ≤ now) :
    ∃ t a, claim s now ttl owner ids since = .ok (t, a) ∧ a.token = s.generation + 1 := by
  have hn : blocker s now ids = none := by
    apply List.find?_eq_none.mpr
    intro a ha h
    obtain ⟨hs, ht⟩ := List.mem_filter.mp ha
    obtain ⟨i, hi, hid⟩ := List.any_eq_true.mp h
    exact Nat.not_lt_of_le (free a hs i hi (List.contains_iff_mem.mp hid)) (of_decide_eq_true ht)
  unfold claim
  rw [ite_eq_right (by omega), ite_eq_right (by simp [valid]), hn]
  exact ⟨_, _, rfl, rfl⟩

theorem parse_canonical {raw : String} (h : parse raw = .ok s) : encode s = raw := by
  unfold parse at h
  split at h
  · split at h
    · cases h; assumption
    · contradiction
  · contradiction

end Mochi.Coord.Claims
