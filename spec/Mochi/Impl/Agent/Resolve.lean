import Mochi.Impl.Agent.ResolveReads

/-!
# Resolving a stale landing: sound, and always possible

`mochi conflicts` lists a stale landing `L<c>` as open until a landed change
`r` saw `c` and every change `c` had not seen, and read again each file `c`
was flagged on (`resolvedBy`).

**The bug this fixes (E1 pilot, arm C).** A stale flag names file *keys*. A
resolve re-creates a conflicted file under a new key (`snapshot` does this
with any conflicted file), so a landing flagged on the old key, by a resolver
that had not seen it, could never be resolved: no later change can read a
key that is no longer live. In the pilot this left `L5` and `L7` open after
`main` was correct, and three agents spent about 2.3M tokens on them.

The rule is now `Reread`: the flagged key itself, or, when that key is no
longer a live file on `main`, a checked observation at its last path. This includes a replacement
that has since retired and a recorded absence at the path the flag shows (`showKey_keyPath`).

* `rereadB_iff`: the check is `Reread`.
* `resolvedBy_sound`: a resolving change is landed, saw `c` and every
  witness, and read again every flagged key.
* `resolvedBy_complete`: if any landed change does that, the landing is
  resolved (it is the first such change in store order).
* `reread_self`, `reread_dead`: reading the flagged file, or (if it was
  re-created) the file at the path the flag shows, is a re-read.
* `showKey_keyPath`: the flag shows exactly that path.
-/

namespace Mochi.Impl.Agent

open Mochi.Forge Mochi.Impl.Cli

theorem rereadB_iff (src : Repo.Src) (reads : List Path) (k : Path) :
    rereadB src reads k = true ↔ Reread src reads k := by
  unfold rereadB Reread
  constructor
  · intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨hl, h⟩
    · exact .inl h
    · refine .inr ⟨hl, ?_⟩
      cases hp : keyPath src k with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
        exact ⟨p, q, rfl, hq, beq_iff_eq.mp h⟩
  · intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
    rcases h with h | ⟨hl, p, q, hp, hq, hpq⟩
    · exact .inl h
    · refine .inr ⟨hl, ?_⟩
      rw [hp]
      exact List.any_eq_true.2 ⟨q, hq, beq_iff_eq.mpr hpq⟩

/-- What a resolving change `r` of landing `c` with witnesses `wit` satisfies. -/
def Resolves (src : Repo.Src) (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) (r : Change R) : Prop :=
  r.id ∈ M ∧ reachB (depPairs S) r.id c.id = true ∧
    ∀ x ∈ wit, reachB (depPairs S) r.id x.1 = true ∧ ∀ k ∈ x.2, Reread src r.reads k

theorem resolves_iff (src : Repo.Src) (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (wit : List (ChangeId × List Path)) (r : Change R) :
    (decide (r.id ∈ M) && reachB (depPairs S) r.id c.id &&
      wit.all fun (j, ps) => reachB (depPairs S) r.id j && ps.all (rereadB src r.reads)) = true ↔
    Resolves src S M c wit r := by
  unfold Resolves
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, rereadB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun x hx => h3 x hx⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun x hx => h3 x hx⟩

/-- **Sound.** A change that resolves a stale landing is landed, saw it and
every change it had not seen, and read again every key it was flagged on. -/
theorem resolvedBy_sound {src : Repo.Src} {S : List (Change R)} {M : List ChangeId} {c : Change R}
    {wit : List (ChangeId × List Path)} {i : ChangeId} (h : resolvedBy src S M c wit = some i) :
    ∃ r ∈ S, r.id = i ∧ Resolves src S M c wit r := by
  unfold resolvedBy at h
  have hm := List.mem_of_mem_head? h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
  obtain ⟨hr, hp⟩ := List.mem_filter.1 hr
  exact ⟨r, hr, rfl, (resolves_iff src S M c wit r).1 hp⟩

/-- **Complete.** If some change in the store resolves the landing, it is
listed as resolved: the rule can always be met by reading the flagged files. -/
theorem resolvedBy_complete {src : Repo.Src} {S : List (Change R)} {M : List ChangeId} {c : Change R}
    {wit : List (ChangeId × List Path)} {r : Change R} (hr : r ∈ S) (h : Resolves src S M c wit r) :
    (resolvedBy src S M c wit).isSome = true := by
  unfold resolvedBy
  have : r ∈ S.filter fun r => decide (r.id ∈ M) && reachB (depPairs S) r.id c.id &&
      wit.all fun (j, ps) => reachB (depPairs S) r.id j && ps.all (rereadB src r.reads) :=
    List.mem_filter.2 ⟨hr, (resolves_iff src S M c wit r).2 h⟩
  cases hl : (S.filter fun r => decide (r.id ∈ M) && reachB (depPairs S) r.id c.id &&
      wit.all fun (j, ps) => reachB (depPairs S) r.id j && ps.all (rereadB src r.reads)) with
  | nil => rw [hl] at this; cases this
  | cons x xs => simp

/-- Reading the flagged key itself is a re-read. -/
theorem reread_self (src : Repo.Src) {reads : List Path} {k : Path} (h : k ∈ reads) : Reread src reads k :=
  .inl h

/-- A flagged key that is no longer live on `main` is re-read by reading the
live file now at its last path. -/
theorem reread_dead {src : Repo.Src} {reads : List Path} {k q : Path} {p : List String}
    (hk : liveKey src k = false) (hp : keyPath src k = some p) (hq : q ∈ reads)
    (hlq : liveKey src q = true) (hpq : keyPath src q = some p) : Reread src reads k :=
  .inr ⟨hk, p, q, hp, hq, by
    have h : q.head? ≠ some "@absent" := by
      rintro he
      cases q with
      | nil => cases he
      | cons x xs =>
        have hx : x = "@absent" := Option.some.inj he
        subst x
        simp [liveKey] at hlq
    simp [observedPath, h, hpq]⟩

/-- A live key's path is its path on `main`. -/
theorem keyPath_live {src : Repo.Src} {k : Path} (h : liveKey src k = true) :
    ∃ f p, Api.pathOf src f = some p ∧ keyPath src k = some p := by
  unfold liveKey at h
  split at h
  · rename_i n
    split at h
    · rename_i f hn
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
      refine ⟨f, p, hp, ?_⟩
      unfold keyPath; simp [hn, hp]
    · cases h
  · cases h

/-- The flag shows a key at its `keyPath`: the path to read again. -/
theorem showKey_keyPath {src : Repo.Src} {k : Path} {p : List String} (h : keyPath src k = some p) :
    showKey src k = pathStr p := by
  unfold keyPath at h
  split at h
  · rename_i n
    split at h
    · rename_i f hn
      unfold showKey
      simp only [hn]
      split at h
      · cases h; simp
      · simp [h]
    · cases h
  · cases h

/-- A review reads each flagged path on the resolver's base. The view
must agree with the reported paths. A present file gives its inode, an
absent one gives the snapshot's negative observation. -/
def Reviewed (src : Repo.Src) (reads : List Path) (k : Path) : Prop :=
  ∃ p key, keyPath src k = some p ∧
    (liveKey src k = true → key = some k) ∧
    (∀ q, key = some q → liveKey src q = true ∧ keyPath src q = some p) ∧
    Mochi.Impl.observedKey p key ∈ reads

/-- At a clean base, lookup by name and lookup by live key agree.
The snapshot records a negative observation when lookup returns none. -/
structure ReviewView (src : Repo.Src) where
  lookup : Path → Option Path
  exactKey : ∀ k p, liveKey src k = true → keyPath src k = some p → lookup p = some k
  sound : ∀ p q, lookup p = some q → liveKey src q = true ∧ keyPath src q = some p
  /-- no path has an empty part (`Cli.splitPath`) -/
  named : ∀ k p, keyPath src k = some p → p.head? ≠ some ""
  snapshot : ∀ p, p.head? ≠ some "" → readKeys src.tree [p] = [observedKey p (lookup p)]

/-- Naming a landing supplies a covering read set for every one of its
path-bearing stale keys on a consistent base, including deleted paths.
The resolver may also record arbitrary other reads. -/
theorem flagReads_cover {st : Mochi.Impl.Fast.FState} (view : ReviewView (srcOfF st))
    {ids : List String} {id : String} {c : ChangeId} {k : Path} {reads : List Path}
    (named : id ∈ ids) (landing : landingOfId id = some c) (stale : k ∈ readsOf st c)
    (path : (keyPath (srcOfF st) k).isSome)
    (recorded : ∀ q ∈ readKeys (srcOfF st).tree (flagReadsF st ids), q ∈ reads) :
    Reviewed (srcOfF st) reads k := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp path
  refine ⟨p, view.lookup p, hp, fun hl => view.exactKey k p hl hp, view.sound p, ?_⟩
  apply recorded
  rw [flagReadsF_eq]
  apply readKeys_mono (ns := [p])
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact mem_flagReads named landing stale hp
  · rw [view.snapshot p (view.named k p hp)]
    exact List.mem_singleton.mpr rfl

#print axioms flagReads_cover
/-- A single covered publication closes the whole stale obligation, for
any number of paths, replacements and concurrent writers. -/
theorem reviewed_closes {src : Repo.Src} {S : List (Change R)} {M : List ChangeId}
    {c r : Change R} {wit : List (ChangeId × List Path)}
    (hr : r ∈ S) (hm : r.id ∈ M) (hc : reachB (depPairs S) r.id c.id = true)
    (seen : ∀ x ∈ wit, reachB (depPairs S) r.id x.1 = true)
    (read : ∀ x ∈ wit, ∀ k ∈ x.2, Reviewed src r.reads k) :
    (resolvedBy src S M c wit).isSome = true := by
  apply resolvedBy_complete hr
  refine ⟨hm, hc, fun x hx => ⟨seen x hx, ?_⟩⟩
  intro k hk
  obtain ⟨p, key, hp, same, live, mem⟩ := read x hx k hk
  cases hl : liveKey src k with
  | true =>
    rw [same hl] at mem
    exact reread_self src mem
  | false =>
    cases key with
    | none => exact .inr ⟨hl, p, _, hp, mem, rfl⟩
    | some q => exact reread_dead hl hp mem (live q rfl).1 (live q rfl).2

/-- Preserve a completed review under history extension. The original
landing and its witnesses keep their causal edges. Replacing or removing
the reviewing inode may change liveness, but keeps its last path. -/
theorem resolution_persists {src dst : Repo.Src} {S T : List (Change R)}
    {M N : List ChangeId} {c : Change R} {wit : List (ChangeId × List Path)}
    {i : ChangeId} (done : resolvedBy src S M c wit = some i)
    (kept : ∀ r ∈ S, r ∈ T) (landed : ∀ j ∈ M, j ∈ N)
    (past : ∀ a b, reachB (depPairs S) a b = true → reachB (depPairs T) a b = true)
    (paths : ∀ k p, keyPath src k = some p → keyPath dst k = some p)
    (retired : ∀ x ∈ wit, ∀ k ∈ x.2, liveKey src k = false → liveKey dst k = false) :
    (resolvedBy dst T N c wit).isSome = true := by
  obtain ⟨r, hr, _, hm, hc, cover⟩ := resolvedBy_sound done
  apply resolvedBy_complete (kept r hr)
  refine ⟨landed _ hm, past _ _ hc, fun x hx => ⟨past _ _ (cover x hx).1, ?_⟩⟩
  intro k hk
  rcases (cover x hx).2 k hk with mem | ⟨hl, p, q, hp, hq, evidence⟩
  · exact reread_self dst mem
  · refine .inr ⟨retired x hx k hk hl, p, q, paths _ _ hp, hq, ?_⟩
    unfold observedPath at evidence ⊢
    split at evidence <;> rename_i h
    · simp only [h, ↓reduceIte, evidence]
    · exact (ite_eq_right h).trans (paths _ _ evidence)

#print axioms reviewed_closes
#print axioms resolution_persists

end Mochi.Impl.Agent
