import Mochi.Decl.IfaceStore

/-!
# Slice 3: the interface stale flag through the landing engine

`StaleI` is the spec-level flag: a landed change the reader did not see wrote an
interface pair it read. `staleI_iff` is the refinement — the engine's own
path-level check, run on footprint keys built from slice 2's encoding, computes
exactly that. It follows `Impl.Agent.fpStale_iff`, with `ifKey` where that has
`atomKey`.

**Brute force first**, as the project asks: `tools/decl_iface_check.py`, 160,000
random worlds over two files with deliberately shared declaration names, checks
the encoding claim, early cutoff (a writer that changed no interface writes no
key at all) and the old-reads claim, against three mutants that must fail —
dropping the hash from the key, dropping the file, and recording only the new
interface rather than both sides. All three do. One of those mutants was
originally written against the wrong property and never fired; a mutant that
cannot fail is not a test, and it is corrected.

Interface writes are a **parameter**, as `X` is in `Agent.DeclStale`. They are
not derivable from a `Change`: it carries line operations, and turning those into
interface changes needs the extractor. `land` has the before and after trees in
hand and records them; this file says what the engine does with the record.

**Scope.** This covers the interface arm on its own: every read of a landing is
recorded per declaration. The mixed case — some reads per declaration and some
still per path — is `Decl.staleS_iff`'s shape and needs its key-separation
lemmas; `IfaceStore.readKeysI_plain` and `pathKey_ne_ifKey` below are the pieces,
and the combination is the next slice.
-/

namespace Mochi.Decl.FlagsI

open Mochi.Impl Mochi.Impl.Agent Mochi.Decl Mochi.Decl.IfaceStore

/-- The interface pairs a change wrote, as recorded by `land`. -/
abbrev IWrote := Change Impl.R → List IfRead

/-- Names have no empty component, so `ifKey` is injective (`ifKey_inj`). Lean
name components are never empty; this records the dependence rather than
assuming it. -/
def NamesOK (l : List IfRead) : Prop := ∀ r ∈ l, "" ∉ r.name

/-- **The stale flag at interface granularity.** -/
def StaleI (W : IWrote) (S : List (Change Impl.R)) (M : List ChangeId)
    (c : Change Impl.R) (D : List IfRead) : Prop :=
  ∃ c' ∈ (⟨S, M⟩ : Mochi.Repo Impl.R).landed, ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧
    ∃ r ∈ D, r ∈ W c'

/-- A change as a footprint change: it writes a key per interface pair it
changed, and reads a key per pair it read. -/
def fpChangeI (W : IWrote) (D : List IfRead) (c : Change Impl.R) : Change fpReg :=
  ⟨c.id, c.deps, (W c).map fun r => (⟨ifKey r, ()⟩ : Edit fpReg), D.map ifKey, c.info⟩

/-- The footprint store: every change writes its keys; only `c` reads. -/
def fpStoreI (W : IWrote) (S : List (Change Impl.R)) (c : Change Impl.R)
    (D : List IfRead) : List (Change fpReg) :=
  S.map fun d => fpChangeI W (if d.id = c.id then D else []) d

theorem fpChangeI_writes (W : IWrote) (D : List IfRead) (c : Change Impl.R) :
    (fpChangeI W D c).writes = (W c).map ifKey := by
  simp [fpChangeI, Change.writes, List.map_map, Function.comp_def]

/-- A path key is never an interface key: the tags differ, so a path read can
never be met by an interface write. One of the two pieces the mixed case needs. -/
theorem pathKey_ne_ifKey (p : Path) (r : IfRead) : Decl.pathKey p ≠ ifKey r := by
  intro h
  simp only [Decl.pathKey, ifKey, List.cons.injEq] at h
  exact absurd h.1 (by decide)

/-- **The engine's stale flag on stored interface reads is `StaleI`.** -/
theorem staleI_iff {W : IWrote} {S : List (Change Impl.R)} {M : List ChangeId}
    {c : Change Impl.R} {D : List IfRead}
    (hD : NamesOK D) (hW : ∀ d ∈ S, NamesOK (W d)) :
    Stale (⟨fpStoreI W S c D, M⟩ : Mochi.Repo fpReg) (fpChangeI W D c) ↔ StaleI W S M c D := by
  have hid : ∀ d : Change Impl.R,
      (fpChangeI W (if d.id = c.id then D else []) d).id = d.id := fun _ => rfl
  have hdp : ∀ d : Change Impl.R,
      (fpChangeI W (if d.id = c.id then D else []) d).deps = d.deps := fun _ => rfl
  unfold Stale StaleI fpStoreI
  constructor
  · rintro ⟨c', hc', hnp, hne, k, hk, hw⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨d, Store.mem_landed.2 ⟨hd, hcm⟩, fun h => hnp ((inPast_fp hid hdp).2 h), hne, ?_⟩
    simp only [fpChangeI, List.mem_map] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    rw [fpChangeI_writes, List.mem_map] at hw
    obtain ⟨r', hr', hrk⟩ := hw
    exact ⟨r, hr, (ifKey_inj (hW d hd r' hr') (hD r hr) hrk) ▸ hr'⟩
  · rintro ⟨d, hd, hnp, hne, r, hr, hrw⟩
    obtain ⟨hds, hdm⟩ := Store.mem_landed.1 hd
    refine ⟨_, Store.mem_landed.2 ⟨List.mem_map_of_mem hds, hdm⟩,
      fun h => hnp ((inPast_fp hid hdp).1 h), hne, ifKey r,
      by simp only [fpChangeI, List.mem_map]; exact ⟨r, hr, rfl⟩, ?_⟩
    rw [fpChangeI_writes]; exact List.mem_map_of_mem hrw

/-- **Early cutoff, through the engine.** A landing that changed no interface
writes no key, so no reader is flagged through it — whatever it did to proof
bodies. This is the whole point of recording *changed* interfaces rather than
touched declarations, and it is what `tools/decl_iface_check.py`'s `cutoff`
claim exercises. -/
theorem no_flag_of_no_iface_write {W : IWrote} {S : List (Change Impl.R)}
    {M : List ChangeId} {c c' : Change Impl.R} {D : List IfRead} (h : W c' = []) :
    ¬ (c' ∈ (⟨S, M⟩ : Mochi.Repo Impl.R).landed ∧ ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧
        ∃ r ∈ D, r ∈ W c') := by
  rintro ⟨-, -, -, r, -, hrw⟩
  rw [h] at hrw
  exact absurd hrw (by simp)

/-! ## Slice 3b: the mixed case

Some reads recorded per declaration, the rest still per path — which is what a
real landing looks like during migration, and for every non-Lean file forever.
The two key families must not alias, and they do not: a path key is tagged `"p"`
(`Decl.pathKey`), an operation key is tagged `"d"`, `"i"`, `"u"` or `"v"`
(`Decl.opKeys`), and an interface key is tagged `"i"` at the head of a path whose
second component is a hash rather than a line number. `pathKey_ne_ifKey` and
`pathKey_mem_wKeys_iff` below are what the mixed refinement rests on. -/

/-- The keys a change writes in the mixed footprint: its path and line-operation
keys, and one key per interface pair it changed. -/
def wKeysIM (W : IWrote) (c : Change Impl.R) : List Path :=
  Decl.wKeys c ++ (W c).map ifKey

/-- The keys a change reads: its paths outside the covered set, and one key per
interface pair it read. -/
def rKeysIM (L : List Path) (D : List IfRead) (c : Change Impl.R) : List Path :=
  (c.reads.filter fun p => decide (p ∉ L)).map Decl.pathKey ++ D.map ifKey

def fpChangeIM (W : IWrote) (L : List Path) (D : List IfRead) (c : Change Impl.R) :
    Change fpReg :=
  ⟨c.id, c.deps, (wKeysIM W c).map fun k => (⟨k, ()⟩ : Edit fpReg), rKeysIM L D c, c.info⟩

def fpStoreIM (W : IWrote) (S : List (Change Impl.R)) (c : Change Impl.R)
    (L : List Path) (D : List IfRead) : List (Change fpReg) :=
  S.map fun d =>
    fpChangeIM W (if d.id = c.id then L else []) (if d.id = c.id then D else []) d

theorem fpChangeIM_writes (W : IWrote) (L : List Path) (D : List IfRead) (c : Change Impl.R) :
    (fpChangeIM W L D c).writes = wKeysIM W c := by
  simp [fpChangeIM, Change.writes, List.map_map, Function.comp_def]

/-- **A path key is in a change's write keys exactly when it writes that path.**
The other direction of the key separation: an operation key is never a path key,
because `Decl.opKeys` only ever produces `"d"`, `"i"`, `"u"` and `"v"` tags. -/
theorem pathKey_mem_wKeys_iff {c : Change Impl.R} {p : Path} :
    Decl.pathKey p ∈ Decl.wKeys c ↔ p ∈ c.writes := by
  constructor
  · intro h
    simp only [Decl.wKeys, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨q, hq, hpk⟩ := List.mem_map.1 h
      have hqp : q = p := by simpa [Decl.pathKey, List.cons.injEq] using hpk
      exact hqp ▸ hq
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
      obtain ⟨o, _, ho⟩ := List.mem_flatMap.1 hk
      obtain ⟨tg, x, heq, hne, _⟩ := Decl.mem_opKeys ho
      exact absurd heq (Decl.pathKey_ne_tagKey hne)
  · intro h
    exact List.mem_append_left _ (List.mem_map_of_mem h)

/-- **The mixed stale flag.** -/
def StaleIM (W : IWrote) (S : List (Change Impl.R)) (M : List ChangeId)
    (c : Change Impl.R) (L : List Path) (D : List IfRead) : Prop :=
  ∃ c' ∈ (⟨S, M⟩ : Mochi.Repo Impl.R).landed, ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧
    ((∃ p ∈ c.reads, p ∉ L ∧ p ∈ c'.writes) ∨ ∃ r ∈ D, r ∈ W c')

/-- **The engine's flag on a mixed footprint is `StaleIM`.** Slice 3 for the case
a migrating repository is actually in: some reads per declaration, the rest per
path. -/
theorem staleIM_iff {W : IWrote} {S : List (Change Impl.R)} {M : List ChangeId}
    {c : Change Impl.R} {L : List Path} {D : List IfRead}
    (hD : NamesOK D) (hW : ∀ d ∈ S, NamesOK (W d)) :
    Stale (⟨fpStoreIM W S c L D, M⟩ : Mochi.Repo fpReg) (fpChangeIM W L D c) ↔
      StaleIM W S M c L D := by
  have hid : ∀ d : Change Impl.R,
      (fpChangeIM W (if d.id = c.id then L else []) (if d.id = c.id then D else []) d).id
        = d.id := fun _ => rfl
  have hdp : ∀ d : Change Impl.R,
      (fpChangeIM W (if d.id = c.id then L else []) (if d.id = c.id then D else []) d).deps
        = d.deps := fun _ => rfl
  unfold Stale StaleIM fpStoreIM
  constructor
  · rintro ⟨c', hc', hnp, hne, k, hk, hw⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨d, Store.mem_landed.2 ⟨hd, hcm⟩, fun h => hnp ((inPast_fp hid hdp).2 h), hne, ?_⟩
    rw [fpChangeIM_writes] at hw
    simp only [fpChangeIM, rKeysIM, List.mem_append, List.mem_map] at hk
    simp only [wKeysIM, List.mem_append] at hw
    rcases hk with ⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩
    · refine Or.inl ⟨p, (List.mem_filter.1 hp).1, by simpa using (List.mem_filter.1 hp).2, ?_⟩
      rcases hw with h | h
      · exact pathKey_mem_wKeys_iff.1 h
      · obtain ⟨r, _, hrk⟩ := List.mem_map.1 h
        exact absurd hrk.symm (pathKey_ne_ifKey p r)
    · refine Or.inr ⟨r, hr, ?_⟩
      rcases hw with h | h
      · -- an interface key is neither a path key nor an operation key
        simp only [Decl.wKeys, List.mem_append] at h
        rcases h with h1 | h1
        · obtain ⟨q, _, hq⟩ := List.mem_map.1 h1
          exact absurd hq (pathKey_ne_ifKey q r)
        · obtain ⟨kk, _, hk2⟩ := List.mem_flatMap.1 h1
          obtain ⟨o, _, ho⟩ := List.mem_flatMap.1 hk2
          exact absurd ho (ifKey_not_mem_opKeys r kk o)
      · obtain ⟨r', hr', hrk⟩ := List.mem_map.1 h
        exact (ifKey_inj (hW d hd r' hr') (hD r hr) hrk) ▸ hr'
  · rintro ⟨d, hd, hnp, hne, hcase⟩
    obtain ⟨hds, hdm⟩ := Store.mem_landed.1 hd
    refine ⟨_, Store.mem_landed.2 ⟨List.mem_map_of_mem hds, hdm⟩,
      fun h => hnp ((inPast_fp hid hdp).1 h), hne, ?_⟩
    rcases hcase with ⟨p, hp, hnL, hpw⟩ | ⟨r, hr, hrw⟩
    · refine ⟨Decl.pathKey p, ?_, ?_⟩
      · simp only [fpChangeIM, rKeysIM, List.mem_append]
        exact Or.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨hp, by simpa using hnL⟩))
      · rw [fpChangeIM_writes]
        exact List.mem_append_left _ (pathKey_mem_wKeys_iff.2 hpw)
    · refine ⟨ifKey r, ?_, ?_⟩
      · simp only [fpChangeIM, rKeysIM, List.mem_append]
        exact Or.inr (List.mem_map_of_mem hr)
      · rw [fpChangeIM_writes]
        exact List.mem_append_right _ (List.mem_map_of_mem hrw)

#print axioms staleI_iff
#print axioms no_flag_of_no_iface_write
#print axioms pathKey_ne_ifKey
#print axioms pathKey_mem_wKeys_iff
#print axioms staleIM_iff

end Mochi.Decl.FlagsI
