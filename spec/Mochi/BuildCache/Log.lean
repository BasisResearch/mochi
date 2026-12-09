import Mochi.BuildCache.Proof

/-!
# The build cache is a function of the log (C15a)

The server fills its build cache after landings: in a checkout of a change's tree it
builds, then `put`s (`docs/build-cache.md`, "Closing C15a"). Starting from an empty cache,
filling from the trees `ts` of the changes it ran on, in landing order, gives
`cacheOf build ts`: derived data, a function of those trees and so of the log.

Lake is a parameter, `build : WS → List Step`: what building a tree records. It is
trusted to record, for each step, inputs that are the tree's own (`Faithful`; Lake's
trace hashing, `docs/TCB.md`).

- `cacheOf_sound`: from any workspace, `get` uses an entry only when its inputs are the
  workspace's. Every index is sound (`plan_sound`); this needs no hypothesis.
- `cacheOf_complete`: for **every** tree the cache was filled from, a fresh workspace of
  that tree finds every record its build produced valid, so `get` places it and Lake
  rebuilds nothing. Records are only ever appended, so a later landing never takes an
  earlier change's records away. Assumes no key collision (keys are SHA-256 of inputs).
- `cacheOf_snoc`: one fill after a landing is `cacheOf` with that tree appended, so filling
  per landing or catching up on several gives the same cache.

Brute-forced first: `tools/build_cache_check.py --log` (and a build that misrecords an
input breaks completeness, so the hypothesis is needed). Eviction (`build-cache gc`) keeps
soundness and drops completeness for what it evicts.
-/

namespace Mochi.BuildCache

/-- The cache filled from `ts`, oldest first, starting empty. -/
def cacheOf (build : WS → List Step) (ts : List WS) : Index :=
  ts.foldl (fun c t => c ++ putAppend c (build t)) []

/-- Lake records, for each step, inputs the tree has. -/
def Faithful (build : WS → List Step) (ts : List WS) : Prop :=
  ∀ t ∈ ts, ∀ u ∈ build t, ∀ p h, (p, h) ∈ u.ins → t p = some h

/-- Induction from the end of a list (core has no `List.reverseRecOn`). -/
theorem snocInd {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem cacheOf_nil (build : WS → List Step) : cacheOf build [] = [] := rfl

theorem cacheOf_snoc (build : WS → List Step) (ts : List WS) (t : WS) :
    cacheOf build (ts ++ [t]) = cacheOf build ts ++ putAppend (cacheOf build ts) (build t) := by
  simp [cacheOf, List.foldl_append]

theorem find_append_some {idx more : Index} {k : String} {e : Entry} (h : find idx k = some e) :
    find (idx ++ more) k = some e := by
  unfold find at *
  rw [List.find?_append]
  cases hf : idx.find? (·.1 == k) with
  | none => simp [hf] at h
  | some r => simpa [hf] using h

/-- Appending records keeps every valid key valid. -/
theorem valid_append {idx more : Index} {ws : WS} {k : String} (h : Valid idx ws k) :
    Valid (idx ++ more) ws k := by
  induction h with
  | mk hf hins _ ih => exact .mk (find_append_some hf) hins ih

theorem cacheOf_ordered (build : WS → List Step) (ts : List WS) : Ordered (cacheOf build ts) := by
  induction ts using snocInd with
  | nil => intro pre k e post h; rw [cacheOf_nil] at h; cases pre <;> simp at h
  | snoc ts t ih => rw [cacheOf_snoc]; exact put_ordered ih

/-- Every record of the cache is one some tree's build produced. -/
theorem cacheOf_sub (build : WS → List Step) (ts : List WS) :
    ∀ r ∈ cacheOf build ts, ∃ t ∈ ts, r ∈ putAll (build t) := by
  induction ts using snocInd with
  | nil => simp [cacheOf_nil]
  | snoc ts t ih =>
    intro r hr
    rw [cacheOf_snoc, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨t', ht', hr'⟩ := ih r hr
      exact ⟨t', List.mem_append_left _ ht', hr'⟩
    · exact ⟨t, by simp, putAppend_sub r hr⟩

theorem noCollision_sub {l l' : Index} (h : NoCollision l) (hs : ∀ r ∈ l', r ∈ l) :
    NoCollision l' := fun r hr r' hr' => h r (hs r hr) r' (hs r' hr')

/-- **Sound, always.** Every file `get` plans from the cache is an output of an entry whose
inputs, transitively, are the workspace's. -/
theorem cacheOf_sound (build : WS → List Step) (ts : List WS) (ws : WS) :
    ∀ o ∈ (plan ws (cacheOf build ts)).2,
      ∃ k e, find (cacheOf build ts) k = some e ∧ Valid (cacheOf build ts) ws k ∧ o ∈ e.outs :=
  (plan_sound ws _).2.1

theorem cacheOf_valid (build : WS → List Step) (ts : List WS) (hf : Faithful build ts)
    (hcol : NoCollision (ts.flatMap fun t => putAll (build t))) :
    ∀ t ∈ ts, ∀ r ∈ putAll (build t), Valid (cacheOf build ts) t r.1 := by
  induction ts using snocInd with
  | nil => simp
  | snoc ts w ih =>
    have hf' : Faithful build ts := fun t ht => hf t (List.mem_append_left _ ht)
    have hcol' : NoCollision (ts.flatMap fun t => putAll (build t)) :=
      noCollision_sub hcol fun r hr => by
        simp only [List.mem_flatMap] at hr ⊢
        obtain ⟨t, ht, hr⟩ := hr
        exact ⟨t, List.mem_append_left _ ht, hr⟩
    intro t ht r hr
    rw [cacheOf_snoc]
    rcases List.mem_append.mp ht with ht | ht
    · exact valid_append (ih hf' hcol' t ht r hr)
    · simp only [List.mem_singleton] at ht
      subst ht
      refine put_valid (hf t (by simp)) ?_ r hr
      refine noCollision_sub hcol fun r' hr' => ?_
      simp only [List.mem_flatMap]
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨t', ht', hr''⟩ := cacheOf_sub build ts r' hr'
        exact ⟨t', List.mem_append_left _ ht', hr''⟩
      · exact ⟨t, by simp, hr'⟩

/-- **Complete, for every tree filled from.** A fresh workspace of any tree in `ts` finds
every record that tree's build produced in `get`'s good set: nothing of it is rebuilt. -/
theorem cacheOf_complete (build : WS → List Step) (ts : List WS) (hf : Faithful build ts)
    (hcol : NoCollision (ts.flatMap fun t => putAll (build t))) :
    ∀ t ∈ ts, ∀ r ∈ putAll (build t), (plan t (cacheOf build ts)).1.contains r.1 = true :=
  fun t ht r hr =>
    (plan_good_iff (cacheOf_ordered build ts) r.1).mpr (cacheOf_valid build ts hf hcol t ht r hr)

end Mochi.BuildCache
