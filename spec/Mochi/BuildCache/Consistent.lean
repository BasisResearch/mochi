import Mochi.BuildCache.Proof

/-!
# C15a-R1: `put` adds only records consistent with what the cache already serves

A module's outputs are not a function of its inputs: Lean stores a module's messages
(linter warnings) with its absolute source path, so a module with a warning built in
two checkouts gives two `.olean` files. The index keeps the first record of a key, so
when a build that did not start from the cache's outputs is put, its dependents record
that they were built against outputs the cache does not serve. A fresh workspace then
gets the cache's dependency and the build's dependent, Lake's trace check sees the
mismatch and rebuilds, and the bad record shadows good ones until the source changes.

`putAppendC` is `putAppend` without such records. A build step is *divergent* when the
cache already has its key with other outputs that Lake hashes (`lakeArt`: all but the
`.trace` and `.setup.json` files, which name directories and which Lake does not
compare); a divergent step and every step built on one are left out (`keptC`).

* `putAppendC_consistent`: every dependency of a record `putAppendC` adds is served by
  the index after the put with exactly the outputs this build used for it.
* `putAppendC_ordered`, `putAppendC_sub`: the index stays ordered, and the records are
  some of `putAppend`'s (so `put_valid`'s soundness carries over).
* `putAppendC_eq`: a build that started from the cache (no divergent step) adds exactly
  what `putAppend` adds: nothing is lost for good.

Brute force first: `tools/build_cache_consistent_check.py` (the old `putAppend` fails).
-/

namespace Mochi.BuildCache

/-- Outputs Lake compares across builds: not traces or setup files (they name paths). -/
def lakeArt (p : String) : Bool := !(p.endsWith ".trace" || p.endsWith ".setup.json")

def arts (o : List (String × String)) : List (String × String) := o.filter (lakeArt ·.1)

/-- The same compared outputs (as sets). -/
def sameArts (a b : List (String × String)) : Bool :=
  (arts a).all (arts b).contains && (arts b).all (arts a).contains

theorem sameArts_refl (a : List (String × String)) : sameArts a a = true := by
  simp [sameArts]

/-- The cache already has this key with other outputs. -/
def divergent (old : Index) (r : String × Entry) : Bool :=
  match find old r.1 with
  | some e0 => !sameArts e0.outs r.2.outs
  | none => false

/-- One step of `keptC`: the bad keys so far, and the records kept. -/
def keepStep (old : Index) (s : List String × Index) (r : String × Entry) : List String × Index :=
  if divergent old r || r.2.deps.any s.1.contains then (r.1 :: s.1, s.2) else (s.1, s.2 ++ [r])

/-- The records that are not divergent and do not build on a left-out record. -/
def keptC (old : Index) (rs : Index) : Index := (rs.foldl (keepStep old) ([], [])).2

/-- What the consistent `put` appends. -/
def putAppendC (old : Index) (us : List Step) : Index :=
  (keptC old (putAll us)).filter fun r => !(keys old).contains r.1

/-! ## The invariant of `keepStep` -/

structure KInv (old : Index) (l : Index) (s : List String × Index) : Prop where
  cover : ∀ k ∈ keys l, k ∈ s.1 ∨ k ∈ keys s.2
  sub : ∀ r ∈ s.2, r ∈ l
  ok : ∀ r ∈ s.2, divergent old r = false
  deps : DepsEarlier s.2

theorem keys_append (a b : Index) : keys (a ++ b) = keys a ++ keys b := by simp [keys]

theorem kinv_snoc {old l : Index} {s : List String × Index} {x : String × Entry}
    (h : KInv old l s) (hx : ∀ d ∈ x.2.deps, d ∈ keys l) :
    KInv old (l ++ [x]) (keepStep old s x) := by
  obtain ⟨k, e⟩ := x
  unfold keepStep
  split
  · refine ⟨?_, fun r hr => List.mem_append_left _ (h.sub r hr), h.ok, h.deps⟩
    intro q hq
    rw [keys_append] at hq
    simp only [keys, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl
    · rcases h.cover q hq with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h1
    · exact Or.inl (List.mem_cons_self ..)
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at hc
    obtain ⟨hdv, hdp⟩ := hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [keys_append] at hq
      simp only [keys, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with hq | rfl
      · rcases h.cover q hq with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by rw [keys_append]; exact List.mem_append_left _ h1)
      · exact Or.inr (by rw [keys_append]; simp [keys])
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (h.sub r hr)
      · simp at hr; subst hr; simp
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h.ok r hr
      · simp at hr; subst hr; exact hdv
    · refine .snoc h.deps ?_
      intro d hd
      rcases h.cover d (hx d hd) with h1 | h1
      · have := hdp d hd; simp [h1] at this
      · exact h1

theorem kinv_keptC (old : Index) : ∀ {l : Index}, DepsEarlier l →
    KInv old l (l.foldl (keepStep old) ([], [])) := by
  intro l hl
  induction hl with
  | nil => exact ⟨by simp [keys], by simp, by simp, .nil⟩
  | @snoc out k e _ hdeps ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact kinv_snoc ih hdeps

/-! ## The statements -/

theorem putAppendC_sub {old : Index} {us : List Step} :
    ∀ r ∈ putAppendC old us, r ∈ putAppend old us := by
  intro r hr
  unfold putAppendC at hr
  rw [List.mem_filter] at hr
  rw [putAppend_eq, List.mem_filter]
  exact ⟨(kinv_keptC old (putAll_inv (fun _ => True) us (by simp)).1).sub r hr.1, hr.2⟩

/-- `putAppendC` keeps an ordered index ordered. -/
theorem putAppendC_ordered {old : Index} {us : List Step} (hord : Ordered old) :
    Ordered (old ++ putAppendC old us) := by
  have hk := kinv_keptC old (putAll_inv (fun _ => True) us (by simp)).1
  exact (put_ordered_go _ (fun r => by simp) hord hk.deps).1

theorem find_of_nodup : ∀ {l : Index} {k : String} {e : Entry}, (keys l).Nodup →
    (k, e) ∈ l → find l k = some e := by
  intro l
  induction l with
  | nil => intro _ _ _ h; simp at h
  | cons x l ih =>
    intro k e hn h
    obtain ⟨k', e'⟩ := x
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with h0 | h0
    · cases h0; exact find_cons_self _ _ _
    · have hk : k ≠ k' := fun hkk => hn.1 (by subst hkk; exact List.mem_map.mpr ⟨(k, e), h0, rfl⟩)
      have ih' := ih hn.2 h0
      unfold find at ih' ⊢
      rw [List.find?_cons, show ((k', e').1 == k) = false from by simpa using Ne.symm hk]
      exact ih'

theorem nodup_keys_sub {l l' : Index} (hs : l.Sublist l') (h : (keys l').Nodup) : (keys l).Nodup :=
  (hs.map _).nodup h

theorem keptC_sublist (old : Index) : ∀ (l : Index) (s : List String × Index),
    ∃ t, (l.foldl (keepStep old) s).2 = s.2 ++ t ∧ t.Sublist l := by
  intro l
  induction l with
  | nil => intro s; exact ⟨[], by simp, by simp⟩
  | cons x l ih =>
    intro s
    rw [List.foldl_cons]
    by_cases hc : (divergent old x || x.2.deps.any s.1.contains) = true
    · rw [show keepStep old s x = (x.1 :: s.1, s.2) by simp [keepStep, hc]]
      obtain ⟨t, h1, h2⟩ := ih (x.1 :: s.1, s.2)
      exact ⟨t, h1, h2.cons x⟩
    · rw [show keepStep old s x = (s.1, s.2 ++ [x]) by simp [keepStep, hc]]
      obtain ⟨t, h1, h2⟩ := ih (s.1, s.2 ++ [x])
      exact ⟨x :: t, by rw [h1]; simp, h2.cons_cons x⟩

/-- **Consistency.** Every dependency `d` of a record `putAppendC` adds is served, by the
index after the put, with the outputs this build made for `d` (Lake's compared ones):
a fresh workspace that gets both rebuilds neither. (Within one build, keys are distinct.) -/
theorem putAppendC_consistent {old : Index} {us : List Step}
    (hnd : (keys (putAll us)).Nodup) {r : String × Entry} (hr : r ∈ putAppendC old us)
    {d : String} (hd : d ∈ r.2.deps) {e : Entry} (hde : (d, e) ∈ putAll us) :
    ∃ e0, find (old ++ putAppendC old us) d = some e0 ∧ sameArts e0.outs e.outs = true := by
  have hk := kinv_keptC old (putAll_inv (fun _ => True) us (by simp)).1
  obtain ⟨t, ht, hts⟩ := keptC_sublist old (putAll us) ([], [])
  simp only [List.nil_append] at ht
  have hsubl : (keptC old (putAll us)).Sublist (putAll us) := by unfold keptC; rw [ht]; exact hts
  have hndk : (keys (keptC old (putAll us))).Nodup := nodup_keys_sub hsubl hnd
  unfold putAppendC at hr
  have hrk := (List.mem_filter.mp hr).1
  -- d is a key of a kept record, which is (d, e)
  have hdk : d ∈ keys (keptC old (putAll us)) := by
    obtain ⟨out, hd2⟩ : ∃ x, x = (keptC old (putAll us)) := ⟨_, rfl⟩
    have hde' := hk.deps
    -- deps of a kept record are keys of kept records
    have : ∀ {o : Index}, DepsEarlier o → ∀ r ∈ o, ∀ d ∈ r.2.deps, d ∈ keys o := by
      intro o ho
      induction ho with
      | nil => simp
      | @snoc o k e' _ hdeps ih =>
        intro r hr d hd
        rw [keys_append]
        rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ (ih r hr d hd)
        · simp at hr; subst hr; exact List.mem_append_left _ (hdeps d hd)
    exact this hde' r hrk d hd
  obtain ⟨⟨d', e'⟩, he'k, hd'⟩ := List.mem_map.mp hdk
  simp only at hd'; subst hd'
  have he'p : (d', e') ∈ putAll us := hk.sub _ he'k
  have hee : e' = e := by
    have h1 := find_of_nodup hnd he'p
    have h2 := find_of_nodup hnd hde
    rw [h1] at h2; exact Option.some.inj h2
  subst hee
  have hdiv := hk.ok _ he'k
  cases hf : find old d' with
  | some e0 =>
    refine ⟨e0, ?_, ?_⟩
    · unfold find at hf ⊢; rw [List.find?_append]
      cases h2 : old.find? (·.1 == d') <;> simp_all
    · simp only [divergent, hf] at hdiv; simpa using hdiv
  | none =>
    refine ⟨e', ?_, sameArts_refl _⟩
    have hno : d' ∉ keys old := fun hm => by
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
      unfold find at hf
      cases h2 : old.find? (·.1 == d') with
      | none => have := List.find?_eq_none.mp h2 x hx; simp [hx1] at this
      | some y => rw [h2] at hf; cases hf
    rw [find_append_of_not_mem hno]
    refine find_of_nodup (nodup_keys_sub (List.filter_sublist) hndk) ?_
    exact List.mem_filter.mpr ⟨he'k, by simpa using hno⟩

/-- **Progress.** A build with no divergent step (one that started from the cache's
outputs, or whose modules have no path in their outputs) adds what `putAppend` adds. -/
theorem putAppendC_eq {old : Index} {us : List Step}
    (h : ∀ r ∈ putAll us, divergent old r = false) : putAppendC old us = putAppend old us := by
  have : ∀ (l : Index) (bad : List String) (kept : Index), (∀ r ∈ l, divergent old r = false) →
      bad = [] → (l.foldl (keepStep old) (bad, kept)) = ([], kept ++ l) := by
    intro l
    induction l with
    | nil => intro _ _ _ hb; simp [hb]
    | cons x l ih =>
      intro bad kept hl hb
      subst hb
      rw [List.foldl_cons]
      have hx := hl x (List.mem_cons_self ..)
      have : keepStep old ([], kept) x = ([], kept ++ [x]) := by simp [keepStep, hx]
      rw [this, ih [] (kept ++ [x]) (fun r hr => hl r (List.mem_cons_of_mem _ hr)) rfl]
      simp
  unfold putAppendC keptC
  rw [this _ [] [] h rfl, putAppend_eq]
  simp

/-! ## Checks -/

private def e1 (o : String) : Entry := ⟨[("A.lean", "h")], [], [("lib/lean/A.olean", o), ("lib/lean/A.trace", "t1")]⟩
private def e2 (ad : String) : Entry := ⟨[("B.lean", "h")], [ad], [("lib/lean/B.olean", "b")]⟩
-- the cache serves A with olean "x"; a build from elsewhere made A with olean "y" and B on it
#guard putAppendC [("ka", e1 "x")] [] == []
#guard divergent [("ka", e1 "x")] ("ka", e1 "y") == true
-- a different trace alone is not divergence
#guard divergent [("ka", e1 "x")] ("ka", ⟨(e1 "x").ins, [], [("lib/lean/A.olean", "x"), ("lib/lean/A.trace", "t2")]⟩) == false
#guard (keptC [("ka", e1 "x")] [("ka", e1 "y"), ("kb", e2 "ka")]).length == 0
#guard (keptC [("ka", e1 "x")] [("ka", e1 "x"), ("kb", e2 "ka")]).length == 2
#guard (keptC [] [("ka", e1 "y"), ("kb", e2 "ka")]).length == 2

end Mochi.BuildCache
