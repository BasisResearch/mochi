import Mochi.BuildCache.Core

/-!
# C15a proofs: a cache entry is used only when its recorded inputs are the workspace's

* `get_sound`: every file `mochi build-cache get` plans to write is an output of a
  `Valid` entry, so (`valid_recorded`) every input recorded for it, transitively, has the
  workspace's hash. Holds for any index text whatsoever.
* `plan_nodup`: no path is written twice.
* `plan_good_iff`: on an `Ordered` index the scan's good set is exactly the valid keys
  (one pass suffices; on any index it is a subset, `plan_good_valid`).
* `put_valid`, `put_ordered`, `put_get`: the records `put` appends from a workspace are
  valid in any workspace that agrees with their inputs, keep the index ordered, and so
  are all found by `get` — provided no two records of the index share a key with
  different contents (no SHA-256 collision among them).

Brute force: `tools/build_cache_check.py`.
-/

namespace Mochi.BuildCache

open Std

/-! ## Lookup -/

theorem find_append_of_not_mem {pre post : Index} {k : String} (h : k ∉ keys pre) :
    find (pre ++ post) k = find post k := by
  unfold find
  rw [List.find?_append]
  have : pre.find? (·.1 == k) = none := by
    rw [List.find?_eq_none]
    intro r hr hk
    exact h (by simp only [keys, List.mem_map]; exact ⟨r, hr, by simpa using hk⟩)
  rw [this]; rfl

theorem find_cons_self (k : String) (e : Entry) (post : Index) :
    find ((k, e) :: post) k = some e := by
  simp [find, List.find?]

theorem find_first {pre post : Index} {k : String} {e : Entry} (h : k ∉ keys pre) :
    find (pre ++ (k, e) :: post) k = some e := by
  rw [find_append_of_not_mem h, find_cons_self]

theorem mem_keys_of_find {idx : Index} {k : String} {e : Entry} (h : find idx k = some e) :
    k ∈ keys idx := by
  unfold find at h
  cases hf : idx.find? (·.1 == k) with
  | none => simp [hf] at h
  | some r =>
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [keys, List.mem_map]
    exact ⟨r, hm, by simpa using hk⟩

theorem find_mem {idx : Index} {k : String} {e : Entry} (h : find idx k = some e) :
    (k, e) ∈ idx := by
  unfold find at h
  cases hf : idx.find? (·.1 == k) with
  | none => simp [hf] at h
  | some r =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have hk : r.1 = k := by simpa using List.find?_some hf
    obtain ⟨a, b⟩ := r
    simp at hk h; subst hk; subst h; exact hm

theorem insOk_iff {ws : WS} {e : Entry} :
    insOk ws e = true ↔ ∀ p h, (p, h) ∈ e.ins → ws p = some h := by
  simp [insOk, List.all_eq_true]

/-! ## Claiming paths -/

theorem claim_spec : ∀ {c c' : HashSet String} {ps : List String}, claim c ps = some c' →
    (∀ p ∈ ps, c.contains p = false) ∧ ps.Nodup ∧
    (∀ q, c'.contains q = true ↔ c.contains q = true ∨ q ∈ ps)
  | c, c', [], h => by
    simp [claim] at h; subst h; simp
  | c, c', p :: ps, h => by
    simp only [claim] at h
    split at h
    · simp at h
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := claim_spec h
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa using hp
        · have := h1 q hq
          rw [HashSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2
      · refine List.nodup_cons.mpr ⟨?_, h2⟩
        intro hm
        have := h1 p hm
        rw [HashSet.contains_insert] at this; simp at this
      · intro q
        rw [h3 q, HashSet.contains_insert]
        simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h) <;> simp_all
        · rintro (h | rfl | h) <;> simp_all

/-! ## Soundness of the scan -/

theorem keys_snoc (pre : Index) (k : String) (e : Entry) (q : String) :
    q ∈ keys (pre ++ [(k, e)]) ↔ q ∈ keys pre ∨ q = k := by
  simp only [keys, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton]

theorem seen_insert {seen : HashSet String} {pre : Index} (k : String) (e : Entry)
    (h : ∀ q, seen.contains q = true ↔ q ∈ keys pre) (q : String) :
    (seen.insert k).contains q = true ↔ q ∈ keys (pre ++ [(k, e)]) := by
  rw [HashSet.contains_insert, Bool.or_eq_true, h q, beq_iff_eq, keys_snoc]
  exact ⟨fun h => h.elim (fun h => Or.inr h.symm) Or.inl, fun h => h.elim Or.inr (fun h => Or.inl h.symm)⟩

theorem seen_same {seen : HashSet String} {pre : Index} {k : String} (e : Entry)
    (h : ∀ q, seen.contains q = true ↔ q ∈ keys pre) (hs : seen.contains k = true) (q : String) :
    seen.contains q = true ↔ q ∈ keys (pre ++ [(k, e)]) := by
  rw [h q, keys_snoc]
  exact ⟨Or.inl, fun h' => h'.elim id (fun h'' => h'' ▸ (h k).mp hs)⟩

/-- What the scan keeps true after reading `pre` of `full`. -/
structure Inv (ws : WS) (full pre : Index) (seen good claimed : HashSet String)
    (pl : List (String × String)) : Prop where
  hseen : ∀ k, seen.contains k = true ↔ k ∈ keys pre
  hgood : ∀ k, good.contains k = true → Valid full ws k
  hplan : ∀ o ∈ pl, ∃ k e, find full k = some e ∧ Valid full ws k ∧ o ∈ e.outs
  hclaimed : ∀ p ∈ pl.map (·.1), claimed.contains p = true
  hnodup : (pl.map (·.1)).Nodup

/-- The scan's result: good keys are valid; planned files are outputs of valid keys;
no path is planned twice. -/
theorem scan_sound (ws : WS) (full : Index) :
    ∀ (rest pre : Index) (seen good claimed : HashSet String) (pl : List (String × String)),
    full = pre ++ rest → Inv ws full pre seen good claimed pl →
    (∀ k, (scan ws rest seen good claimed pl).1.contains k = true → Valid full ws k) ∧
    (∀ o ∈ (scan ws rest seen good claimed pl).2,
      ∃ k e, find full k = some e ∧ Valid full ws k ∧ o ∈ e.outs) ∧
    ((scan ws rest seen good claimed pl).2.map (·.1)).Nodup
  | [], pre, seen, good, claimed, pl, _, inv => by
    simp only [scan]; exact ⟨inv.hgood, inv.hplan, inv.hnodup⟩
  | (k, e) :: rest, pre, seen, good, claimed, pl, hfull, inv => by
    have hfull' : full = (pre ++ [(k, e)]) ++ rest := by simp [hfull]
    have seen' := seen_insert k e inv.hseen
    simp only [scan]
    split
    · -- a later record of a key already read
      refine scan_sound ws full rest (pre ++ [(k, e)]) seen good claimed pl hfull' ?_
      rename_i hs
      exact { inv with hseen := seen_same e inv.hseen hs }
    · rename_i hs
      have hnot : k ∉ keys pre := fun h => hs (by rw [inv.hseen]; exact h)
      have hfind : find full k = some e := by rw [hfull]; exact find_first hnot
      split
      · rename_i hok
        simp only [Bool.and_eq_true, List.all_eq_true] at hok
        have hv : Valid full ws k := .mk hfind (insOk_iff.mp hok.1) (fun d hd => inv.hgood d (hok.2 d hd))
        have good' : ∀ q, (good.insert k).contains q = true → Valid full ws q := by
          intro q hq; rw [HashSet.contains_insert] at hq
          simp only [Bool.or_eq_true, beq_iff_eq] at hq
          rcases hq with rfl | hq
          · exact hv
          · exact inv.hgood q hq
        split
        · rename_i c hc
          obtain ⟨h1, h2, h3⟩ := claim_spec hc
          refine scan_sound ws full rest (pre ++ [(k, e)]) _ _ _ _ hfull' ⟨seen', good', ?_, ?_, ?_⟩
          · intro o ho
            rcases List.mem_append.mp ho with ho | ho
            · exact inv.hplan o ho
            · exact ⟨k, e, hfind, hv, ho⟩
          · intro p hp
            rw [h3]
            simp only [List.map_append, List.mem_append] at hp
            rcases hp with hp | hp
            · exact Or.inl (inv.hclaimed p hp)
            · exact Or.inr hp
          · rw [List.map_append]
            refine List.nodup_append.mpr ⟨inv.hnodup, h2, ?_⟩
            intro a ha b hb hab
            subst hab
            have := h1 a hb
            rw [inv.hclaimed a ha] at this; simp at this
        · exact scan_sound ws full rest (pre ++ [(k, e)]) _ _ _ _ hfull' { inv with hseen := seen', hgood := good' }
      · exact scan_sound ws full rest (pre ++ [(k, e)]) _ _ _ _ hfull' { inv with hseen := seen' }

theorem plan_sound (ws : WS) (idx : Index) :
    (∀ k, (plan ws idx).1.contains k = true → Valid idx ws k) ∧
    (∀ o ∈ (plan ws idx).2, ∃ k e, find idx k = some e ∧ Valid idx ws k ∧ o ∈ e.outs) ∧
    ((plan ws idx).2.map (·.1)).Nodup :=
  scan_sound ws idx idx [] ∅ ∅ ∅ [] (by simp)
    ⟨by simp [keys], by simp, by simp, by simp, by simp⟩

theorem plan_good_valid {ws : WS} {idx : Index} {k : String}
    (h : (plan ws idx).1.contains k = true) : Valid idx ws k := (plan_sound ws idx).1 k h

theorem plan_nodup (ws : WS) (idx : Index) : ((plan ws idx).2.map (·.1)).Nodup :=
  (plan_sound ws idx).2.2

/-- **`get` is sound.** For any index text: every file `get` writes, `(path, hash)`, is
an output of an entry whose recorded inputs, transitively, all have the workspace's
hashes. -/
theorem get_sound (ws : WS) (text : String) {o : String × String} (ho : o ∈ getPlan ws text) :
    ∃ k e, find (keyed (decodeIndex text)) k = some e ∧ o ∈ e.outs ∧
      ∀ ph, Recorded (keyed (decodeIndex text)) k ph → ws ph.1 = some ph.2 := by
  obtain ⟨k, e, hf, hv, hm⟩ := (plan_sound ws _).2.1 o ho
  exact ⟨k, e, hf, hm, fun _ hr => valid_recorded hv hr⟩

/-! ## Exactness on ordered indexes -/

/-- Each key's first record builds only on keys of earlier records. -/
def Ordered (idx : Index) : Prop :=
  ∀ pre k e post, idx = pre ++ (k, e) :: post → k ∉ keys pre → ∀ d ∈ e.deps, d ∈ keys pre

theorem scan_complete (ws : WS) (full : Index) (hord : Ordered full) :
    ∀ (rest pre : Index) (seen good claimed : HashSet String) (pl : List (String × String)),
    full = pre ++ rest → (∀ q, seen.contains q = true ↔ q ∈ keys pre) →
    (∀ q ∈ keys pre, Valid full ws q → good.contains q = true) →
    ∀ q, Valid full ws q → (scan ws rest seen good claimed pl).1.contains q = true
  | [], pre, seen, good, claimed, pl, hfull, _, hgood, q, hq => by
    simp only [scan]
    cases hq with
    | mk hf _ _ => exact hgood q (by simpa [hfull] using mem_keys_of_find hf) (.mk hf ‹_› ‹_›)
  | (k, e) :: rest, pre, seen, good, claimed, pl, hfull, hseen, hgood, q, hq => by
    have hfull' : full = (pre ++ [(k, e)]) ++ rest := by simp [hfull]
    have seen' := seen_insert k e hseen
    have kpre := keys_snoc pre k e
    simp only [scan]
    split
    · rename_i hs
      refine scan_complete ws full hord rest (pre ++ [(k, e)]) seen good claimed pl hfull' ?_ ?_ q hq
      · exact seen_same e hseen hs
      · intro r hr hv; rw [kpre] at hr
        rcases hr with hr | rfl
        · exact hgood r hr hv
        · exact hgood r ((hseen _).mp hs) hv
    · rename_i hs
      have hnot : k ∉ keys pre := fun h => hs ((hseen k).mpr h)
      have hfind : find full k = some e := by rw [hfull]; exact find_first hnot
      -- if k is valid, it is good now
      have hk : Valid full ws k → insOk ws e = true ∧ ∀ d ∈ e.deps, good.contains d = true := by
        intro hv
        cases hv with
        | mk hf hins hdeps =>
          rw [hfind] at hf; cases hf
          refine ⟨insOk_iff.mpr hins, fun d hd => hgood d ?_ (hdeps d hd)⟩
          exact hord pre k e rest hfull hnot d hd
      split
      · rename_i hok
        have good' : ∀ r ∈ keys (pre ++ [(k, e)]), Valid full ws r → (good.insert k).contains r = true := by
          intro r hr hv; rw [kpre] at hr; rw [HashSet.contains_insert]
          rcases hr with hr | rfl
          · simp [hgood r hr hv]
          · simp
        split
        · exact scan_complete ws full hord rest _ _ _ _ _ hfull' seen' good' q hq
        · exact scan_complete ws full hord rest _ _ _ _ _ hfull' seen' good' q hq
      · rename_i hok
        have good' : ∀ r ∈ keys (pre ++ [(k, e)]), Valid full ws r → good.contains r = true := by
          intro r hr hv; rw [kpre] at hr
          rcases hr with hr | rfl
          · exact hgood r hr hv
          · obtain ⟨h1, h2⟩ := hk hv
            exact absurd (by simp only [Bool.and_eq_true, List.all_eq_true]; exact ⟨h1, h2⟩) hok
        exact scan_complete ws full hord rest _ _ _ _ _ hfull' seen' good' q hq

/-- On an ordered index, the scan's good set is exactly the valid keys. -/
theorem plan_good_iff {ws : WS} {idx : Index} (hord : Ordered idx) (k : String) :
    (plan ws idx).1.contains k = true ↔ Valid idx ws k :=
  ⟨plan_good_valid, scan_complete ws idx hord idx [] ∅ ∅ ∅ [] (by simp) (by simp [keys])
    (by simp [keys]) k⟩

/-! ## `put` -/

/-- Records each of whose deps is the key of an earlier record. -/
inductive DepsEarlier : Index → Prop
  | nil : DepsEarlier []
  | snoc {out : Index} {k : String} {e : Entry} : DepsEarlier out →
      (∀ d ∈ e.deps, d ∈ keys out) → DepsEarlier (out ++ [(k, e)])

/-- What `putPass` and `putRecords` keep: the records are keyed by `keyOf`, build on
earlier records, and record the inputs of some unit. -/
structure PInv (P : List (String × String) → Prop) (known : List (String × String))
    (out : Index) : Prop where
  known : ∀ n k, (n, k) ∈ known → k ∈ keys out
  deps : DepsEarlier out
  keyed : ∀ r ∈ out, r.1 = keyOf r.2.ins r.2.deps
  ins : ∀ r ∈ out, P r.2.ins

theorem lookup_mem {known : List (String × String)} {d k : String} (h : known.lookup d = some k) :
    (d, k) ∈ known := by
  induction known with
  | nil => simp [List.lookup] at h
  | cons a t ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i hb; simp at h hb; subst h; subst hb; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem mapM_lookup {known : List (String × String)} :
    ∀ {ds : List String} {ks : List String}, ds.mapM (fun d => known.lookup d) = some ks →
    ∀ k ∈ ks, ∃ d, (d, k) ∈ known
  | [], ks, h => by simp at h; subst h; simp
  | d :: ds, ks, h => by
    simp only [List.mapM_cons] at h
    cases h1 : known.lookup d with
    | none => simp [h1] at h
    | some k1 =>
      cases h2 : ds.mapM (fun d => known.lookup d) with
      | none => simp [h1, h2] at h
      | some ks' =>
        simp [h1, h2] at h; subst h
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨d, lookup_mem h1⟩
        · exact mapM_lookup h2 k hk

theorem putPass_inv (P : List (String × String) → Prop) :
    ∀ (us : List Step) (known : List (String × String)) (wait : List Step) (out : Index),
    (∀ u ∈ us, P u.ins) → (∀ u ∈ wait, P u.ins) → PInv P known out →
    PInv P (putPass us known wait out).1 (putPass us known wait out).2.2 ∧
    ∀ u ∈ (putPass us known wait out).2.1, P u.ins
  | [], known, wait, out, _, hw, inv => by
    simp only [putPass]; exact ⟨inv, fun u hu => hw u (List.mem_reverse.mp hu)⟩
  | u :: us, known, wait, out, hus, hw, inv => by
    simp only [putPass]
    split
    · rename_i ks hks
      refine putPass_inv P us _ wait _ (fun v hv => hus v (List.mem_cons_of_mem _ hv)) hw ?_
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n k hk
        simp only [keys, List.map_append, List.mem_append, List.mem_cons] at hk ⊢
        rcases hk with ⟨rfl, rfl⟩ | hk
        · simp
        · exact Or.inl (inv.known n k hk)
      · refine .snoc inv.deps ?_
        intro d hd
        obtain ⟨n, hn⟩ := mapM_lookup hks d hd
        exact inv.known n d hn
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact inv.keyed r hr
        · simp at hr; subst hr; rfl
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact inv.ins r hr
        · simp at hr; subst hr; exact hus u (by simp)
    · exact putPass_inv P us known (u :: wait) out (fun v hv => hus v (List.mem_cons_of_mem _ hv))
        (fun v hv => by rcases List.mem_cons.mp hv with rfl | hv
                        · exact hus v (by simp)
                        · exact hw v hv) inv

theorem putRecords_inv (P : List (String × String) → Prop) :
    ∀ (fuel : Nat) (us : List Step) (known : List (String × String)) (out : Index),
    (∀ u ∈ us, P u.ins) → PInv P known out → ∃ known', PInv P known' (putRecords fuel us known out)
  | 0, _, known, out, _, inv => ⟨known, inv⟩
  | fuel + 1, us, known, out, hus, inv => by
    simp only [putRecords]
    obtain ⟨h1, h2⟩ := putPass_inv P us known [] out hus (by simp) inv
    split
    · exact putRecords_inv P fuel _ _ _ h2 h1
    · exact ⟨_, h1⟩

/-- The records `put` computes from units `us` (before dropping keys the index has). -/
def putAll (us : List Step) : Index := putRecords us.length us [] []

theorem putAll_inv (P : List (String × String) → Prop) (us : List Step) (h : ∀ u ∈ us, P u.ins) :
    DepsEarlier (putAll us) ∧ (∀ r ∈ putAll us, r.1 = keyOf r.2.ins r.2.deps) ∧
    ∀ r ∈ putAll us, P r.2.ins := by
  obtain ⟨_, inv⟩ := putRecords_inv P us.length us [] [] h ⟨by simp, .nil, by simp, by simp⟩
  exact ⟨inv.deps, inv.keyed, inv.ins⟩

/-- No two records share a key with different inputs or deps. -/
def NoCollision (idx : Index) : Prop :=
  ∀ r ∈ idx, ∀ r' ∈ idx, r.1 = r'.1 → r.2.ins = r'.2.ins ∧ r.2.deps = r'.2.deps

theorem putAppend_eq (old : Index) (us : List Step) :
    putAppend old us = (putAll us).filter fun r => !(keys old).contains r.1 := by
  unfold putAppend putAll
  simp only [HashSet.contains_ofList]

theorem mem_keys_putAppend {old : Index} {us : List Step} {r : String × Entry}
    (hr : r ∈ putAll us) : r.1 ∈ keys (old ++ putAppend old us) := by
  by_cases h : r.1 ∈ keys old
  · simp only [keys, List.map_append, List.mem_append]; exact Or.inl h
  · simp only [keys, List.map_append, List.mem_append]
    refine Or.inr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    rw [putAppend_eq, List.mem_filter]
    refine ⟨hr, ?_⟩
    simpa [keys] using h

theorem putAppend_sub {old : Index} {us : List Step} : ∀ r ∈ putAppend old us, r ∈ putAll us := by
  intro r hr; rw [putAppend_eq, List.mem_filter] at hr; exact hr.1

/-- **`put`'s records are valid** in every workspace that agrees with the units' inputs:
`get` may use every one of them. -/
theorem put_valid {old : Index} {us : List Step} {ws : WS}
    (hws : ∀ u ∈ us, ∀ p h, (p, h) ∈ u.ins → ws p = some h)
    (hcol : NoCollision (old ++ putAll us)) :
    ∀ r ∈ putAll us, Valid (old ++ putAppend old us) ws r.1 := by
  obtain ⟨hde, _, hins⟩ := putAll_inv (fun ins => ∀ p h, (p, h) ∈ ins → ws p = some h) us hws
  have hsub : ∀ {out}, DepsEarlier out → (∀ r ∈ out, r ∈ putAll us) →
      ∀ r ∈ out, Valid (old ++ putAppend old us) ws r.1 := by
    intro out hd
    induction hd with
    | nil => intro _ r hr; simp at hr
    | @snoc out k e _ hdeps ih =>
      intro hsub r hr
      have ih := ih (fun r hr => hsub r (List.mem_append_left _ hr))
      rcases List.mem_append.mp hr with hr | hr
      · exact ih r hr
      · simp at hr; subst hr
        have hk : (k, e) ∈ putAll us := hsub _ (by simp)
        have hkey := mem_keys_putAppend (old := old) hk
        obtain ⟨r', hr', hr'k⟩ := List.mem_map.mp hkey
        -- the first record of k in the index
        cases hf : find (old ++ putAppend old us) k with
        | none =>
          exfalso
          unfold find at hf
          simp only [Option.map_eq_none_iff, List.find?_eq_none] at hf
          exact hf r' hr' (by simp [hr'k])
        | some e' =>
          have hm := find_mem hf
          have hm' : (k, e') ∈ old ++ putAll us := by
            rcases List.mem_append.mp hm with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (putAppend_sub _ h)
          obtain ⟨hi, hd⟩ := hcol _ hm' _ (List.mem_append_right _ hk) rfl
          refine .mk hf ?_ ?_
          · intro p h hph; rw [hi] at hph; exact hins _ hk p h hph
          · intro d hdd; rw [hd] at hdd
            obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp (hdeps d hdd)
            exact ih r2 hr2
  exact hsub hde (fun _ h => h)

theorem keys_filter_sub {l : Index} {p : String × Entry → Bool} {k : String}
    (h : k ∈ keys (l.filter p)) : k ∈ keys l := by
  simp only [keys, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨r, ⟨hr, _⟩, rfl⟩ := h; exact ⟨r, hr, rfl⟩

/-- A prefix of a `DepsEarlier` list has its deps among the keys before it. -/
theorem depsEarlier_split : ∀ {out : Index}, DepsEarlier out →
    ∀ pre k e post, out = pre ++ (k, e) :: post → ∀ d ∈ e.deps, d ∈ keys pre := by
  intro out hd
  induction hd with
  | nil => intro pre k e post h; simp at h
  | @snoc out k' e' _ hdeps ih =>
    intro pre k e post h
    rcases post.eq_nil_or_concat with rfl | ⟨post', x, rfl⟩
    · rw [List.append_cons, List.append_nil] at h
      have := List.append_inj' h rfl
      simp at this; obtain ⟨⟨rfl⟩, rfl, rfl⟩ := this; exact hdeps
    · have h' : out ++ [(k', e')] = (pre ++ (k, e) :: post') ++ [x] := by simpa using h
      have := List.append_inj' h' rfl
      exact ih pre k e post' this.1

theorem ordered_snoc {l : Index} {x : String × Entry} (hl : Ordered l)
    (hx : x.1 ∉ keys l → ∀ d ∈ x.2.deps, d ∈ keys l) : Ordered (l ++ [x]) := by
  intro pre k e post h hk d hd
  rcases post.eq_nil_or_concat with rfl | ⟨post', y, rfl⟩
  · have h2 : l ++ [x] = pre ++ [(k, e)] := by simpa using h
    obtain ⟨rfl, hx'⟩ := List.append_inj' h2 rfl
    simp at hx'; subst hx'; exact hx hk d hd
  · have h' : l ++ [x] = (pre ++ (k, e) :: post') ++ [y] := by simpa using h
    exact hl pre k e post' (List.append_inj' h' rfl).1 hk d hd

theorem put_ordered_go {old : Index} (keep : String × Entry → Bool)
    (hkeep : ∀ r, keep r = true ↔ r.1 ∉ keys old) (hord : Ordered old) :
    ∀ {out : Index}, DepsEarlier out →
    Ordered (old ++ out.filter keep) ∧ ∀ q ∈ keys out, q ∈ keys (old ++ out.filter keep) := by
  intro out hd
  induction hd with
  | nil => exact ⟨by simpa using hord, by simp [keys]⟩
  | @snoc out k e _ hdeps ih =>
    obtain ⟨ho, hk⟩ := ih
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    split
    · rename_i hkp
      refine ⟨?_, ?_⟩
      · rw [← List.append_assoc]
        exact ordered_snoc ho (fun _ d hd => hk d (hdeps d hd))
      · intro q hq
        simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with hq | rfl
        · have := hk q (by simpa [keys] using hq)
          simp only [keys, List.map_append, List.mem_append] at this
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr rfl)
    · rename_i hkp
      refine ⟨by simpa using ho, ?_⟩
      intro q hq
      simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [List.append_nil]
      rcases hq with hq | rfl
      · exact hk q (by simpa [keys] using hq)
      · -- dropped: its key is in old
        have : q ∈ keys old :=
          Classical.byContradiction fun hn => hkp ((hkeep (_, e)).mpr hn)
        simp only [keys, List.map_append, List.mem_append] at this ⊢
        exact Or.inl this

/-- `put` keeps an ordered index ordered. -/
theorem put_ordered {old : Index} {us : List Step} (hord : Ordered old) :
    Ordered (old ++ putAppend old us) := by
  obtain ⟨hde, _, _⟩ := putAll_inv (fun _ => True) us (by simp)
  rw [putAppend_eq]
  refine (put_ordered_go _ ?_ hord hde).1
  intro r; simp

/-- **`put` then `get`.** After `put` onto an ordered index with no key collision, every
record `put` computed is in `get`'s good set, in every workspace that agrees with the
units' inputs. -/
theorem put_get {old : Index} {us : List Step} {ws : WS} (hord : Ordered old)
    (hws : ∀ u ∈ us, ∀ p h, (p, h) ∈ u.ins → ws p = some h)
    (hcol : NoCollision (old ++ putAll us)) :
    ∀ r ∈ putAll us, (plan ws (old ++ putAppend old us)).1.contains r.1 = true := by
  intro r hr
  exact (plan_good_iff (put_ordered hord) r.1).mpr (put_valid hws hcol r hr)

end Mochi.BuildCache
