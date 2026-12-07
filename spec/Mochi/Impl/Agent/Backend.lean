import Mochi.Impl.Agent.CleanFast
import Mochi.Impl.LandingIndexed
import Mochi.Impl.Store

/-!
# C13: the landing engine's content backend for whole repositories

`repoB` is a `Backend repoRegistry` (`Impl/Landing.lean`) for the indexed
landing engine: one concrete snapshot (`RC`, as in the snapshot store) per
key, in a `Std.TreeMap`. Landing a change applies its ops at the keys it
writes (`RC.apply`, whose abstraction is the view's merge: `RC.absAt_apply`).
`clean` is `Agent.cleanT`/`Agent.cleanLF` (`cleanL` on the indexed snapshot),
exact on every snapshot (`cleanT_iff`, `cleanLF_iff`), so the backend law `clean_iff` holds for every
change set, as the engine's refinement proof requires.

Theorems: the four backend laws (fields of `repoB`), from `get_add`
(adding a change touches exactly the keys it writes).
-/

namespace Mochi.Impl.Agent

open Std Mochi.Impl.TreeK Mochi.Impl.LinesS

abbrev RMap := TreeMap Path RC compare

def get (m : RMap) (p : Path) : RC := m.getD p (RC.empty p)

/-- The keys a change writes, once each (`c.writes` has one entry per edit). -/
def keys (c : Change R) : List Path :=
  (c.writes.foldl (fun s p => s.insert p) (∅ : TreeSet Path compare)).toList

theorem mem_fold_insert : ∀ (l : List Path) (s : TreeSet Path compare) (q : Path),
    q ∈ l.foldl (fun s p => s.insert p) s ↔ q ∈ l ∨ q ∈ s
  | [], s, q => by simp
  | p :: l, s, q => by
    rw [List.foldl_cons, mem_fold_insert l _ q, TreeSet.mem_insert, compare_eq_iff_eq, List.mem_cons]
    constructor
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)

theorem mem_keys {c : Change R} {q : Path} : q ∈ keys c ↔ q ∈ c.writes := by
  unfold keys
  rw [TreeSet.mem_toList, mem_fold_insert]
  simp [TreeSet.not_mem_emptyc]

theorem keys_nodup (c : Change R) : (keys c).Nodup := by
  have := (c.writes.foldl (fun s p => s.insert p) (∅ : TreeSet Path compare)).distinct_toList
  refine this.imp fun h e => h ?_
  rw [e]; exact compare_eq_iff_eq.2 rfl

/-- Apply `c`'s ops at each key it writes. -/
def addC (m : RMap) (c : Change R) : RMap :=
  (keys c).foldl (fun m p => m.insert p (RC.apply p (c.opsAt p) (get m p))) m

/-! ## Grouping a change's edits by key

`c.opsAt p` scans every edit of `c`, so applying a change at each key it
writes costs keys × edits (a base import of 75,000 edits over 300 files
spends seconds there). `groupEdits` buckets the edits by key in one pass;
`opsIn_group`: reading a bucket is `opsAt`. `addC` runs through it
(`addC_eq_addCF`, `@[csimp]`). -/

abbrev EMap := TreeMap Path (List (Edit R)) compare

def groupEdits (es : List (Edit R)) : EMap :=
  es.foldr (fun e g => g.insert e.path (e :: g.getD e.path [])) ∅

theorem groupEdits_getD : ∀ (es : List (Edit R)) (p : Path),
    (groupEdits es).getD p [] = es.filter (·.path == p)
  | [], p => by simp [groupEdits, TreeMap.getD_emptyc]
  | e :: es, p => by
    have ih := groupEdits_getD es
    unfold groupEdits at ih ⊢
    rw [List.foldr_cons, TreeMap.getD_insert, List.filter_cons]
    by_cases h : e.path = p
    · subst h; simp [ih]
    · have : compare e.path p ≠ .eq := fun h' => h (compare_eq_iff_eq.1 h')
      simp [this, h, ih]

/-- The ops of the bucket of `p`. -/
def opsIn (g : EMap) (p : Path) : List (R.kindOf p).Op :=
  (g.getD p []).filterMap fun e => if h : e.path = p then some (h ▸ e.op) else none

theorem opsIn_group (c : Change R) (p : Path) : opsIn (groupEdits c.edits) p = c.opsAt p := by
  unfold opsIn Change.opsAt
  rw [groupEdits_getD, List.filterMap_filter]
  congr 1
  funext e
  by_cases h : e.path = p
  · simp [h]
  · simp [h]

def addCF (m : RMap) (c : Change R) : RMap :=
  let g := groupEdits c.edits
  (keys c).foldl (fun m p => m.insert p (RC.apply p (opsIn g p) (get m p))) m

@[csimp] theorem addC_eq_addCF : @addC = @addCF := by
  funext m c
  unfold addC addCF
  simp only [opsIn_group]

def cleanAt (m : RMap) : Path → Bool
  | [] => cleanT (get m []).asTree
  | p@(_ :: _) => cleanLF (get m p).asLines

/-- `m` holds the view of `S` at every key, with line snapshots satisfying `Inv`. -/
def RepM (m : RMap) (S : List (Change R)) : Prop :=
  ∀ p, RC.absAt p (get m p) = view S p ∧ (get m p).asLines.Inv

theorem get_insert (m : RMap) (k q : Path) (v : RC) :
    get (m.insert k v) q = if k = q then v else get m q := by
  unfold get
  rw [TreeMap.getD_insert]
  simp only [compare_eq_iff_eq]

theorem get_fold (c : Change R) : ∀ (ks : List Path) (m : RMap), ks.Nodup → ∀ q,
    get (ks.foldl (fun m p => m.insert p (RC.apply p (c.opsAt p) (get m p))) m) q =
      if q ∈ ks then RC.apply q (c.opsAt q) (get m q) else get m q
  | [], m, _, q => by simp
  | k :: ks, m, hnd, q => by
    rw [List.foldl_cons, get_fold c ks _ (List.nodup_cons.1 hnd).2 q, get_insert]
    by_cases hq : q ∈ ks
    · have hk : k ≠ q := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hq)
      simp [hq, hk]
    · by_cases hk : k = q
      · subst hk; simp [hq]
      · simp [hq, hk, List.mem_cons, Ne.symm hk]

theorem get_add (m : RMap) (c : Change R) (q : Path) :
    get (addC m c) q = if q ∈ c.writes then RC.apply q (c.opsAt q) (get m q) else get m q := by
  unfold addC
  rw [get_fold c _ m (keys_nodup c) q]
  by_cases h : q ∈ c.writes
  · rw [if_pos (mem_keys.2 h), if_pos h]
  · rw [if_neg (fun h' => h (mem_keys.1 h')), if_neg h]

theorem asLines_inv_apply (q : Path) (l : List (repoRegistry.kindOf q).Op) (r : RC) (h : r.asLines.Inv) :
    (RC.apply q l r).asLines.Inv := by
  cases q with
  | nil => exact LSnap.inv_empty
  | cons k ks => exact LSnap.inv_apply _ h

theorem asLines_inv_empty (q : Path) : (RC.empty q).asLines.Inv := by
  cases q with
  | nil => exact LSnap.inv_empty
  | cons k ks => exact LSnap.inv_empty

theorem view_snoc_of_not_mem {S : List (Change R)} {c : Change R} {q : Path} (hq : q ∉ c.writes) :
    view (S ++ [c]) q = view S q := by
  apply view_congr_ops
  intro o
  simp only [opsAt, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd (Change.writes_of_opsAt h) hq
  · exact .inl

theorem rep_addC (m : RMap) (S : List (Change R)) (c : Change R) (h : RepM m S) : RepM (addC m c) (S ++ [c]) := by
  intro q
  rw [get_add]
  by_cases hq : q ∈ c.writes
  · rw [if_pos hq, RC.absAt_apply, (h q).1, Store.view_append (M := repoMerge), Store.view_single]
    exact ⟨rfl, asLines_inv_apply q _ _ (h q).2⟩
  · rw [if_neg hq, view_snoc_of_not_mem hq]
    exact h q

theorem cleanAt_iff (m : RMap) (S : List (Change R)) (p : Path) (h : RepM m S) :
    cleanAt m p = true ↔ (repoRegistry.kindOf p).Clean (view S p) := by
  rw [← (h p).1]
  cases p with
  | nil => exact cleanT_iff _
  | cons k ks => exact cleanLF_iff (h (k :: ks)).2

/-! ## Caching `clean`

The engine asks `clean` once per write of a landing (`conflictC` walks
`c.writes`, one entry per edit), so a large change would run `flatten` on the
same file thousands of times. The content therefore carries a cache: when a
change lands, `clean` is computed once for each key it writes. -/

abbrev CMap := TreeMap Path Bool compare

/-- Content plus the cached `clean` of the keys written so far. -/
abbrev Content := RMap × CMap

def addK (x : Content) (c : Change R) : Content :=
  let m := addC x.1 c
  (m, (keys c).foldl (fun k p => k.insert p (cleanAt m p)) x.2)

def cleanK (x : Content) (p : Path) : Bool :=
  match x.2[p]? with
  | some b => b
  | none => cleanAt x.1 p

/-- Every cached answer is `cleanAt` of the content. -/
def CacheOK (x : Content) : Prop := ∀ p b, x.2[p]? = some b → b = cleanAt x.1 p

def RepK (x : Content) (S : List (Change R)) : Prop := RepM x.1 S ∧ CacheOK x

theorem getElem?_insert_path {β : Type} (t : TreeMap Path β compare) (k a : Path) (v : β) :
    (t.insert k v)[a]? = if k = a then some v else t[a]? := by
  rw [TreeMap.getElem?_insert]; simp only [compare_eq_iff_eq]

theorem cleanAt_congr {m m' : RMap} {p : Path} (h : get m p = get m' p) : cleanAt m p = cleanAt m' p := by
  cases p with
  | nil => simp only [cleanAt, h]
  | cons k ks => simp only [cleanAt, h]

theorem cache_fold (m : RMap) : ∀ (ks : List Path) (k : CMap) (p : Path),
    (ks.foldl (fun k p => k.insert p (cleanAt m p)) k)[p]? = if p ∈ ks then some (cleanAt m p) else k[p]?
  | [], k, p => by simp
  | q :: ks, k, p => by
    rw [List.foldl_cons, cache_fold m ks _ p, getElem?_insert_path]
    by_cases hp : p ∈ ks
    · simp [hp]
    · by_cases hq : q = p
      · subst hq; simp
      · simp [hp, hq, Ne.symm hq]

theorem rep_addK (x : Content) (S : List (Change R)) (c : Change R) (h : RepK x S) :
    RepK (addK x c) (S ++ [c]) := by
  refine ⟨rep_addC x.1 S c h.1, fun p b hb => ?_⟩
  change ((keys c).foldl (fun k p => k.insert p (cleanAt (addC x.1 c) p)) x.2)[p]? = some b at hb
  rw [cache_fold] at hb
  show b = cleanAt (addC x.1 c) p
  split at hb
  · exact (Option.some.inj hb).symm
  · next hk =>
    have hw : p ∉ c.writes := fun hw => hk (mem_keys.2 hw)
    rw [h.2 p b hb]
    exact cleanAt_congr (by rw [get_add, if_neg hw])

theorem cleanK_eq {x : Content} {S : List (Change R)} (h : RepK x S) (p : Path) :
    cleanK x p = cleanAt x.1 p := by
  unfold cleanK
  cases hp : x.2[p]? with
  | none => rfl
  | some b => exact h.2 p b hp

/-- The content backend of the landing engine for whole repositories. -/
def repoB : Backend R where
  σ := Content
  empty := (∅, ∅)
  add := addK
  clean := cleanK
  Rep := RepK
  rep_empty := by
    refine ⟨fun q => ⟨?_, ?_⟩, fun p b h => ?_⟩
    · show RC.absAt q ((∅ : RMap).getD q (RC.empty q)) = _
      rw [TreeMap.getD_emptyc, RC.absAt_empty, Store.view_nil (M := repoMerge)]
    · show ((∅ : RMap).getD q (RC.empty q)).asLines.Inv
      rw [TreeMap.getD_emptyc]; exact asLines_inv_empty q
    · simp [TreeMap.getElem?_emptyc] at h
  rep_add := rep_addK
  rep_congr x S S' h h' := ⟨fun q => ⟨(h.1 q).1.trans (view_congr h' q), (h.1 q).2⟩, h.2⟩
  clean_iff x S p h := by rw [cleanK_eq h]; exact cleanAt_iff x.1 S p h.1

end Mochi.Impl.Agent
