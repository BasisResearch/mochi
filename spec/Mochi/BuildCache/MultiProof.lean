import Mochi.BuildCache.Multi
import Mochi.BuildCache.Proof

/-!
# C29 proofs: toolchains, packages, the disk budget

Brute force first: `tools/multilean_check.py` (each statement, and a broken variant of
each definition that the statement catches).

* `put_toolchain`, `get_toolchain`, `toolchain_sep`, `put_toolchain_sep`: every record
  `put` computes records the Lean that built it, and `get` uses an entry only where the
  workspace's Lean is the one recorded; one built by another Lean is never `Valid`.
* `pkgSteps_ins`, `get_pins`: a package step records the toolchain, the platform and every
  pin, and is used only where they all agree.
* `pickFor_sound`: the `leanfacts` chosen was built for the workspace's toolchain.
* `lru_perm`, `lru_pinned`, `lru_evicted_unpinned`, `lru_order`, `lru_budget`: the
  selection keeps the pinned items, evicts least recently used first, and stays within
  budget unless the pinned items alone do not.
* `gc_sub`, `gc_ordered`, `gc_covers`, `gc_budget`, `gc_pinned`, `gc_evicted`: the
  collected index holds only first records of the old one, is `Ordered` (so C15a's
  `plan_good_iff` and `put_get` keep holding), every blob it names is kept, the kept blobs
  fit the budget, pinned keys closed under deps survive, and a selected key is dropped
  only when a dep was.
* `toolchainGc_inUse`, `toolchainGc_order`, `toolchainGc_budget`: toolchains in use are
  never removed, unused ones go least recently used first, and what stays fits the budget
  unless the toolchains in use alone do not.
-/

namespace Mochi.BuildCache

open Std

/-! ## Toolchains -/

theorem withToolchain_ins {tc : String} {us : List Step} :
    ∀ u ∈ withToolchain tc us, (toolchainIn, tc) ∈ u.ins := by
  intro u hu
  simp only [withToolchain, List.mem_map] at hu
  obtain ⟨v, _, rfl⟩ := hu
  simp

/-- Every record `put` computes from a workspace built by Lean `tc` records `tc`. -/
theorem put_toolchain {tc : String} {us : List Step} :
    ∀ r ∈ putAll (withToolchain tc us), (toolchainIn, tc) ∈ r.2.ins :=
  (putAll_inv (fun ins => (toolchainIn, tc) ∈ ins) _ withToolchain_ins).2.2

/-- **`get` and toolchains.** For any index text, every file `get` writes comes from an
entry each of whose recorded toolchains (its own and those of the entries it builds on)
is the workspace's. -/
theorem get_toolchain (ws : WS) (text : String) {o : String × String}
    (ho : o ∈ getPlan ws text) :
    ∃ k e, find (keyed (decodeIndex text)) k = some e ∧ o ∈ e.outs ∧
      ∀ t, Recorded (keyed (decodeIndex text)) k (toolchainIn, t) → ws toolchainIn = some t := by
  obtain ⟨k, e, hf, hm, hr⟩ := get_sound ws text ho
  exact ⟨k, e, hf, hm, fun t h => hr _ h⟩

/-- **`get` uses only entries built by this Lean.** Where the workspace's Lean is `tc`,
every output `get` plans comes from an entry that records `(@toolchain, tc)` and whose
recorded inputs, all the way down, are the workspace's. -/
theorem tcPlan_toolchain {ws : WS} {idx : Index} {tc : String} (hws : ws toolchainIn = some tc)
    {o : String × String} (ho : o ∈ (tcPlan ws idx).2) :
    ∃ k e, find (tcOnly idx) k = some e ∧ o ∈ e.outs ∧ (toolchainIn, tc) ∈ e.ins ∧
      ∀ ph, Recorded (tcOnly idx) k ph → ws ph.1 = some ph.2 := by
  simp only [tcPlan, hws, Option.isSome_some, ↓reduceIte] at ho
  obtain ⟨k, e, hf, hv, hm⟩ := (plan_sound ws _).2.1 o ho
  have hmem := find_mem hf
  simp only [tcOnly, List.mem_filter, List.any_eq_true, beq_iff_eq] at hmem
  obtain ⟨_, x, hx, hx1⟩ := hmem
  have hr := valid_recorded hv (.own hf hx)
  rw [hx1, hws] at hr
  have hx' : x = (toolchainIn, tc) := by
    obtain ⟨a, b⟩ := x; simp only at hx1 hr; subst hx1; cases hr; rfl
  exact ⟨k, e, hf, hm, hx' ▸ hx, fun _ h => valid_recorded hv h⟩

/-- Without a known Lean, `tcPlan` is the plain plan, so `get_sound` covers it. -/
theorem tcPlan_none {ws : WS} {idx : Index} (hws : ws toolchainIn = none) :
    tcPlan ws idx = plan ws idx := by
  simp [tcPlan, hws]

/-- An entry recorded under toolchain `tc` is not `Valid` where the Lean is `tc' ≠ tc`. -/
theorem toolchain_sep {idx : Index} {ws : WS} {k : String} {e : Entry} {tc tc' : String}
    (hf : find idx k = some e) (hin : (toolchainIn, tc) ∈ e.ins)
    (hws : ws toolchainIn = some tc') (hne : tc ≠ tc') : ¬ Valid idx ws k := by
  intro hv
  have h := valid_recorded hv (.own hf hin)
  rw [hws] at h
  exact hne (Option.some.inj h).symm

theorem find_of_mem_keys {idx : Index} {k : String} (h : k ∈ keys idx) :
    ∃ e, find idx k = some e := by
  cases hf : find idx k with
  | some e => exact ⟨e, rfl⟩
  | none =>
    exfalso
    unfold find at hf
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at hf
    simp only [keys, List.mem_map] at h
    obtain ⟨r, hr, rfl⟩ := h
    exact hf r hr (by simp)

/-- **Toolchains do not mix.** After `put` of a workspace built by Lean `tc` (onto any
index without key collisions), none of its records is `Valid`, so none of its outputs is
written by `get`, in a workspace whose Lean is `tc' ≠ tc`. -/
theorem put_toolchain_sep {old : Index} {us : List Step} {ws : WS} {tc tc' : String}
    (hcol : NoCollision (old ++ putAll (withToolchain tc us)))
    (hws : ws toolchainIn = some tc') (hne : tc ≠ tc') :
    ∀ r ∈ putAll (withToolchain tc us),
      ¬ Valid (old ++ putAppend old (withToolchain tc us)) ws r.1 := by
  intro r hr
  obtain ⟨e, hf⟩ := find_of_mem_keys (mem_keys_putAppend (old := old) hr)
  have hm := find_mem hf
  have hm' : (r.1, e) ∈ old ++ putAll (withToolchain tc us) := by
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (putAppend_sub _ h)
  obtain ⟨hi, _⟩ := hcol _ hm' _ (List.mem_append_right _ hr) rfl
  have hin : (toolchainIn, tc) ∈ e.ins := by
    have := put_toolchain r hr
    simp only at hi; rw [hi]; exact this
  exact toolchain_sep hf hin hws hne

/-! ## Dependency packages -/

theorem pkgSteps_ins {tc plat : String} {pins : List (String × String)}
    {pkgs : List (String × List (String × String))} :
    ∀ u ∈ pkgSteps tc plat pins pkgs, (toolchainIn, tc) ∈ u.ins ∧ ("@platform", plat) ∈ u.ins ∧
      ∀ n r, (n, r) ∈ pins → (pinIn n, r) ∈ u.ins := by
  intro u hu
  simp only [pkgSteps, List.mem_filterMap] at hu
  obtain ⟨⟨p, os⟩, _, h⟩ := hu
  split at h
  · cases h
  · cases h
    refine ⟨by simp, by simp, fun n r hm => ?_⟩
    simp only [List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr (Or.inr ⟨(n, r), hm, rfl⟩))

/-- **Each package its own key.** The step for package `p` begins with the toolchain and
then `p`'s own pin, so the key texts of two packages' steps differ (a key hashes only
inputs and deps, and every package step has the same set of pins). -/
theorem pkgSteps_head {tc plat : String} {pins : List (String × String)}
    {pkgs : List (String × List (String × String))} :
    ∀ u ∈ pkgSteps tc plat pins pkgs, ∃ p os, (p, os) ∈ pkgs ∧ u.name = "@pkg:" ++ p ∧
      u.ins.take 2 = [(toolchainIn, tc), (pinIn p, (pins.lookup p).getD "")] := by
  intro u hu
  simp only [pkgSteps, List.mem_filterMap] at hu
  obtain ⟨⟨p, os⟩, hm, h⟩ := hu
  split at h
  · cases h
  · cases h; exact ⟨p, os, hm, rfl, rfl⟩

theorem pinIn_inj {a b : String} (h : pinIn a = pinIn b) : a = b := by
  unfold pinIn at h
  simpa using h

/-- Two packages with different names get different key texts. -/
theorem pkgSteps_keyText_ne {tc plat : String} {pins : List (String × String)}
    {pkgs : List (String × List (String × String))} {u v : Step}
    (hu : u ∈ pkgSteps tc plat pins pkgs) (hv : v ∈ pkgSteps tc plat pins pkgs)
    (hn : u.name ≠ v.name) : u.ins ≠ v.ins := by
  intro heq
  obtain ⟨p, _, _, hpn, hp⟩ := pkgSteps_head u hu
  obtain ⟨q, _, _, hqn, hq⟩ := pkgSteps_head v hv
  rw [heq, hq] at hp
  have : pinIn q = pinIn p := by simp at hp; exact hp.1
  exact hn (by rw [hpn, hqn, pinIn_inj this])

/-- Every package step's outputs live under its package's prefix. -/
theorem pkgSteps_outs {tc plat : String} {pins : List (String × String)}
    {pkgs : List (String × List (String × String))} :
    ∀ u ∈ pkgSteps tc plat pins pkgs, ∃ p, ∀ o ∈ u.outs, ∃ q, o.1 = pkgPrefix p ++ q := by
  intro u hu
  simp only [pkgSteps, List.mem_filterMap] at hu
  obtain ⟨⟨p, os⟩, _, h⟩ := hu
  split at h
  · cases h
  · cases h
    refine ⟨p, fun o ho => ?_⟩
    simp only [List.mem_map] at ho
    obtain ⟨⟨q, _⟩, _, rfl⟩ := ho
    exact ⟨q, rfl⟩

/-- `get` writes a file only from an entry whose recorded pins are the workspace's
checked-out revisions. -/
theorem get_pins (ws : WS) (text : String) {o : String × String} (ho : o ∈ getPlan ws text) :
    ∃ k e, find (keyed (decodeIndex text)) k = some e ∧ o ∈ e.outs ∧
      ∀ n r, Recorded (keyed (decodeIndex text)) k (pinIn n, r) → ws (pinIn n) = some r := by
  obtain ⟨k, e, hf, hm, hr⟩ := get_sound ws text ho
  exact ⟨k, e, hf, hm, fun n r h => hr _ h⟩

/-! ## Tools per toolchain -/

theorem pickFor_sound {tc p : String} {built : List (String × String)}
    (h : pickFor tc built = some p) : (tc, p) ∈ built :=
  lookup_mem h

/-! ## Least recently used selection -/

section LRU
variable {α σ : Type} (add : σ → α → σ) (val : σ → Nat) (budget : Nat)

theorem takeFit_append : ∀ (s : σ) (xs : List α),
    (takeFit add val budget s xs).1 ++ (takeFit add val budget s xs).2.1 = xs
  | s, [] => by simp [takeFit]
  | s, x :: xs => by
    unfold takeFit
    split
    · simp only [List.cons_append, takeFit_append (add s x) xs]
    · simp

theorem takeFit_state : ∀ (s : σ) (xs : List α),
    (takeFit add val budget s xs).2.2 = (takeFit add val budget s xs).1.foldl add s
  | s, [] => by simp [takeFit]
  | s, x :: xs => by
    unfold takeFit
    split
    · simp only [List.foldl_cons]; exact takeFit_state (add s x) xs
    · simp

theorem takeFit_budget : ∀ (s : σ) (xs : List α),
    (takeFit add val budget s xs).1 = [] ∨ val (takeFit add val budget s xs).2.2 ≤ budget
  | s, [] => by simp [takeFit]
  | s, x :: xs => by
    unfold takeFit
    split
    · rename_i h
      right
      rcases takeFit_budget (add s x) xs with h' | h'
      · have hs := takeFit_state add val budget (add s x) xs
        rw [h'] at hs; simp only [List.foldl_nil] at hs; simp only; rw [hs]; exact h
      · exact h'
    · simp

variable (used : α → Nat) (pinned : α → Bool) (s0 : σ)

theorem lru_split (xs : List α) :
    (lruSelect used pinned add val budget s0 xs).1 =
      xs.filter pinned ++ (takeFit add val budget ((xs.filter pinned).foldl add s0)
        ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a))).1 ∧
    (lruSelect used pinned add val budget s0 xs).2.1 =
      (takeFit add val budget ((xs.filter pinned).foldl add s0)
        ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a))).2.1 ∧
    (lruSelect used pinned add val budget s0 xs).2.2 =
      (takeFit add val budget ((xs.filter pinned).foldl add s0)
        ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a))).2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- Kept and evicted together are the input, reordered. -/
theorem lru_perm (xs : List α) :
    ((lruSelect used pinned add val budget s0 xs).1 ++
      (lruSelect used pinned add val budget s0 xs).2.1).Perm xs := by
  obtain ⟨h1, h2, _⟩ := lru_split add val budget used pinned s0 xs
  rw [h1, h2, List.append_assoc, takeFit_append]
  exact ((List.mergeSort_perm _ _).append_left _).trans (List.filter_append_perm _ _)

/-- Pinned items are kept. -/
theorem lru_pinned (xs : List α) {x : α} (hx : x ∈ xs) (hp : pinned x = true) :
    x ∈ (lruSelect used pinned add val budget s0 xs).1 := by
  rw [(lru_split add val budget used pinned s0 xs).1]
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, hp⟩)

theorem mem_sorted_rest {xs : List α} {x : α}
    (h : x ∈ (xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a)) :
    x ∈ xs ∧ pinned x = false := by
  rw [List.mem_mergeSort, List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩

/-- Evicted items are unpinned. -/
theorem lru_evicted_unpinned (xs : List α) {x : α}
    (hx : x ∈ (lruSelect used pinned add val budget s0 xs).2.1) : pinned x = false := by
  rw [(lru_split add val budget used pinned s0 xs).2.1] at hx
  have := takeFit_append add val budget ((xs.filter pinned).foldl add s0)
    ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a))
  have hx' := List.mem_append_right
    (takeFit add val budget ((xs.filter pinned).foldl add s0)
      ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a))).1 hx
  rw [this] at hx'
  exact (mem_sorted_rest used pinned hx').2

/-- **Least recently used first.** No evicted item was used more recently than a kept
unpinned one. -/
theorem lru_order (xs : List α) {a b : α}
    (ha : a ∈ (lruSelect used pinned add val budget s0 xs).1) (hap : pinned a = false)
    (hb : b ∈ (lruSelect used pinned add val budget s0 xs).2.1) : used b ≤ used a := by
  obtain ⟨h1, h2, _⟩ := lru_split add val budget used pinned s0 xs
  rw [h1] at ha; rw [h2] at hb
  rcases List.mem_append.mp ha with ha | ha
  · rw [List.mem_filter] at ha; rw [hap] at ha; exact absurd ha.2 (by simp)
  · have hs := List.pairwise_mergeSort (le := fun a b => decide (used b ≤ used a))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (xs.filter fun x => !pinned x)
    rw [← takeFit_append add val budget ((xs.filter pinned).foldl add s0)
      ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a))] at hs
    have := (List.pairwise_append.mp hs).2.2 a ha b hb
    simpa using this

/-- The final state is the kept items, counted in order. -/
theorem lru_state (xs : List α) :
    (lruSelect used pinned add val budget s0 xs).2.2 =
      (lruSelect used pinned add val budget s0 xs).1.foldl add s0 := by
  obtain ⟨h1, _, h3⟩ := lru_split add val budget used pinned s0 xs
  rw [h3, h1, List.foldl_append, takeFit_state]

/-- **Within budget.** What is kept is within budget, or only the pinned items are kept. -/
theorem lru_budget (xs : List α) :
    val (lruSelect used pinned add val budget s0 xs).2.2 ≤ budget ∨
      (lruSelect used pinned add val budget s0 xs).1 = xs.filter pinned := by
  obtain ⟨h1, _, h3⟩ := lru_split add val budget used pinned s0 xs
  rcases takeFit_budget add val budget ((xs.filter pinned).foldl add s0)
    ((xs.filter fun x => !pinned x).mergeSort fun a b => decide (used b ≤ used a)) with h | h
  · right; rw [h1, h, List.append_nil]
  · left; rw [h3]; exact h

end LRU

/-! ## Toolchains' budget -/

theorem foldl_size (ts : List Toolchain) (s : Nat) :
    ts.foldl (fun s t => s + t.size) s = s + (ts.map (·.size)).sum := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; omega

/-- Toolchains in use are never removed. -/
theorem toolchainGc_inUse {budget : Nat} {ts : List Toolchain} {t : Toolchain}
    (ht : t ∈ ts) (hu : t.inUse = true) : t ∈ (toolchainGc budget ts).1 :=
  lru_pinned _ _ _ _ _ _ ts ht hu

theorem toolchainGc_removed {budget : Nat} {ts : List Toolchain} {t : Toolchain}
    (ht : t ∈ (toolchainGc budget ts).2) : t.inUse = false :=
  lru_evicted_unpinned _ _ _ _ _ _ ts ht

/-- Kept and removed together are the toolchains there were. -/
theorem toolchainGc_perm (budget : Nat) (ts : List Toolchain) :
    ((toolchainGc budget ts).1 ++ (toolchainGc budget ts).2).Perm ts :=
  lru_perm _ _ _ _ _ _ ts

/-- Unused toolchains go least recently used first. -/
theorem toolchainGc_order {budget : Nat} {ts : List Toolchain} {a b : Toolchain}
    (ha : a ∈ (toolchainGc budget ts).1) (hau : a.inUse = false)
    (hb : b ∈ (toolchainGc budget ts).2) : b.used ≤ a.used :=
  lru_order _ _ _ _ _ _ ts ha hau hb

/-- What stays fits the budget, unless only the toolchains in use stay. -/
theorem toolchainGc_budget (budget : Nat) (ts : List Toolchain) :
    ((toolchainGc budget ts).1.map (·.size)).sum ≤ budget ∨
      (toolchainGc budget ts).1 = ts.filter (·.inUse) := by
  have hs := lru_state (fun s (t : Toolchain) => s + t.size) id budget (·.used) (·.inUse) 0 ts
  rcases lru_budget (fun s (t : Toolchain) => s + t.size) id budget (·.used) (·.inUse) 0 ts with h | h
  · left; rw [hs, foldl_size] at h; simpa [toolchainGc] using h
  · right; exact h

/-! ## The build cache's budget: blob accounting -/

/-- The accounting is honest: the total is the sum of the counted blobs' sizes, and every
blob marked seen is counted. -/
def AcctInv (size : String → Nat) (a : Acct) : Prop :=
  a.total = (a.blobs.map size).sum ∧ ∀ h, a.seen.contains h = true → h ∈ a.blobs

theorem addBlob_inv {size : String → Nat} {a : Acct} (h : String) (ha : AcctInv size a) :
    AcctInv size (a.addBlob size h) ∧ h ∈ (a.addBlob size h).blobs ∧
      ∀ x ∈ a.blobs, x ∈ (a.addBlob size h).blobs := by
  unfold Acct.addBlob
  split
  · rename_i hc; exact ⟨ha, ha.2 h hc, fun _ hx => hx⟩
  · refine ⟨⟨?_, ?_⟩, by simp, fun x hx => by simp [hx]⟩
    · simp only [List.map_cons, List.sum_cons]; rw [ha.1]; omega
    · intro x hx
      rw [HashSet.contains_insert] at hx
      simp only [Bool.or_eq_true, beq_iff_eq] at hx
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ha.2 x hx)

theorem foldl_addBlob {size : String → Nat} : ∀ (hs : List String) {a : Acct}, AcctInv size a →
    AcctInv size (hs.foldl (Acct.addBlob size) a) ∧
      (∀ h ∈ hs, h ∈ (hs.foldl (Acct.addBlob size) a).blobs) ∧
      ∀ x ∈ a.blobs, x ∈ (hs.foldl (Acct.addBlob size) a).blobs
  | [], _, ha => ⟨ha, by simp, fun _ hx => hx⟩
  | h :: hs, a, ha => by
    obtain ⟨hi, hm, hmono⟩ := addBlob_inv h ha
    obtain ⟨hi', hall, hmono'⟩ := foldl_addBlob hs hi
    refine ⟨hi', ?_, fun x hx => hmono' x (hmono x hx)⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hmono' _ hm
    · exact hall y hy

theorem foldl_add {size : String → Nat} : ∀ (rs : Index) {a : Acct}, AcctInv size a →
    AcctInv size (rs.foldl (Acct.add size) a) ∧
      ∀ r ∈ rs, ∀ o ∈ r.2.outs, o.2 ∈ (rs.foldl (Acct.add size) a).blobs
  | [], _, ha => ⟨ha, by simp⟩
  | r :: rs, a, ha => by
    obtain ⟨hi, hall, _⟩ := foldl_addBlob (size := size) (r.2.outs.map (·.2)) ha
    obtain ⟨hi', hall'⟩ := foldl_add rs hi
    refine ⟨hi', ?_⟩
    intro r' hr' o ho
    rcases List.mem_cons.mp hr' with rfl | hr'
    · -- counted now, kept by the later folds
      have hin : o.2 ∈ (Acct.add size a r').blobs := hall _ (List.mem_map.mpr ⟨o, ho, rfl⟩)
      have mono : ∀ (rs : Index) {b : Acct}, AcctInv size b → ∀ x ∈ b.blobs,
          x ∈ (rs.foldl (Acct.add size) b).blobs := by
        intro rs
        induction rs with
        | nil => intro _ _ x hx; exact hx
        | cons q qs ih =>
          intro b hb x hx
          obtain ⟨hbi, _, hbm⟩ := foldl_addBlob (size := size) (q.2.outs.map (·.2)) hb
          exact ih hbi x (hbm x hx)
      exact mono rs hi _ hin
    · exact hall' r' hr' o ho

theorem acctInv_empty (size : String → Nat) : AcctInv size {} :=
  ⟨by simp, fun h hc => by simp at hc⟩

/-! ## First records -/

theorem keys_append (a b : Index) : keys (a ++ b) = keys a ++ keys b := by simp [keys]

theorem keys_snoc' (a : Index) (k : String) (e : Entry) : keys (a ++ [(k, e)]) = keys a ++ [k] := by
  simp [keys]

theorem mem_keys_snoc {a : Index} {k q : String} {e : Entry} :
    q ∈ keys (a ++ [(k, e)]) ↔ q ∈ keys a ∨ q = k := by
  rw [keys_snoc']; simp

theorem firsts_spec (full : Index) : ∀ (rest pre : Index) (seen : HashSet String),
    full = pre ++ rest → (∀ k, seen.contains k = true ↔ k ∈ keys pre) →
    ∀ r ∈ firsts rest seen, find full r.1 = some r.2
  | [], _, _, _, _ => by simp [firsts]
  | (k, e) :: rest, pre, seen, hfull, hseen => by
    intro r hr
    unfold firsts at hr
    have hfull' : full = (pre ++ [(k, e)]) ++ rest := by simp [hfull]
    split at hr
    · rename_i hc
      refine firsts_spec full rest (pre ++ [(k, e)]) seen hfull' ?_ r hr
      intro q; rw [hseen, mem_keys_snoc]
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact (hseen _).mp hc
    · rename_i hc
      rcases List.mem_cons.mp hr with rfl | hr
      · have : k ∉ keys pre := fun h => hc ((hseen k).mpr h)
        rw [hfull]; exact find_first this
      · refine firsts_spec full rest (pre ++ [(k, e)]) (seen.insert k) hfull' ?_ r hr
        intro q
        rw [HashSet.contains_insert, mem_keys_snoc, Bool.or_eq_true, hseen]
        simp only [beq_iff_eq]
        constructor
        · rintro (rfl | h); exact Or.inr rfl; exact Or.inl h
        · rintro (h | rfl); exact Or.inr h; exact Or.inl rfl

theorem firsts_complete (full : Index) : ∀ (rest pre : Index) (seen : HashSet String),
    full = pre ++ rest → (∀ k, seen.contains k = true ↔ k ∈ keys pre) →
    ∀ k e, find full k = some e → k ∉ keys pre → (k, e) ∈ firsts rest seen
  | [], pre, _, hfull, _ => by
    intro k e hf hk
    exact absurd (by simpa [hfull] using mem_keys_of_find hf) hk
  | (k', e') :: rest, pre, seen, hfull, hseen => by
    intro k e hf hk
    unfold firsts
    have hfull' : full = (pre ++ [(k', e')]) ++ rest := by simp [hfull]
    split
    · rename_i hc
      have hne : k ≠ k' := fun h => hk (h ▸ (hseen k').mp hc)
      refine firsts_complete full rest (pre ++ [(k', e')]) seen hfull' ?_ k e hf ?_
      · intro q; rw [hseen, mem_keys_snoc]
        constructor
        · exact Or.inl
        · rintro (h | rfl); exact h; exact (hseen _).mp hc
      · rw [mem_keys_snoc]; rintro (h | h); exact hk h; exact hne h
    · rename_i hc
      by_cases hkk : k = k'
      · subst hkk
        have := find_first (post := rest) (e := e') hk
        rw [← hfull, hf] at this; cases this; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (firsts_complete full rest (pre ++ [(k', e')]) (seen.insert k')
          hfull' ?_ k e hf ?_)
        · intro q
          rw [HashSet.contains_insert, mem_keys_snoc, Bool.or_eq_true, hseen]
          simp only [beq_iff_eq]
          constructor
          · rintro (rfl | h); exact Or.inr rfl; exact Or.inl h
          · rintro (h | rfl); exact Or.inr h; exact Or.inl rfl
        · rw [mem_keys_snoc]; rintro (h | h); exact hk h; exact hkk h

/-! ## The closing pass -/

/-- What holds at every step of `close` over `full`, with `pre` read and `out` kept. -/
structure CInv (sel : HashSet String) (full pre : Index) (seen kept : HashSet String)
    (out : Index) : Prop where
  seen : ∀ k, seen.contains k = true ↔ k ∈ keys pre
  kept : ∀ k, kept.contains k = true ↔ k ∈ keys out
  de : DepsEarlier out
  recs : ∀ r ∈ out, find full r.1 = some r.2 ∧ sel.contains r.1 = true
  outPre : ∀ k ∈ keys out, k ∈ keys pre

theorem cinv_start (sel : HashSet String) (full : Index) : CInv sel full [] {} {} [] :=
  ⟨by simp [keys], by simp [keys], .nil, by simp, by simp [keys]⟩

theorem seen_skip {pre : Index} {seen : HashSet String} {k : String} {e : Entry}
    (hseen : ∀ q, seen.contains q = true ↔ q ∈ keys pre) (hc : seen.contains k = true) :
    ∀ q, seen.contains q = true ↔ q ∈ keys (pre ++ [(k, e)]) := by
  intro q; rw [hseen, mem_keys_snoc]
  constructor
  · exact Or.inl
  · rintro (h | rfl); exact h; exact (hseen _).mp hc

theorem seen_new {pre : Index} {seen : HashSet String} {k : String} {e : Entry}
    (hseen : ∀ q, seen.contains q = true ↔ q ∈ keys pre) :
    ∀ q, (seen.insert k).contains q = true ↔ q ∈ keys (pre ++ [(k, e)]) := by
  intro q
  rw [HashSet.contains_insert, mem_keys_snoc, Bool.or_eq_true, hseen]
  simp only [beq_iff_eq]
  constructor
  · rintro (rfl | h); exact Or.inr rfl; exact Or.inl h
  · rintro (h | rfl); exact Or.inr h; exact Or.inl rfl

theorem mem_keys_cons {a : Index} {k q : String} {e : Entry} :
    q ∈ keys ((k, e) :: a) ↔ q = k ∨ q ∈ keys a := by simp [keys]

theorem close_extends (sel : HashSet String) : ∀ (rest : Index) (seen kept : HashSet String)
    (out : Index), ∃ more, close sel rest seen kept out = out ++ more
  | [], _, _, out => ⟨[], by simp [close]⟩
  | (k, e) :: rest, seen, kept, out => by
    unfold close
    split
    · exact close_extends sel rest seen kept out
    · split
      · obtain ⟨m, h⟩ := close_extends sel rest (seen.insert k) (kept.insert k) (out ++ [(k, e)])
        exact ⟨[(k, e)] ++ m, by rw [h, List.append_assoc]⟩
      · exact close_extends sel rest (seen.insert k) kept out

/-- `close` only appends; what it returns builds on earlier records, holds only first
records of selected keys, and every key it appends after `pre` is new. -/
theorem close_frame (sel : HashSet String) (full : Index) : ∀ (rest pre : Index)
    (seen kept : HashSet String) (out : Index), full = pre ++ rest →
    CInv sel full pre seen kept out →
    ∃ more, close sel rest seen kept out = out ++ more ∧
      DepsEarlier (close sel rest seen kept out) ∧
      (∀ r ∈ close sel rest seen kept out, find full r.1 = some r.2 ∧ sel.contains r.1 = true) ∧
      ∀ k ∈ keys more, k ∉ keys pre
  | [], pre, seen, kept, out, _, hi => ⟨[], by simp [close], by simpa [close] using hi.de,
      by simpa [close] using hi.recs, by simp [keys]⟩
  | (k, e) :: rest, pre, seen, kept, out, hfull, hi => by
    have hfull' : full = (pre ++ [(k, e)]) ++ rest := by simp [hfull]
    unfold close
    split
    · rename_i hc
      obtain ⟨more, h1, h2, h3, h4⟩ := close_frame sel full rest (pre ++ [(k, e)]) seen kept out hfull'
        ⟨seen_skip hi.seen hc, hi.kept, hi.de, hi.recs,
          fun q hq => by rw [mem_keys_snoc]; exact Or.inl (hi.outPre q hq)⟩
      refine ⟨more, h1, h2, h3, fun q hq hp => h4 q hq ?_⟩
      rw [mem_keys_snoc]; exact Or.inl hp
    · rename_i hc
      have hk : k ∉ keys pre := fun h => hc ((hi.seen k).mpr h)
      split
      · rename_i hok
        simp only [Bool.and_eq_true, List.all_eq_true] at hok
        obtain ⟨hsel, hdeps⟩ := hok
        have hi' : CInv sel full (pre ++ [(k, e)]) (seen.insert k) (kept.insert k) (out ++ [(k, e)]) := by
          refine ⟨seen_new hi.seen, ?_, ?_, ?_, ?_⟩
          · intro q
            rw [HashSet.contains_insert, mem_keys_snoc, Bool.or_eq_true, hi.kept]
            simp only [beq_iff_eq]
            constructor
            · rintro (rfl | h); exact Or.inr rfl; exact Or.inl h
            · rintro (h | rfl); exact Or.inr h; exact Or.inl rfl
          · exact .snoc hi.de fun d hd => (hi.kept d).mp (hdeps d hd)
          · intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact hi.recs r hr
            · simp at hr; subst hr
              exact ⟨by rw [hfull]; exact find_first hk, hsel⟩
          · intro q hq
            rw [mem_keys_snoc] at hq ⊢
            rcases hq with hq | rfl
            · exact Or.inl (hi.outPre q hq)
            · exact Or.inr rfl
        obtain ⟨more, h1, h2, h3, h4⟩ := close_frame sel full rest _ _ _ _ hfull' hi'
        refine ⟨(k, e) :: more, by rw [h1]; simp, h2, h3, ?_⟩
        intro q hq hp
        rw [mem_keys_cons] at hq
        rcases hq with rfl | hq
        · exact hk hp
        · exact h4 q hq (by rw [mem_keys_snoc]; exact Or.inl hp)
      · obtain ⟨more, h1, h2, h3, h4⟩ := close_frame sel full rest (pre ++ [(k, e)]) (seen.insert k) kept out
          hfull' ⟨seen_new hi.seen, hi.kept, hi.de, hi.recs,
            fun q hq => by rw [mem_keys_snoc]; exact Or.inl (hi.outPre q hq)⟩
        refine ⟨more, h1, h2, h3, fun q hq hp => h4 q hq ?_⟩
        rw [mem_keys_snoc]; exact Or.inl hp

/-- **What `close` keeps**, on an `Ordered` index: a key's first record is kept iff the
key is selected and every dep is kept. -/
theorem close_char (sel : HashSet String) (full : Index) (hord : Ordered full) :
    ∀ (rest pre : Index) (seen kept : HashSet String) (out : Index), full = pre ++ rest →
    CInv sel full pre seen kept out → ∀ k e, find full k = some e → k ∉ keys pre →
    (k ∈ keys (close sel rest seen kept out) ↔
      sel.contains k = true ∧ ∀ d ∈ e.deps, d ∈ keys (close sel rest seen kept out))
  | [], pre, _, _, _, hfull, _ => by
    intro k e hf hk
    exact absurd (by simpa [hfull] using mem_keys_of_find hf) hk
  | (k', e') :: rest, pre, seen, kept, out, hfull, hi => by
    intro k e hf hk
    have hfull' : full = (pre ++ [(k', e')]) ++ rest := by simp [hfull]
    unfold close
    split
    · rename_i hc
      have hne : k ≠ k' := fun h => hk (h ▸ (hi.seen k').mp hc)
      exact close_char sel full hord rest (pre ++ [(k', e')]) seen kept out hfull'
        ⟨seen_skip hi.seen hc, hi.kept, hi.de, hi.recs,
          fun q hq => by rw [mem_keys_snoc]; exact Or.inl (hi.outPre q hq)⟩ k e hf
        (by rw [mem_keys_snoc]; rintro (h | h); exact hk h; exact hne h)
    · rename_i hc
      have hk' : k' ∉ keys pre := fun h => hc ((hi.seen k').mpr h)
      by_cases hkk : k = k'
      · have hfe : find full k' = some e' := by rw [hfull]; exact find_first hk'
        rw [← hkk, hf] at hfe
        have hee : e = e' := Option.some.inj hfe
        rw [hee, hkk]
        have hdpre : ∀ d ∈ e'.deps, d ∈ keys pre := hord pre k' e' rest hfull hk'
        split
        · rename_i hok
          obtain ⟨more, h1⟩ := close_extends sel rest (seen.insert k') (kept.insert k') (out ++ [(k', e')])
          simp only [Bool.and_eq_true, List.all_eq_true] at hok
          rw [h1]
          refine ⟨fun _ => ⟨hok.1, fun d hd => ?_⟩, fun _ => ?_⟩
          · simp only [keys_append, List.mem_append]
            exact Or.inl (Or.inl ((hi.kept d).mp (hok.2 d hd)))
          · simp [keys]
        · rename_i hok
          obtain ⟨more, h1, _, _, h4⟩ := close_frame sel full rest (pre ++ [(k', e')]) (seen.insert k')
            kept out hfull' ⟨seen_new hi.seen, hi.kept, hi.de, hi.recs,
              fun q hq => by rw [mem_keys_snoc]; exact Or.inl (hi.outPre q hq)⟩
          have notIn : ∀ q, q ∈ keys pre → q ∉ keys out → q ∉ keys (out ++ more) := by
            intro q hq hqo
            simp only [keys_append, List.mem_append, not_or]
            exact ⟨hqo, fun hm => h4 q hm (by rw [mem_keys_snoc]; exact Or.inl hq)⟩
          rw [h1]
          constructor
          · intro hm
            exfalso
            simp only [keys_append, List.mem_append] at hm
            rcases hm with hm | hm
            · exact hk' (hi.outPre _ hm)
            · exact h4 _ hm (by rw [mem_keys_snoc]; exact Or.inr rfl)
          · rintro ⟨hsel, hdeps⟩
            exfalso
            apply hok
            simp only [Bool.and_eq_true, List.all_eq_true]
            refine ⟨hsel, fun d hd => (hi.kept d).mpr ?_⟩
            exact Classical.byContradiction fun hno => notIn d (hdpre d hd) hno (hdeps d hd)
      · split
        · rename_i hok
          simp only [Bool.and_eq_true, List.all_eq_true] at hok
          refine close_char sel full hord rest (pre ++ [(k', e')]) (seen.insert k') (kept.insert k')
            (out ++ [(k', e')]) hfull' ⟨seen_new hi.seen, ?_, ?_, ?_, ?_⟩ k e hf
            (by rw [mem_keys_snoc]; rintro (h | h); exact hk h; exact hkk h)
          · intro q
            rw [HashSet.contains_insert, mem_keys_snoc, Bool.or_eq_true, hi.kept]
            simp only [beq_iff_eq]
            constructor
            · rintro (rfl | h); exact Or.inr rfl; exact Or.inl h
            · rintro (h | rfl); exact Or.inr h; exact Or.inl rfl
          · exact .snoc hi.de fun d hd => (hi.kept d).mp (hok.2 d hd)
          · intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact hi.recs r hr
            · simp at hr; subst hr
              exact ⟨by rw [hfull]; exact find_first hk', hok.1⟩
          · intro q hq
            rw [mem_keys_snoc] at hq ⊢
            rcases hq with hq | rfl
            · exact Or.inl (hi.outPre q hq)
            · exact Or.inr rfl
        · exact close_char sel full hord rest (pre ++ [(k', e')]) (seen.insert k') kept out hfull'
            ⟨seen_new hi.seen, hi.kept, hi.de, hi.recs,
              fun q hq => by rw [mem_keys_snoc]; exact Or.inl (hi.outPre q hq)⟩ k e hf
            (by rw [mem_keys_snoc]; rintro (h | h); exact hk h; exact hkk h)

/-! ## `gc` -/

theorem gc_fst (g : GcIn) (idx : Index) :
    (gc g idx).1 = close (HashSet.ofList ((gcSelect g idx).1.map (·.1))) idx {} {} [] := rfl

theorem gc_frame (g : GcIn) (idx : Index) :
    DepsEarlier (gc g idx).1 ∧ ∀ r ∈ (gc g idx).1, find idx r.1 = some r.2 ∧
      (HashSet.ofList ((gcSelect g idx).1.map (·.1))).contains r.1 = true := by
  obtain ⟨_, _, h2, h3, _⟩ := close_frame (HashSet.ofList ((gcSelect g idx).1.map (·.1))) idx idx []
    {} {} [] (by simp) (cinv_start _ idx)
  exact ⟨h2, h3⟩

/-- Every record `gc` keeps is the first record of its key in the old index. -/
theorem gc_sub (g : GcIn) (idx : Index) : ∀ r ∈ (gc g idx).1, find idx r.1 = some r.2 :=
  fun r hr => ((gc_frame g idx).2 r hr).1

/-- **The collected index is `Ordered`**, whatever the old one was, so C15a's
`plan_good_iff` and `put_get` apply to it. -/
theorem gc_ordered (g : GcIn) (idx : Index) : Ordered (gc g idx).1 :=
  fun pre k e post h _ => depsEarlier_split (gc_frame g idx).1 pre k e post h

theorem mem_firsts_find {idx : Index} {r : String × Entry} (h : r ∈ firsts idx {}) :
    find idx r.1 = some r.2 :=
  firsts_spec idx idx [] {} (by simp) (by simp [keys]) r h

theorem mem_select_firsts {g : GcIn} {idx : Index} {r : String × Entry}
    (h : r ∈ (gcSelect g idx).1) : r ∈ firsts idx {} :=
  (lru_perm _ _ _ _ _ _ (firsts idx {})).mem_iff.mp (List.mem_append_left _ h)

theorem gc_kept_selected {g : GcIn} {idx : Index} {r : String × Entry}
    (hr : r ∈ (gc g idx).1) : r ∈ (gcSelect g idx).1 := by
  obtain ⟨hf, hc⟩ := (gc_frame g idx).2 r hr
  rw [HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at hc
  obtain ⟨r', hr', hk⟩ := hc
  have hf' := mem_firsts_find (mem_select_firsts hr')
  rw [hk, hf] at hf'
  obtain ⟨k, e⟩ := r; obtain ⟨k', e'⟩ := r'
  simp only at hk hf'; subst hk; cases hf'; exact hr'

theorem gc_acct (g : GcIn) (idx : Index) :
    AcctInv g.size (gcSelect g idx).2.2 ∧
      ∀ r ∈ (gcSelect g idx).1, ∀ o ∈ r.2.outs, o.2 ∈ (gcSelect g idx).2.2.blobs := by
  have hs := lru_state (Acct.add g.size) (·.total) g.budget (fun r => g.used r.1)
    (fun r => g.pinned r.1) {} (firsts idx {})
  have := foldl_add (size := g.size) (gcSelect g idx).1 (acctInv_empty g.size)
  unfold gcSelect at this ⊢
  rw [hs]; exact this

/-- **Every blob the collected index names is kept**, so `get` over it never plans a
deleted blob. -/
theorem gc_covers (g : GcIn) (idx : Index) :
    ∀ r ∈ (gc g idx).1, ∀ o ∈ r.2.outs, o.2 ∈ (gc g idx).2 :=
  fun r hr o ho => (gc_acct g idx).2 r (gc_kept_selected hr) o ho

/-- **Within budget.** The blobs `gc` keeps add up to at most the budget, unless every
selected record is pinned. -/
theorem gc_budget (g : GcIn) (idx : Index) :
    ((gc g idx).2.map g.size).sum ≤ g.budget ∨ ∀ r ∈ (gcSelect g idx).1, g.pinned r.1 = true := by
  rcases lru_budget (Acct.add g.size) (·.total) g.budget (fun r => g.used r.1)
    (fun r => g.pinned r.1) {} (firsts idx {}) with h | h
  · left
    have hi := (gc_acct g idx).1
    show ((gcSelect g idx).2.2.blobs.map g.size).sum ≤ g.budget
    rw [← hi.1]; exact h
  · right
    intro r hr
    have : r ∈ (firsts idx {}).filter fun r => g.pinned r.1 := by
      unfold gcSelect at hr; rw [h] at hr; exact hr
    exact (List.mem_filter.mp this).2

/-- **Least recently used first.** No record `gc` evicted at selection was used more
recently than a selected unpinned one. -/
theorem gc_lru (g : GcIn) (idx : Index) {a b : String × Entry}
    (ha : a ∈ (gcSelect g idx).1) (hap : g.pinned a.1 = false) (hb : b ∈ (gcSelect g idx).2.1) :
    g.used b.1 ≤ g.used a.1 :=
  lru_order (Acct.add g.size) (·.total) g.budget (fun r => g.used r.1) (fun r => g.pinned r.1) {}
    (firsts idx {}) ha hap hb

theorem gc_char (g : GcIn) (idx : Index) (hord : Ordered idx) {k : String} {e : Entry}
    (hf : find idx k = some e) :
    (k ∈ keys (gc g idx).1 ↔ (HashSet.ofList ((gcSelect g idx).1.map (·.1))).contains k = true ∧
      ∀ d ∈ e.deps, d ∈ keys (gc g idx).1) :=
  close_char _ idx hord idx [] {} {} [] (by simp) (cinv_start _ idx) k e hf (by simp [keys])

/-- **Dropped only for a reason.** On an `Ordered` index, a selected record that `gc`
drops has a dep that `gc` dropped. -/
theorem gc_evicted (g : GcIn) (idx : Index) (hord : Ordered idx) {r : String × Entry}
    (hr : r ∈ (gcSelect g idx).1) (hn : r.1 ∉ keys (gc g idx).1) :
    ∃ d ∈ r.2.deps, d ∉ keys (gc g idx).1 := by
  have hf := mem_firsts_find (mem_select_firsts hr)
  have hsel : (HashSet.ofList ((gcSelect g idx).1.map (·.1))).contains r.1 = true := by
    rw [HashSet.contains_ofList, List.contains_iff_mem]; exact List.mem_map_of_mem hr
  exact Classical.byContradiction fun h =>
    hn ((gc_char g idx hord hf).mpr ⟨hsel, fun d hd =>
      Classical.byContradiction fun hd' => h ⟨d, hd, hd'⟩⟩)

/-- **Pinned entries survive.** On an `Ordered` index whose pinned keys are closed under
deps, every pinned key is kept. -/
theorem gc_pinned (g : GcIn) (idx : Index) (hord : Ordered idx)
    (hcl : ∀ k e, find idx k = some e → g.pinned k = true → ∀ d ∈ e.deps, g.pinned d = true) :
    ∀ k ∈ keys idx, g.pinned k = true → k ∈ keys (gc g idx).1 := by
  -- every pinned key's first record is selected
  have hselp : ∀ k e, find idx k = some e → g.pinned k = true →
      (HashSet.ofList ((gcSelect g idx).1.map (·.1))).contains k = true := by
    intro k e hf hp
    have hfi := firsts_complete idx idx [] {} (by simp) (by simp [keys]) k e hf (by simp [keys])
    have := lru_pinned (Acct.add g.size) (·.total) g.budget (fun r => g.used r.1)
      (fun r => g.pinned r.1) {} (firsts idx {}) hfi hp
    rw [HashSet.contains_ofList, List.contains_iff_mem]
    exact List.mem_map_of_mem (f := (·.1)) this
  -- induction along the index: every pinned key read so far is kept
  have step : ∀ (rest pre : Index), idx = pre ++ rest →
      (∀ k ∈ keys pre, g.pinned k = true → k ∈ keys (gc g idx).1) →
      ∀ k ∈ keys idx, g.pinned k = true → k ∈ keys (gc g idx).1 := by
    intro rest
    induction rest with
    | nil => intro pre h hp; simpa [h] using hp
    | cons x rest ih =>
      intro pre h hp
      obtain ⟨k', e'⟩ := x
      apply ih (pre ++ [(k', e')]) (by simp [h])
      intro k hk hpk
      rw [mem_keys_snoc] at hk
      rcases hk with hk | rfl
      · exact hp k hk hpk
      · by_cases hin : k ∈ keys pre
        · exact hp k hin hpk
        · have hf : find idx k = some e' := by rw [h]; exact find_first hin
          refine (gc_char g idx hord hf).mpr ⟨hselp k e' hf hpk, fun d hd => ?_⟩
          exact hp d (hord pre k e' rest h hin d hd) (hcl k e' hf hpk d hd)
  exact step idx [] (by simp) (by simp [keys])

end Mochi.BuildCache
