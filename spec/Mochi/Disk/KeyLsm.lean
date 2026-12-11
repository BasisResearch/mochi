import Mochi.Disk.KeyTab

/-!
# C27 S1 M8: the writer tables across landings (base + delta)

The key and writer tables (M5) are not append-only: a landing adds a writer to
keys anywhere in them. They are kept as a **base**, written whole (by the atomic
replace of `IxWrite.replaceTable`) from the writers of the first `b` changes in
store order, plus the **delta**: the changes after it, at most K, read from the
objects through the mapped index when a key's writers are asked for. Every K
landings a new base is written, merged from the mapped base and the delta: no
old change is decoded.

* `foldr_getD`: the writers map built over a list of changes on top of `m` holds,
  for each key, those changes' writers (in order) followed by `m`'s.
* `writers_split`: so the store's writers of a key are the first `b` changes'
  followed by the rest's (`deltaW`).
* `writersLsm_eq`: the base tables' writers followed by the delta's, read
  through the mappings, are the loaded state's `writersIx st`.
* `baseMap_getD`: the base map rebuilt from the mapped base tables (each row's
  key decoded, its writer cells read) is the map they were written from.
* `mergeMap_getD`: base map plus delta = the writers of the first `b + K`
  changes: what the next base is written from.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec Mochi.Impl.Agent

/-! ## Writers maps over a list of changes -/

/-- A change's writes of `q`: `i` once if it writes `q` (`eraseDups` keeps one). -/
def wOf (get : ChangeId → Option CObj) (q : Path) (i : ChangeId) : List ChangeId :=
  match get i with
  | some o => List.replicate (((Mochi.Forge.Thin.expandT o).writes.eraseDups).count q) i
  | none => []

/-- The writers of `q` among `ids`, in order. -/
def deltaW (get : ChangeId → Option CObj) (ids : List ChangeId) (q : Path) : List ChangeId :=
  ids.flatMap (wOf get q)

/-- `writersStep`/`writersStepD` for any way of getting a change. -/
def stepG (get : ChangeId → Option CObj) (i : ChangeId) (m : Std.HashMap Path (List ChangeId)) :
    Std.HashMap Path (List ChangeId) :=
  match get i with
  | some o => ((Mochi.Forge.Thin.expandT o).writes.eraseDups).foldl (fun m p => m.insert p (i :: m.getD p [])) m
  | none => m

theorem inner_getD (i : ChangeId) (q : Path) : ∀ (L : List Path) (m : Std.HashMap Path (List ChangeId)),
    (L.foldl (fun m p => m.insert p (i :: m.getD p [])) m).getD q [] = List.replicate (L.count q) i ++ m.getD q []
  | [], m => by simp
  | p :: L, m => by
    rw [List.foldl_cons, inner_getD i q L, Std.HashMap.getD_insert, List.count_cons]
    by_cases h : p = q
    · subst h; simp [List.replicate_succ']
    · have : (p == q) = false := by simp [h]
      simp [this]

theorem foldr_getD (get : ChangeId → Option CObj) (q : Path) : ∀ (xs : List ChangeId) (m : Std.HashMap Path (List ChangeId)),
    (xs.foldr (stepG get) m).getD q [] = deltaW get xs q ++ m.getD q []
  | [], m => by simp [deltaW]
  | i :: xs, m => by
    rw [List.foldr_cons]
    have ih := foldr_getD get q xs m
    generalize xs.foldr (stepG get) m = m' at ih ⊢
    unfold stepG
    cases h : get i with
    | none => simp only [deltaW, List.flatMap_cons, wOf, h, List.nil_append]; exact ih
    | some o =>
      simp only
      rw [inner_getD, ih]
      simp [deltaW, List.flatMap_cons, wOf, h]

theorem stepG_eq (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) :
    writersStepD ob ix = stepG (changeAt ob ix) := by
  funext i m; unfold writersStepD stepG; rfl

/-- The first `b` changes' writers map, as the base is written from. -/
def baseW (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (b : Nat) : Std.HashMap Path (List ChangeId) :=
  ((orderD ix).take b).foldr (writersStepD ob ix) {}

/-- **The store's writers split at `b`.** -/
theorem writers_split (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (b : Nat) (q : Path) :
    (writersD ob ix).getD q [] = (baseW ob ix b).getD q [] ++ deltaW (changeAt ob ix) ((orderD ix).drop b) q := by
  unfold writersD baseW
  rw [stepG_eq, ← List.take_append_drop b (orderD ix), List.foldr_append, foldr_getD, foldr_getD, foldr_getD]
  simp [List.take_append_drop]

/-! ## Reading base + delta -/

/-- **A key's writers**: the base tables' then the delta changes', each read
through the mapped objects and index. -/
def writersLsm (cm kb dx ex om xm : Mmap) (delta : List ChangeId) (q : Path) : List ChangeId :=
  writersM cm kb dx ex q ++ deltaW (changeAtMS om xm) delta q

theorem writersLsm_eq {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st)
    {cm kb dx ex om xm : Mmap} {B b : Nat} (hB : 0 < B)
    (hc : cm.model = encTM tabMagic (writersTabs (baseW ob (ixL ob lb) b) B).1)
    (hk : kb.model = (writersTabs (baseW ob (ixL ob lb) b) B).2.1.toByteArray)
    (hd : dx.model = encIx (writersTabs (baseW ob (ixL ob lb) b) B).2.2.1)
    (he : ex.model = encTM tabMagic (writersTabs (baseW ob (ixL ob lb) b) B).2.2.2)
    (hfc : Fits (writersTabs (baseW ob (ixL ob lb) b) B).1)
    (hfd : Fits (ixCells (writersTabs (baseW ob (ixL ob lb) b) B).2.2.1))
    (hnd : (ixCells (writersTabs (baseW ob (ixL ob lb) b) B).2.2.1).length < 256 ^ 8)
    (hfe : Fits (writersTabs (baseW ob (ixL ob lb) b) B).2.2.2)
    (ho : om.model = ob) (hx : xm.model = encIx (ixL ob lb)) (hfx : Fits (ixCells (ixL ob lb)))
    (hnx : (ixCells (ixL ob lb)).length < 256 ^ 8) (q : Path) :
    writersLsm cm kb dx ex om xm ((orderD (ixL ob lb)).drop b) q = (writersIx st).getD q [] := by
  unfold writersLsm
  rw [writersM_eq hB hc hk hd he hfc hfd hnd hfe q, ← writersD_eq hl, writers_split _ _ b q]
  congr 1
  unfold deltaW wOf
  congr 1; funext i; rw [changeAtMS_eq ho hx hfx hnx i]

/-! ## The next base -/

/-- Inserting `f p` for each `p` of `l`. -/
theorem foldl_insert_getD {f : Path → List ChangeId} (q : Path) : ∀ (l : List Path) (m : Std.HashMap Path (List ChangeId)),
    (l.foldl (fun m p => m.insert p (f p)) m).getD q [] = if q ∈ l then f q else m.getD q []
  | [], m => by simp
  | p :: l, m => by
    rw [List.foldl_cons, foldl_insert_getD q l, Std.HashMap.getD_insert]
    by_cases hq : q ∈ l
    · simp [hq]
    · by_cases h : p = q
      · subst h; simp
      · have : (p == q) = false := by simp [h]
        simp [this, hq, Ne.symm h]

/-- The rows of the mapped base: each row's key, decoded, with its writer cells. -/
def baseRows (cm kb dx ex : Mmap) : List (Path × List ChangeId) :=
  let B := cellM cm 0
  (List.range (cellM cm (1 + B))).filterMap fun r =>
    ((Codec.list Codec.string).decode (kb.slice (cellM cm (B + 2 + 2 * r)) (cellM cm (B + 2 + 2 * r + 1))).toList).map
      fun p => (p, depsAtM dx ex r)

/-- The base map rebuilt from the mapped base tables. -/
def baseMap (cm kb dx ex : Mmap) : Std.HashMap Path (List ChangeId) :=
  (baseRows cm kb dx ex).foldl (fun m x => m.insert x.1 x.2) {}

theorem baseRows_eq {cm kb dx ex : Mmap} {W : Std.HashMap Path (List ChangeId)} {B : Nat} (hB : 0 < B)
    (hc : cm.model = encTM tabMagic (writersTabs W B).1)
    (hk : kb.model = (writersTabs W B).2.1.toByteArray)
    (hd : dx.model = encIx (writersTabs W B).2.2.1)
    (he : ex.model = encTM tabMagic (writersTabs W B).2.2.2)
    (hfc : Fits (writersTabs W B).1) (hfd : Fits (ixCells (writersTabs W B).2.2.1))
    (hnd : (ixCells (writersTabs W B).2.2.1).length < 256 ^ 8) (hfe : Fits (writersTabs W B).2.2.2) :
    baseRows cm kb dx ex = (groupB B W.keys).map fun p => (p, W.getD p []) := by
  simp only [writersTabs] at hc hk hd he hfc hfd hnd hfe
  have e0 := cellM_of hc hfc (keyCells_B B W.keys)
  have e1 := cellM_of hc hfc (keyCells_start B W.keys (b := B) (Nat.le_refl _))
  have hlen : startB B W.keys B = (groupB B W.keys).length := rfl
  unfold baseRows
  simp only [e0, e1, hlen]
  have hall : ∀ r' (h : r' < (groupB B W.keys).length),
      ((Codec.list Codec.string).decode (kb.slice (cellM cm (B + 2 + 2 * r')) (cellM cm (B + 2 + 2 * r' + 1))).toList).map
        (fun p => (p, depsAtM dx ex r')) = some ((groupB B W.keys)[r'], W.getD (groupB B W.keys)[r'] []) := by
    intro r' h'
    have hrow' := (eqAt_row hc hk hfc h' ((groupB B W.keys)[r'])).2 rfl
    rw [Mmap.eqAt_iff] at hrow'
    rw [hrow', Mochi.Impl.BA.toList_toByteArray]
    unfold keyB
    rw [Codec.decode_encode]
    simp only [Option.map_some]
    rw [depsAtM_eq hd he hfd hnd hfe r']
    unfold wList
    have := wList_find W (groupB B W.keys) 0 r' h'
    rw [Nat.zero_add] at this
    rw [this, Option.getD_some]
  have hfm : ∀ n, n ≤ (groupB B W.keys).length → (List.range n).filterMap (fun r' =>
      ((Codec.list Codec.string).decode (kb.slice (cellM cm (B + 2 + 2 * r')) (cellM cm (B + 2 + 2 * r' + 1))).toList).map
        (fun p => (p, depsAtM dx ex r'))) =
      ((groupB B W.keys).take n).map fun p => (p, W.getD p []) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.filterMap_append, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      simp [hall n (by omega)]
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      rfl
  rw [hfm _ (Nat.le_refl _), List.take_length]

theorem mem_groupB_iff {B : Nat} {K : List Path} {p : Path} (hB : 0 < B) : p ∈ groupB B K ↔ p ∈ K := by
  unfold groupB
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, -, hp⟩; exact (mem_of_grp hp).1
  · intro hp; exact ⟨bkt B p, List.mem_range.2 (bkt_lt hB p), mem_grp hp⟩

/-- **The base map rebuilt from the mapped base is the one it was written from.** -/
theorem baseMap_getD {cm kb dx ex : Mmap} {W : Std.HashMap Path (List ChangeId)} {B : Nat} (hB : 0 < B)
    (hc : cm.model = encTM tabMagic (writersTabs W B).1)
    (hk : kb.model = (writersTabs W B).2.1.toByteArray)
    (hd : dx.model = encIx (writersTabs W B).2.2.1)
    (he : ex.model = encTM tabMagic (writersTabs W B).2.2.2)
    (hfc : Fits (writersTabs W B).1) (hfd : Fits (ixCells (writersTabs W B).2.2.1))
    (hnd : (ixCells (writersTabs W B).2.2.1).length < 256 ^ 8) (hfe : Fits (writersTabs W B).2.2.2) (q : Path) :
    (baseMap cm kb dx ex).getD q [] = W.getD q [] := by
  unfold baseMap
  rw [baseRows_eq hB hc hk hd he hfc hfd hnd hfe, List.foldl_map]
  rw [foldl_insert_getD (f := fun p => W.getD p []) q]
  split
  · rfl
  · rename_i hq
    simp only [Std.HashMap.getD_empty]
    symm
    apply Std.HashMap.getD_eq_fallback
    intro hm
    exact hq (mem_groupB_iff hB |>.2 (Std.HashMap.mem_keys.2 hm))

/-- The keys the delta changes write. -/
def deltaKeys (get : ChangeId → Option CObj) (ids : List ChangeId) : List Path :=
  ids.flatMap fun i => match get i with
    | some o => (Mochi.Forge.Thin.expandT o).writes.eraseDups
    | none => []

theorem deltaW_nil {get : ChangeId → Option CObj} {ids : List ChangeId} {q : Path} (hq : q ∉ deltaKeys get ids) :
    deltaW get ids q = [] := by
  unfold deltaW
  apply List.flatMap_eq_nil_iff.2
  intro i hi
  unfold wOf
  cases h : get i with
  | none => rfl
  | some o =>
    simp only
    rw [List.count_eq_zero_of_not_mem]
    · rfl
    · intro hm
      apply hq
      unfold deltaKeys
      exact List.mem_flatMap.2 ⟨i, hi, by rw [h]; exact hm⟩

/-- **The next base**: the base map with each delta key's writers appended. -/
def mergeMap (base : Std.HashMap Path (List ChangeId)) (get : ChangeId → Option CObj) (ids : List ChangeId) :
    Std.HashMap Path (List ChangeId) :=
  (deltaKeys get ids).foldl (fun m p => m.insert p (base.getD p [] ++ deltaW get ids p)) base

theorem mergeMap_getD (base : Std.HashMap Path (List ChangeId)) (get : ChangeId → Option CObj) (ids : List ChangeId)
    (q : Path) : (mergeMap base get ids).getD q [] = base.getD q [] ++ deltaW get ids q := by
  unfold mergeMap
  rw [foldl_insert_getD (f := fun p => base.getD p [] ++ deltaW get ids p) q]
  split
  · rfl
  · rename_i hq; rw [deltaW_nil hq, List.append_nil]

/-- **Merged from the mapped base and the delta, the next base's map is the
first `b + d` changes' writers** (its tables, by `writersM_eq`, read as them). -/
theorem nextBase_getD (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (b d : Nat)
    (base : Std.HashMap Path (List ChangeId)) (hb : ∀ q, base.getD q [] = (baseW ob ix b).getD q []) (q : Path) :
    (mergeMap base (changeAt ob ix) (((orderD ix).drop b).take d)).getD q [] = (baseW ob ix (b + d)).getD q [] := by
  rw [mergeMap_getD, hb]
  unfold baseW
  rw [stepG_eq, foldr_getD, foldr_getD, List.take_add]
  simp [deltaW, List.flatMap_append]

end Mochi.Disk
