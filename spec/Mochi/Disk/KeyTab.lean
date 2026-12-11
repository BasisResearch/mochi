import Mochi.Disk.DepsTab

/-!
# C27 S1 M5: each path's writers, from mapped tables

Read 3 (a key's writers) in place. Paths are found through a bucketed key
table; the writers of the path at key row `r` are then read through the span
and cell tables of M4, keyed by `r`.

Files:
* the key table (cells, `encTM tabMagic`): cell 0 is the bucket count `B`;
  cells `1 … B+1` are the bucket starts (bucket `b` holds rows
  `[start b, start (b+1))`); then two cells per key row, its offset and length
  in the key blob. Rows are grouped by bucket (`groupB`).
* the key blob: every row's key bytes (`keyB`, the path's codec encoding), end
  to end, no header.
* the span and writers tables of M4 (`encIx (spanRows 0 L)`, `encTM tabMagic
  (flatDeps L)`), with `L` the rows' writer lists keyed by row number.

A lookup hashes the path's key bytes (`hk`; any function would be correct), reads
its bucket's start and end, and compares each row's key bytes in place
(`Mmap.eqAt`) with the path's. Nothing is decoded.

* `keyM_some` / `keyM_none`: the row found holds the path, and no row is found
  only when the path is not a key.
* `writersM_eq`: the writers read through the four tables are `W.getD p []`, for
  tables written from `W` (`writersTabs`).
* `writersM_load`: written from the store, they are `writersIx st` of the
  loaded state.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec Mochi.Impl.Agent

/-! ## Keys and buckets -/

/-- A path's key bytes: its codec encoding, so equal bytes mean equal paths. -/
def keyB (p : Path) : List UInt8 := (Codec.list Codec.string).enc p

theorem keyB_inj {p q : Path} (h : keyB p = keyB q) : p = q := Codec.enc_inj _ h

/-- FNV-1a over the key bytes. Only the speed of a lookup depends on it. -/
def hk (l : List UInt8) : Nat :=
  l.foldl (fun h b => ((h ^^^ b.toNat) * 1099511628211) % 2 ^ 64) 14695981039346656037

/-- A path's bucket among `B`. -/
def bkt (B : Nat) (p : Path) : Nat := hk (keyB p) % B

/-- The keys in bucket `b`, in their order in `K`. -/
def grp (B : Nat) (K : List Path) (b : Nat) : List Path := K.filter fun p => bkt B p == b

/-- The rows: the keys grouped by bucket. -/
def groupB (B : Nat) (K : List Path) : List Path := (List.range B).flatMap (grp B K)

/-- The first row of bucket `b`. -/
def startB (B : Nat) (K : List Path) (b : Nat) : Nat := ((List.range b).flatMap (grp B K)).length

/-- Each row's offset and length in the blob, from offset `s`. -/
def rowsK : Nat → List Path → List Nat
  | _, [] => []
  | s, p :: K => s :: (keyB p).length :: rowsK (s + (keyB p).length) K

/-- The key blob. -/
def blobK (K : List Path) : List UInt8 := K.flatMap keyB

/-- The key table's cells. -/
def keyCells (B : Nat) (K : List Path) : List Nat :=
  B :: ((List.range (B + 1)).map (startB B K) ++ rowsK 0 (groupB B K))

/-! ## Reading -/

/-- Scan rows `r, r+1, …` (`n` of them) for key bytes `q`. -/
def scanK (cell : Nat → Nat) (kb : Mmap) (q : ByteArray) (base : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | r, n + 1 => if kb.eqAt (cell (base + 2 * r)) (cell (base + 2 * r + 1)) q then some r
      else scanK cell kb q base (r + 1) n

/-- **The row of path `p`**, through the key table `cm` and the key blob `kb`. -/
def keyM (cm kb : Mmap) (p : Path) : Option Nat :=
  let B := cellM cm 0
  if B = 0 then none else
  let h := bkt B p
  let s := cellM cm (1 + h)
  scanK (cellM cm) kb (keyB p).toByteArray (B + 2) s (cellM cm (2 + h) - s)

/-- **Read 3: the writers of `p`**, through the key, span and writers tables. -/
def writersM (cm kb dx ex : Mmap) (p : Path) : List ChangeId :=
  match keyM cm kb p with
  | some r => depsAtM dx ex r
  | none => []

/-! ## The scan -/

theorem scanK_some (cell : Nat → Nat) (kb : Mmap) (q : ByteArray) (base : Nat) :
    ∀ (n r r' : Nat), scanK cell kb q base r n = some r' →
      r ≤ r' ∧ r' < r + n ∧ kb.eqAt (cell (base + 2 * r')) (cell (base + 2 * r' + 1)) q = true
  | 0, _, _, h => by cases h
  | n + 1, r, r', h => by
    unfold scanK at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, by omega, by assumption⟩
    · obtain ⟨h1, h2, h3⟩ := scanK_some cell kb q base n (r + 1) r' h
      exact ⟨by omega, by omega, h3⟩

theorem scanK_none (cell : Nat → Nat) (kb : Mmap) (q : ByteArray) (base : Nat) :
    ∀ (n r : Nat), scanK cell kb q base r n = none →
      ∀ r', r ≤ r' → r' < r + n → kb.eqAt (cell (base + 2 * r')) (cell (base + 2 * r' + 1)) q = false
  | 0, _, _, _, _, h2 => absurd h2 (by omega)
  | n + 1, r, h, r', h1, h2 => by
    unfold scanK at h
    split at h
    · cases h
    · rcases Nat.lt_or_ge r r' with hl | hl
      · exact scanK_none cell kb q base n (r + 1) h r' hl (by omega)
      · have e : r' = r := by omega
        subst e
        rename_i hne
        exact Bool.eq_false_iff.mpr hne

/-! ## The layout -/

theorem flatMap_range_split {β : Type} (f : Nat → List β) {h : Nat} :
    ∀ {n : Nat}, h < n → ∃ X, (List.range n).flatMap f = (List.range h).flatMap f ++ f h ++ X
  | 0, hh => absurd hh (Nat.not_lt_zero _)
  | n + 1, hh => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge h n with hl | hl
    · obtain ⟨X, hX⟩ := flatMap_range_split f hl
      exact ⟨X ++ f n, by rw [hX]; simp⟩
    · have e : h = n := by omega
      subst e
      exact ⟨[], by simp⟩

theorem startB_succ (B : Nat) (K : List Path) (b : Nat) :
    startB B K (b + 1) = startB B K b + (grp B K b).length := by
  unfold startB; rw [List.range_succ, List.flatMap_append]; simp

/-- Row `startB h + j` is key `j` of bucket `h`. -/
theorem groupB_get (B : Nat) (K : List Path) {h : Nat} (hh : h < B) {j : Nat}
    (hj : j < (grp B K h).length) :
    (groupB B K)[startB B K h + j]? = some (grp B K h)[j] := by
  obtain ⟨X, hX⟩ := flatMap_range_split (grp B K) hh
  unfold groupB startB
  rw [hX, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]
  exact List.getElem?_eq_getElem hj

theorem startB_le (B : Nat) (K : List Path) {h : Nat} (hh : h < B) :
    startB B K (h + 1) ≤ (groupB B K).length := by
  rcases Nat.lt_or_ge (h + 1) B with hl | hl
  · obtain ⟨X, hX⟩ := flatMap_range_split (grp B K) hl
    unfold groupB startB; rw [hX]; simp
  · have e : h + 1 = B := by omega
    rw [e]; exact Nat.le_refl _

theorem mem_grp {B : Nat} {K : List Path} {p : Path} (hp : p ∈ K) : p ∈ grp B K (bkt B p) := by
  unfold grp; simp [hp]

theorem mem_of_grp {B : Nat} {K : List Path} {p : Path} {b : Nat} (hp : p ∈ grp B K b) :
    p ∈ K ∧ bkt B p = b := by
  unfold grp at hp; simpa using hp

theorem rowsK_length : ∀ (s : Nat) (K : List Path), (rowsK s K).length = 2 * K.length
  | _, [] => rfl
  | s, p :: K => by simp only [rowsK, List.length_cons, rowsK_length]; omega

theorem rowsK_get : ∀ (s : Nat) (K : List Path) (r : Nat) (hr : r < K.length),
    (rowsK s K)[2 * r]? = some (s + (blobK (K.take r)).length) ∧
      (rowsK s K)[2 * r + 1]? = some (keyB K[r]).length
  | _, [], _, hr => absurd hr (Nat.not_lt_zero _)
  | s, p :: K, 0, _ => by simp [rowsK, blobK]
  | s, p :: K, r + 1, hr => by
    obtain ⟨h1, h2⟩ := rowsK_get (s + (keyB p).length) K r (by simpa using hr)
    refine ⟨?_, ?_⟩
    · rw [show 2 * (r + 1) = 2 * r + 2 by omega]
      simp only [rowsK, List.getElem?_cons_succ, h1, blobK, List.take_succ_cons,
        List.flatMap_cons, List.length_append]
      congr 1; omega
    · rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by omega]
      simp only [rowsK, List.getElem?_cons_succ, h2, List.getElem_cons_succ]

theorem blobK_slice (K : List Path) (r : Nat) (hr : r < K.length) :
    ((blobK K).drop (blobK (K.take r)).length).take (keyB K[r]).length = keyB K[r] := by
  have e : blobK K = blobK (K.take r) ++ (keyB K[r] ++ blobK (K.drop (r + 1))) := by
    conv => lhs; rw [← List.take_append_drop r K]
    rw [List.drop_eq_getElem_cons hr]
    unfold blobK
    rw [List.flatMap_append, List.flatMap_cons]
  rw [e, List.drop_left, List.take_left]

theorem keyCells_B (B : Nat) (K : List Path) : (keyCells B K)[0]? = some B := rfl

theorem keyCells_start (B : Nat) (K : List Path) {b : Nat} (hb : b ≤ B) :
    (keyCells B K)[1 + b]? = some (startB B K b) := by
  unfold keyCells
  rw [show 1 + b = b + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_map, List.getElem?_range (show b < B + 1 by omega)]

theorem keyCells_row (B : Nat) (K : List Path) (i : Nat) :
    (keyCells B K)[B + 2 + i]? = (rowsK 0 (groupB B K))[i]? := by
  unfold keyCells
  rw [show B + 2 + i = (B + 1 + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp)]
  simp

/-! ## Reading the key table -/

/-- What `cellM` reads from a key table: the cell, when it is in the table. -/
theorem cellM_of {cm : Mmap} {cs : List Nat} (hc : cm.model = encTM tabMagic cs) (hf : Fits cs)
    {c v : Nat} (h : cs[c]? = some v) : cellM cm c = v := by
  have hl : c < cs.length := by
    rcases Nat.lt_or_ge c cs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  unfold cellM Mmap.u64
  rw [hc, encTM_cell _ hf hl]
  exact Option.some_inj.1 ((List.getElem?_eq_getElem hl).symm.trans h)

/-- Row `r`'s key bytes compare equal to `q` exactly when `q` is that row's key. -/
theorem eqAt_row {cm kb : Mmap} {B : Nat} {K : List Path} (hc : cm.model = encTM tabMagic (keyCells B K))
    (hk : kb.model = (blobK (groupB B K)).toByteArray) (hf : Fits (keyCells B K))
    {r : Nat} (hr : r < (groupB B K).length) (q : Path) :
    kb.eqAt (cellM cm (B + 2 + 2 * r)) (cellM cm (B + 2 + 2 * r + 1)) (keyB q).toByteArray = true ↔
      (groupB B K)[r] = q := by
  obtain ⟨h1, h2⟩ := rowsK_get 0 (groupB B K) r hr
  rw [Nat.zero_add] at h1
  rw [cellM_of hc hf ((keyCells_row B K _).trans h1),
    cellM_of hc hf (by rw [show B + 2 + 2 * r + 1 = B + 2 + (2 * r + 1) by omega]; exact (keyCells_row B K _).trans h2),
    Mmap.eqAt_iff]
  unfold Mmap.slice
  rw [hk, ByteArray.eq_iff_toList, BA.toList_extract, BA.toList_toByteArray, BA.toList_toByteArray,
    Nat.add_sub_cancel_left, blobK_slice _ r hr]
  exact ⟨keyB_inj, fun e => e ▸ rfl⟩

theorem bkt_lt {B : Nat} (hB : 0 < B) (p : Path) : bkt B p < B := Nat.mod_lt _ hB

/-- The bucket bounds as read. -/
theorem keyM_bounds {cm : Mmap} {B : Nat} {K : List Path} (hc : cm.model = encTM tabMagic (keyCells B K))
    (hf : Fits (keyCells B K)) (hB : 0 < B) (p : Path) :
    cellM cm 0 = B ∧ cellM cm (1 + bkt B p) = startB B K (bkt B p) ∧
      cellM cm (2 + bkt B p) = startB B K (bkt B p) + (grp B K (bkt B p)).length := by
  have hh := bkt_lt hB p
  have e0 := cellM_of hc hf (keyCells_B B K)
  have e1 := cellM_of hc hf (keyCells_start B K (b := bkt B p) (by omega))
  have e2 := cellM_of hc hf (keyCells_start B K (b := bkt B p + 1) (by omega))
  rw [show 1 + (bkt B p + 1) = 2 + bkt B p by omega, startB_succ] at e2
  exact ⟨e0, e1, e2⟩

theorem keyM_some {cm kb : Mmap} {B : Nat} {K : List Path} (hc : cm.model = encTM tabMagic (keyCells B K))
    (hk : kb.model = (blobK (groupB B K)).toByteArray) (hf : Fits (keyCells B K)) (hB : 0 < B)
    {p : Path} {r : Nat} (h : keyM cm kb p = some r) :
    ∃ hr : r < (groupB B K).length, (groupB B K)[r] = p := by
  obtain ⟨e0, e1, e2⟩ := keyM_bounds hc hf hB p
  unfold keyM at h
  simp only [e0, Nat.ne_of_gt hB, ↓reduceIte, e1, e2, Nat.add_sub_cancel_left] at h
  obtain ⟨h1, h2, h3⟩ := scanK_some _ _ _ _ _ _ _ h
  have hhb := bkt_lt hB p
  have hr : r < (groupB B K).length :=
    Nat.lt_of_lt_of_le (by rw [startB_succ]; omega) (startB_le B K hhb)
  exact ⟨hr, (eqAt_row hc hk hf hr p).1 h3⟩

theorem keyM_none {cm kb : Mmap} {B : Nat} {K : List Path} (hc : cm.model = encTM tabMagic (keyCells B K))
    (hk : kb.model = (blobK (groupB B K)).toByteArray) (hf : Fits (keyCells B K)) (hB : 0 < B)
    {p : Path} (h : keyM cm kb p = none) : p ∉ K := by
  intro hp
  obtain ⟨e0, e1, e2⟩ := keyM_bounds hc hf hB p
  unfold keyM at h
  simp only [e0, Nat.ne_of_gt hB, ↓reduceIte, e1, e2, Nat.add_sub_cancel_left] at h
  obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem (mem_grp (B := B) hp)
  have hg := groupB_get B K (bkt_lt hB p) hj
  have hr : startB B K (bkt B p) + j < (groupB B K).length := by
    rcases Nat.lt_or_ge (startB B K (bkt B p) + j) (groupB B K).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hg; cases hg
  have hq : (groupB B K)[startB B K (bkt B p) + j] = p :=
    (Option.some_inj.1 ((List.getElem?_eq_getElem hr).symm.trans hg)).trans hjp
  have := scanK_none _ _ _ _ _ _ h (startB B K (bkt B p) + j) (by omega) (by omega)
  rw [(eqAt_row hc hk hf hr p).2 hq] at this
  cases this

/-! ## Writers -/

/-- Each row's writers, keyed by row number. -/
def wList (W : Std.HashMap Path (List ChangeId)) (K : List Path) : List (ChangeId × List ChangeId) :=
  K.zipIdx.map fun x => (x.2, W.getD x.1 [])

theorem wList_find (W : Std.HashMap Path (List ChangeId)) :
    ∀ (K : List Path) (k r : Nat) (hr : r < K.length),
      (((K.zipIdx k).map fun x => (x.2, W.getD x.1 [])).find? (·.1 == k + r)).map (·.2) =
        some (W.getD K[r] [])
  | [], _, _, hr => absurd hr (Nat.not_lt_zero _)
  | p :: K, k, 0, _ => by simp
  | p :: K, k, r + 1, hr => by
    have := wList_find W K (k + 1) r (by simpa using hr)
    simp only [List.zipIdx_cons, List.map_cons, List.find?_cons]
    have hne : (k == k + (r + 1)) = false := by simp
    simp only [hne, List.getElem_cons_succ]
    rw [show k + (r + 1) = k + 1 + r by omega]
    exact this

/-- The four tables written from `W` with `B` buckets: key cells, key blob, span
rows, writer cells. -/
def writersTabs (W : Std.HashMap Path (List ChangeId)) (B : Nat) :
    List Nat × List UInt8 × List (ChangeId × Nat × Nat) × List Nat :=
  let K := groupB B W.keys
  (keyCells B W.keys, blobK K, spanRows 0 (wList W K), flatDeps (wList W K))

/-- **The writers of `p` through the mapped tables are `W`'s.** -/
theorem writersM_eq {cm kb dx ex : Mmap} {W : Std.HashMap Path (List ChangeId)} {B : Nat} (hB : 0 < B)
    (hc : cm.model = encTM tabMagic (writersTabs W B).1)
    (hk : kb.model = (writersTabs W B).2.1.toByteArray)
    (hd : dx.model = encIx (writersTabs W B).2.2.1)
    (he : ex.model = encTM tabMagic (writersTabs W B).2.2.2)
    (hfc : Fits (writersTabs W B).1) (hfd : Fits (ixCells (writersTabs W B).2.2.1))
    (hnd : (ixCells (writersTabs W B).2.2.1).length < 256 ^ 8) (hfe : Fits (writersTabs W B).2.2.2)
    (p : Path) : writersM cm kb dx ex p = W.getD p [] := by
  simp only [writersTabs] at hc hk hd he hfc hfd hnd hfe
  unfold writersM
  cases h : keyM cm kb p with
  | some r =>
    obtain ⟨hr, hp⟩ := keyM_some hc hk hfc hB h
    simp only
    rw [depsAtM_eq hd he hfd hnd hfe r]
    unfold wList
    have := wList_find W (groupB B W.keys) 0 r hr
    rw [Nat.zero_add] at this
    rw [this, Option.getD_some, hp]
  | none =>
    have hp := keyM_none hc hk hfc hB h
    simp only
    rw [Std.HashMap.getD_eq_fallback]
    intro hm
    exact hp (Std.HashMap.mem_keys.2 hm)

/-- **Written from the store**, the mapped writers are the loaded state's. -/
theorem writersM_load {ob lb : ByteArray} {st : FState} (hl : FState.loadB ob lb = .ok st)
    {cm kb dx ex : Mmap} {B : Nat} (hB : 0 < B)
    (hc : cm.model = encTM tabMagic (writersTabs (writersD ob (ixL ob lb)) B).1)
    (hk : kb.model = (writersTabs (writersD ob (ixL ob lb)) B).2.1.toByteArray)
    (hd : dx.model = encIx (writersTabs (writersD ob (ixL ob lb)) B).2.2.1)
    (he : ex.model = encTM tabMagic (writersTabs (writersD ob (ixL ob lb)) B).2.2.2)
    (hfc : Fits (writersTabs (writersD ob (ixL ob lb)) B).1)
    (hfd : Fits (ixCells (writersTabs (writersD ob (ixL ob lb)) B).2.2.1))
    (hnd : (ixCells (writersTabs (writersD ob (ixL ob lb)) B).2.2.1).length < 256 ^ 8)
    (hfe : Fits (writersTabs (writersD ob (ixL ob lb)) B).2.2.2) (p : Path) :
    writersM cm kb dx ex p = (writersIx st).getD p [] := by
  rw [writersM_eq hB hc hk hd he hfc hfd hnd hfe p, writersD_eq hl]

/-! ## Writing the tables in linear time -/

/-- The buckets, each key hashed once. -/
def grpArr (B : Nat) (K : List Path) : Array (List Path) :=
  K.foldr (fun p a => a.modify (bkt B p) (p :: ·)) (Array.replicate B [])

theorem grpArr_size (B : Nat) : ∀ K : List Path, (grpArr B K).size = B
  | [] => by simp [grpArr]
  | p :: K => by
    have := grpArr_size B K
    unfold grpArr at this ⊢
    rw [List.foldr_cons, Array.size_modify, this]

theorem grpArr_get (B : Nat) : ∀ (K : List Path) (b : Nat), b < B → (grpArr B K)[b]?.getD [] = grp B K b
  | [], b, hb => by simp [grpArr, grp, hb]
  | p :: K, b, hb => by
    have ih := grpArr_get B K b hb
    have hs := grpArr_size B K
    unfold grpArr at ih hs ⊢
    rw [List.foldr_cons, Array.getElem?_modify]
    unfold grp at ih ⊢
    rw [List.filter_cons]
    by_cases h : bkt B p = b
    · subst h
      have hb' : bkt B p < (List.foldr (fun p a => a.modify (bkt B p) (p :: ·)) (Array.replicate B []) K).size := by
        rw [hs]; exact hb
      simp only [beq_self_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hb', Option.map_some,
        Option.getD_some]
      rw [Array.getElem?_eq_getElem hb', Option.getD_some] at ih
      rw [ih]
    · have hne : (bkt B p == b) = false := by simp [h]
      simp only [h, ↓reduceIte, hne, Bool.false_eq_true]
      exact ih

/-- Bucket starts from the bucket lengths. -/
def prefixLens : Nat → List (List Path) → List Nat
  | s, [] => [s]
  | s, g :: G => s :: prefixLens (s + g.length) G

theorem prefixLens_get : ∀ (s : Nat) (G : List (List Path)) (b : Nat), b ≤ G.length →
    (prefixLens s G)[b]? = some (s + (G.take b).flatten.length)
  | s, [], 0, _ => by simp [prefixLens]
  | s, [], b + 1, h => absurd h (by simp)
  | s, g :: G, 0, _ => by simp [prefixLens]
  | s, g :: G, b + 1, h => by
    simp only [prefixLens, List.getElem?_cons_succ, List.take_succ_cons, List.flatten_cons,
      List.length_append]
    rw [prefixLens_get (s + g.length) G b (by simpa using h)]
    congr 1; omega

theorem prefixLens_length : ∀ (s : Nat) (G : List (List Path)), (prefixLens s G).length = G.length + 1
  | _, [] => rfl
  | s, g :: G => by simp [prefixLens, prefixLens_length]

/-- The key cells, computed in time linear in the keys. -/
def keyCellsF (B : Nat) (K : List Path) : List Nat :=
  let A := grpArr B K
  let G := (List.range B).map fun b => A[b]?.getD []
  B :: (prefixLens 0 G ++ rowsK 0 G.flatten)

theorem groups_eq (B : Nat) (K : List Path) :
    ((List.range B).map fun b => (grpArr B K)[b]?.getD []) = (List.range B).map (grp B K) :=
  List.map_congr_left fun b hb => grpArr_get B K b (List.mem_range.1 hb)

theorem groupB_eq (B : Nat) (K : List Path) :
    ((List.range B).map fun b => (grpArr B K)[b]?.getD []).flatten = groupB B K := by
  rw [groups_eq]; unfold groupB; rw [List.flatMap_def]

theorem keyCellsF_eq (B : Nat) (K : List Path) : keyCellsF B K = keyCells B K := by
  unfold keyCellsF keyCells
  simp only
  rw [groupB_eq, groups_eq]
  congr 2
  apply List.ext_getElem?
  intro b
  rcases Nat.lt_or_ge b (B + 1) with hb | hb
  · rw [prefixLens_get 0 _ b (by simp; omega), List.getElem?_map, List.getElem?_range hb]
    simp only [Option.map_some, Nat.zero_add, startB]
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega), List.flatMap_def]
  · rw [List.getElem?_eq_none (by rw [prefixLens_length]; simpa using hb),
      List.getElem?_eq_none (by simpa using hb)]

/-- The four tables, computed in linear time: `writersTabs` (`writersTabsF_eq`). -/
def writersTabsF (W : Std.HashMap Path (List ChangeId)) (B : Nat) :
    List Nat × List UInt8 × List (ChangeId × Nat × Nat) × List Nat :=
  let K := ((List.range B).map fun b => (grpArr B W.keys)[b]?.getD []).flatten
  (keyCellsF B W.keys, blobK K, spanRows 0 (wList W K), flatDeps (wList W K))

theorem writersTabsF_eq (W : Std.HashMap Path (List ChangeId)) (B : Nat) :
    writersTabsF W B = writersTabs W B := by
  unfold writersTabsF writersTabs
  rw [keyCellsF_eq, groupB_eq]

end Mochi.Disk
