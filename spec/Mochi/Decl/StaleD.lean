import Mochi.Decl.Edge
import Mochi.Impl.Agent.SpanStore

/-!
# C25 P2: the stale flag per declaration (`StaleD`)

`docs/proof-plan-c25.md`. Decided (C25-D1): for a Lean file the parser
handles, a landing's stale flag is per declaration; every other path it read
keeps the per-path flag.

* A **declaration read** (`DRead`) names the file key, the declaration's first
  and last line (`a`, `b`) and its span (the lines `land` reads for it).
* `touchedAt k a b c`: the span atoms change `c`'s line ops at key `k` touch,
  with P1's edge rule (`edgeAtoms`).
* `StaleD S M c L D`: a landed change `c` did not see wrote a path `c` read
  that is not in `L` (the parsed Lean files), or touched a line of the span of
  a declaration read of `D` at its file.

**Through the engine, unchanged.** `fpChangeD` maps a change to a footprint
change over `fpReg` (`Impl/Agent/Decls.lean`). Its writes are a path key per
path it writes and a tagged key per atom its line ops delete (`d`), insert
(`i`) or anchor on above (`u`) or below (`v`), with the file key. A reader of a
declaration reads every key of its span's atoms except `v` at `a` and `u` at
`b`. `declFlagsD_ok`: the engine's flags are `FlagsOK` for the footprint
repository and stale iff `StaleD`.

* `staleD_le`: `StaleD → Stale` when every declaration read is at a path `c`
  read. It never flags a landing that is not stale today.
* `land_declS1_of_not_staleD` and `land_decl_same_blockD`: on stores `mochi`
  builds, if the landing is not `StaleD`, every declaration read is the same
  block on `main` (as `land_decl_same_block`, with the edge rule).

Brute force first: `tools/decl_staleD_check.py`, 8 seeds × 100k histories of
1-3 files: 112,129 landings, 0 failures of the encoding, of `staleD_le` and of
soundness; 24,586 landings are path-stale and not `StaleD` (what this
removes). Mutants: keys without the file (2,654 encoding failures) and reading
a declaration's live lines instead of its span (125 soundness failures).
-/

namespace Mochi.Decl

open Mochi.Impl Mochi.Impl.Agent Mochi.Lines
open Mochi.Impl.LinesS Mochi.Impl.BuiltInv Mochi.Impl.BuiltBase Mochi.Impl.EStore

/-! ## The spec -/

/-- A declaration read: its file key, its first and last line, its span. -/
structure DRead where
  key : Path
  a : Nat
  b : Nat
  span : List Nat

/-- The span atoms `c`'s line ops at key `k` touch (edge rule). -/
def touchedAt (k : Path) (a b : Nat) (c : Change R) : List Nat :=
  (lopsAt c k).flatMap (edgeAtoms a b)

/-- **The stale flag per declaration.** -/
def StaleD (S : List (Change R)) (M : List ChangeId) (c : Change R) (L : List Path)
    (D : List DRead) : Prop :=
  ∃ c' ∈ (⟨S, M⟩ : Mochi.Repo R).landed, ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧
    ((∃ p ∈ c.reads, p ∉ L ∧ p ∈ c'.writes) ∨
      ∃ r ∈ D, ∃ y ∈ r.span, y ∈ touchedAt r.key r.a r.b c')

/-! ## Footprints -/

def pathKey (p : Path) : Path := "p" :: p

def tagKey (t : String) (x : Nat) (k : Path) : Path := t :: toString x :: k

def anchorKeys (t : String) (k : Path) : Anchor → List Path
  | .atom x => [tagKey t x k]
  | _ => []

/-- The keys one line op at key `k` writes. -/
def opKeys (k : Path) (o : Lines.Op) : List Path :=
  match o.raw with
  | .del x => [tagKey "d" x k]
  | .ins u v => tagKey "i" o.id k :: (anchorKeys "u" k u ++ anchorKeys "v" k v)

/-- The keys a declaration read reads. -/
def rdKeys (r : DRead) : List Path :=
  r.span.flatMap fun y => [tagKey "d" y r.key, tagKey "i" y r.key] ++
    (if y = r.b then [] else [tagKey "u" y r.key]) ++ (if y = r.a then [] else [tagKey "v" y r.key])

def wKeys (c : Change R) : List Path :=
  c.writes.map pathKey ++ c.writes.flatMap fun k => (lopsAt c k).flatMap (opKeys k)

def rKeys (L : List Path) (D : List DRead) (c : Change R) : List Path :=
  (c.reads.filter fun p => decide (p ∉ L)).map pathKey ++ D.flatMap rdKeys

def fpChangeD (L : List Path) (D : List DRead) (c : Change R) : Change fpReg :=
  ⟨c.id, c.deps, (wKeys c).map fun k => (⟨k, ()⟩ : Edit fpReg), rKeys L D c, c.info⟩

/-- The footprint store: every change writes its keys; only `c` reads. -/
def fpStoreD (S : List (Change R)) (c : Change R) (L : List Path) (D : List DRead) :
    List (Change fpReg) :=
  S.map fun d => if d.id = c.id then fpChangeD L D d else fpChangeD [] [] d

/-- The per-declaration flags of landing `c` (in `S`) on `M`, from the engine. -/
def declFlagsD (S : List (Change R)) (M : List ChangeId) (c : Change R) (L : List Path)
    (D : List DRead) : Except Err (List Flag) :=
  Generic.landFlags fpB (fpStoreD S c L D) M (fpChangeD L D c)

/-! ## Keys -/

theorem tagKey_inj {t t' : String} {x x' : Nat} {k k' : Path} (h : tagKey t x k = tagKey t' x' k') :
    t = t' ∧ x = x' ∧ k = k' := by
  simp only [tagKey, List.cons.injEq] at h
  exact ⟨h.1, Nat.repr_injective h.2.1, h.2.2⟩

theorem pathKey_ne_tagKey {p : Path} {t : String} {x : Nat} {k : Path}
    (ht : t ≠ "p") : pathKey p ≠ tagKey t x k := by
  intro h
  simp only [pathKey, tagKey, List.cons.injEq] at h
  exact ht h.1.symm

theorem mem_opKeys {k : Path} {o : Lines.Op} {key : Path} (h : key ∈ opKeys k o) :
    ∃ t x, key = tagKey t x k ∧ t ≠ "p" ∧ x ∈ opAtoms o ∧
      (t = "u" → ∃ v, o.raw = .ins (.atom x) v) ∧ (t = "v" → ∃ u, o.raw = .ins u (.atom x)) := by
  unfold opKeys at h
  cases hr : o.raw with
  | del z =>
    rw [hr] at h
    simp only [List.mem_singleton] at h
    exact ⟨"d", z, h, by decide, by simp [opAtoms, hr], by simp, by simp⟩
  | ins u v =>
    rw [hr] at h
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact ⟨"i", o.id, h, by decide, by simp [opAtoms, hr], by simp, by simp⟩
    · cases u with
      | atom x =>
        simp only [anchorKeys, List.mem_singleton] at h
        exact ⟨"u", x, h, by decide, by simp [opAtoms, hr, anchorAtoms], fun _ => ⟨v, rfl⟩, by simp⟩
      | _ => simp [anchorKeys] at h
    · cases v with
      | atom x =>
        simp only [anchorKeys, List.mem_singleton] at h
        exact ⟨"v", x, h, by decide, by simp [opAtoms, hr, anchorAtoms], by simp, fun _ => ⟨u, rfl⟩⟩
      | _ => simp [anchorKeys] at h

theorem mem_rdKeys {r : DRead} {key : Path} (h : key ∈ rdKeys r) :
    ∃ t y, key = tagKey t y r.key ∧ t ≠ "p" ∧ y ∈ r.span ∧ (t = "u" → y ≠ r.b) ∧ (t = "v" → y ≠ r.a) ∧
      (t = "d" ∨ t = "i" ∨ t = "u" ∨ t = "v") := by
  unfold rdKeys at h
  obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h
  rcases h with h | h | h | h
  · exact ⟨"d", y, h, by decide, hy, by simp, by simp, by simp⟩
  · exact ⟨"i", y, h, by decide, hy, by simp, by simp, by simp⟩
  · by_cases hb : y = r.b
    · simp [hb] at h
    · simp only [hb, ↓reduceIte, List.mem_singleton] at h
      exact ⟨"u", y, h, by decide, hy, fun _ => hb, by simp, by simp⟩
  · by_cases ha : y = r.a
    · simp [ha] at h
    · simp only [ha, ↓reduceIte, List.mem_singleton] at h
      exact ⟨"v", y, h, by decide, hy, by simp, fun _ => ha, by simp⟩

/-- A tagged key both an op writes and a declaration read reads names a span
atom the op touches under the edge rule, at the read's file. -/
theorem opKeys_rdKeys {k : Path} {o : Lines.Op} {r : DRead} {key : Path}
    (h₁ : key ∈ opKeys k o) (h₂ : key ∈ rdKeys r) :
    k = r.key ∧ ∃ y ∈ r.span, y ∈ edgeAtoms r.a r.b o := by
  obtain ⟨t, x, rfl, -, hx, hu, hv⟩ := mem_opKeys h₁
  obtain ⟨t', y, he, -, hy, hub, hva, ht'⟩ := mem_rdKeys h₂
  obtain ⟨rfl, rfl, rfl⟩ := tagKey_inj he
  refine ⟨rfl, x, hy, ?_⟩
  unfold edgeAtoms
  unfold opAtoms at hx
  cases hr : o.raw with
  | del z => rw [hr] at hx; simpa using hx
  | ins u v =>
    rw [hr] at hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    rcases ht' with rfl | rfl | rfl | rfl
    · obtain ⟨z, hz⟩ : ∃ z, o.raw = .del z := by
        unfold opKeys at h₁; rw [hr] at h₁
        simp only [List.mem_cons, List.mem_append, tagKey, List.cons.injEq] at h₁
        rcases h₁ with h | h | h
        · exact absurd h.1 (by decide)
        · cases u <;> simp [anchorKeys, tagKey] at h
        · cases v <;> simp [anchorKeys, tagKey] at h
      rw [hr] at hz; cases hz
    · unfold opKeys at h₁; rw [hr] at h₁
      simp only [List.mem_cons, List.mem_append, tagKey, List.cons.injEq] at h₁
      rcases h₁ with h | h | h
      · exact .inl (Nat.repr_injective h.2.1)
      · cases u <;> simp [anchorKeys, tagKey] at h
      · cases v <;> simp [anchorKeys, tagKey] at h
    · obtain ⟨v', hv'⟩ := hu rfl
      rw [hr] at hv'; cases hv'
      have hxb : x ≠ r.b := hub rfl
      refine .inr (.inl ?_)
      have : Anchor.atom x ≠ .atom r.b := fun h => hxb (Anchor.atom.inj h)
      simp [this, anchorAtoms]
    · obtain ⟨u', hu'⟩ := hv rfl
      rw [hr] at hu'; cases hu'
      have hxa : x ≠ r.a := hva rfl
      refine .inr (.inr ?_)
      have : Anchor.atom x ≠ .atom r.a := fun h => hxa (Anchor.atom.inj h)
      simp [this, anchorAtoms]

/-- Conversely, a span atom an op at the read's file touches gives a shared key. -/
theorem rdKeys_of_edge {o : Lines.Op} {r : DRead} {y : Nat} (hy : y ∈ r.span)
    (he : y ∈ edgeAtoms r.a r.b o) : ∃ key ∈ opKeys r.key o, key ∈ rdKeys r := by
  have mem : ∀ t, (t = "u" → y ≠ r.b) → (t = "v" → y ≠ r.a) → (t = "d" ∨ t = "i" ∨ t = "u" ∨ t = "v") →
      tagKey t y r.key ∈ rdKeys r := by
    intro t hu hv ht
    unfold rdKeys
    refine List.mem_flatMap.2 ⟨y, hy, ?_⟩
    rcases ht with rfl | rfl | rfl | rfl
    · simp
    · simp
    · have := hu rfl; simp [this]
    · have := hv rfl; simp [this]
  unfold edgeAtoms at he
  cases hr : o.raw with
  | del z =>
    rw [hr] at he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨_, by simp [opKeys, hr], mem "d" (by simp) (by simp) (by simp)⟩
  | ins u v =>
    rw [hr] at he
    simp only [List.mem_cons, List.mem_append] at he
    rcases he with he | he | he
    · subst he
      exact ⟨_, by simp [opKeys, hr], mem "i" (by simp) (by simp) (by simp)⟩
    · split at he
      · cases he
      · next hub =>
        cases u with
        | atom x =>
          simp only [anchorAtoms, List.mem_singleton] at he
          subst he
          refine ⟨tagKey "u" y r.key, by simp [opKeys, hr, anchorKeys], mem "u" (fun _ h => hub ?_) (by simp) (by simp)⟩
          rw [h]
        | _ => simp [anchorAtoms] at he
    · split at he
      · cases he
      · next hva =>
        cases v with
        | atom x =>
          simp only [anchorAtoms, List.mem_singleton] at he
          subst he
          refine ⟨tagKey "v" y r.key, by simp [opKeys, hr, anchorKeys], mem "v" (by simp) (fun _ h => hva ?_) (by simp)⟩
          rw [h]
        | _ => simp [anchorAtoms] at he

theorem lopsAt_writes {c : Change R} {k : Path} {o : Lines.Op} (h : o ∈ lopsAt c k) : k ∈ c.writes := by
  cases k with
  | nil => exact absurd h List.not_mem_nil
  | cons k ks => exact Change.writes_of_opsAt h

theorem fpChangeD_writes (L : List Path) (D : List DRead) (c : Change R) :
    (fpChangeD L D c).writes = wKeys c := by
  simp [fpChangeD, Change.writes, List.map_map, Function.comp_def]

/-- Footprint-stale is exactly `StaleD`. -/
theorem fpStaleD_iff {S : List (Change R)} {M : List ChangeId} {c : Change R} {L : List Path}
    {D : List DRead} :
    Stale (⟨fpStoreD S c L D, M⟩ : Mochi.Repo fpReg) (fpChangeD L D c) ↔ StaleD S M c L D := by
  let f : Change R → Change fpReg := fun d => if d.id = c.id then fpChangeD L D d else fpChangeD [] [] d
  have hid : ∀ d, (f d).id = d.id := fun d => by simp only [f]; split <;> rfl
  have hdp : ∀ d, (f d).deps = d.deps := fun d => by simp only [f]; split <;> rfl
  have hw : ∀ d, (f d).writes = wKeys d := fun d => by
    simp only [f]; split <;> exact fpChangeD_writes _ _ _
  unfold Stale StaleD
  constructor
  · rintro ⟨c', hc', hnp, hne, p, hp, hwr⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨d, Store.mem_landed.2 ⟨hd, by rw [← hid]; exact hcm⟩,
      fun h => hnp (by rw [hid]; exact (inPast_fp hid hdp).2 h), by rw [← hid d]; exact hne, ?_⟩
    rw [hw] at hwr
    simp only [fpChangeD, rKeys, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap] at hp
    unfold wKeys at hwr
    rw [List.mem_append, List.mem_map, List.mem_flatMap] at hwr
    rcases hp with ⟨q, ⟨hq, hqL⟩, rfl⟩ | ⟨r, hr, hk⟩
    · rcases hwr with ⟨q', hq', he⟩ | ⟨k, -, hk⟩
      · simp only [pathKey, List.cons.injEq, true_and] at he
        exact .inl ⟨q, hq, hqL, he ▸ hq'⟩
      · obtain ⟨o, -, ho⟩ := List.mem_flatMap.1 hk
        obtain ⟨t, x, he, ht, -⟩ := mem_opKeys ho
        exact absurd he (pathKey_ne_tagKey ht)
    · obtain ⟨t, y, rfl, ht, -⟩ := mem_rdKeys hk
      rcases hwr with ⟨q', -, he⟩ | ⟨k, -, hk'⟩
      · exact absurd he (pathKey_ne_tagKey ht)
      · obtain ⟨o, ho, hok⟩ := List.mem_flatMap.1 hk'
        obtain ⟨rfl, y', hy', he⟩ := opKeys_rdKeys hok hk
        exact .inr ⟨r, hr, y', hy', List.mem_flatMap.2 ⟨o, ho, he⟩⟩
  · rintro ⟨d, hd, hnp, hne, h⟩
    obtain ⟨hds, hdm⟩ := Store.mem_landed.1 hd
    refine ⟨f d, Store.mem_landed.2 ⟨List.mem_map_of_mem hds, by rw [hid]; exact hdm⟩,
      fun h => hnp (by rw [hid] at h; exact (inPast_fp hid hdp).1 h), by rw [hid]; exact hne, ?_⟩
    rw [hw]
    rcases h with ⟨p, hp, hpL, hpw⟩ | ⟨r, hr, y, hy, ht⟩
    · refine ⟨pathKey p, ?_, ?_⟩
      · simp only [fpChangeD, rKeys, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact .inl ⟨p, ⟨hp, hpL⟩, rfl⟩
      · unfold wKeys; exact List.mem_append_left _ (List.mem_map_of_mem hpw)
    · obtain ⟨o, ho, he⟩ := List.mem_flatMap.1 ht
      obtain ⟨key, hk₁, hk₂⟩ := rdKeys_of_edge hy he
      refine ⟨key, ?_, ?_⟩
      · simp only [fpChangeD, rKeys, List.mem_append, List.mem_flatMap]
        exact .inr ⟨r, hr, hk₂⟩
      · unfold wKeys
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r.key, lopsAt_writes ho,
          List.mem_flatMap.2 ⟨o, ho, hk₁⟩⟩)

/-- **Per-declaration flags are the spec's.** The flags the landing engine
records for `c`'s footprint are `FlagsOK` for the footprint repository, and
`stale` is among them iff `StaleD`. -/
theorem declFlagsD_ok {S : List (Change R)} {M : List ChangeId} {c : Change R} {L : List Path}
    {D : List DRead} {fs : List Flag} (hc : c ∈ S) (h : declFlagsD S M c L D = .ok fs) :
    FlagsOK (⟨fpStoreD S c L D, M⟩ : Mochi.Repo fpReg) (fpChangeD L D c) fs ∧
      (Flag.stale ∈ fs ↔ StaleD S M c L D) := by
  have hcS : fpChangeD L D c ∈ fpStoreD S c L D := List.mem_map.2 ⟨c, hc, by simp⟩
  have ok := Generic.landFlags_ok hcS h
  exact ⟨ok, ok.stale.trans fpStaleD_iff⟩

/-! ## Never more than today -/

/-- **`StaleD` never flags a landing that is not stale per path.** -/
theorem staleD_le {S : List (Change R)} {M : List ChangeId} {c : Change R} {L : List Path}
    {D : List DRead} (hD : ∀ r ∈ D, r.key ∈ c.reads) (h : StaleD S M c L D) :
    Stale (⟨S, M⟩ : Mochi.Repo R) c := by
  obtain ⟨c', hc', hnp, hne, h⟩ := h
  refine ⟨c', hc', hnp, hne, ?_⟩
  rcases h with ⟨p, hp, -, hw⟩ | ⟨r, hr, y, -, ht⟩
  · exact ⟨p, hp, hw⟩
  · obtain ⟨o, ho, -⟩ := List.mem_flatMap.1 ht
    exact ⟨r.key, hD r hr, lopsAt_writes ho⟩

/-! ## Sound: declaration-level S1 -/

/-- `DeclS1Edge` for any `S` given by its ops (a nodup list in any order). -/
theorem declS1_memE (H S : List Lines.Op) (d d' : Lines.Doc) (X : List Lines.OpId) (a b : Nat)
    (hH : Lines.Hist H) (hsub : ∀ o ∈ S, o ∈ H) (hnd : S.Nodup)
    (hdc : ∀ o ∈ S, ∀ p ∈ H, p.id ∈ o.past → p ∈ S)
    (hSd : Lines.SpecDenotes S d) (hHd : Lines.SpecDenotes H d') (ha : X.head? = some a)
    (hb : X.getLast? = some b) (hXi : ∃ i, X = (d.drop i).take X.length)
    (hU : ∀ o ∈ H, o ∉ S → ∀ y, InSpan S X y → y ∉ edgeAtoms a b o) : SameBlock d d' X := by
  let S' := H.filter fun o => decide (o ∈ S)
  have hm : ∀ o, o ∈ S' ↔ o ∈ S := fun o => by
    simp only [S', List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub o h, h⟩⟩
  have hnd' : S'.Nodup := (nodup_of_map (Mochi.Lines.Proof.hist_basic hH).1).sublist List.filter_sublist
  have perm : S'.Perm S := (List.perm_ext_iff_of_nodup hnd' hnd).2 hm
  refine declS1Edge H S' d d' X a b hH List.filter_sublist
    (fun o ho p hp hpo => (hm p).2 (hdc o ((hm o).1 ho) p hp hpo))
    ((Mochi.Impl.Proof.specDenotes_perm perm d).2 hSd) hHd ha hb hXi ?_
  exact fun o ho hoS y hy => hU o ho (fun h => hoS ((hm o).2 h)) y (inSpan_congr hm hy)

/-- `land_declS1` with the edge rule. -/
theorem land_declS1E {s : EStore} (G : Good s) {c : Change R} (hc : c ∈ s.repo.store)
    (hm : c.id ∈ s.repo.main) (f : Nat) {d d' : Lines.Doc}
    (hd : flatten (s.snapAt c.id (fileKey f)).asLines = some d)
    (hd' : flatten (s.head.get (fileKey f)).asLines = some d') {X : List Lines.OpId} {a b : Nat}
    (ha : X.head? = some a) (hb : X.getLast? = some b)
    (hXi : ∃ i, X = (d.drop i).take X.length)
    (hU : ∀ o ∈ (s.head.get (fileKey f)).asLines.ops, o ∉ pastOps s.repo.store c (fileKey f) →
      ∀ y ∈ spanSafe (pastOps s.repo.store c (fileKey f)) X, y ∉ edgeAtoms a b o) :
    SameBlock d d' X := by
  have hH := G.histH f
  have hS := G.histS c.id hm f
  have memS : ∀ o, o ∈ (s.snapAt c.id (fileKey f)).asLines.ops ↔ o ∈ pastOps s.repo.store c (fileKey f) :=
    fun o => mem_snap_past G.run hc hm "f" [toString f] o
  have hidsH := (Mochi.Lines.Proof.hist_basic hH).1
  refine declS1_memE _ _ d d' X a b hH (G.sinv.subL c.id (fileKey f))
    (nodup_of_map (Mochi.Lines.Proof.hist_basic hS).1)
    ?_ ((flatten_spec (G.snapInv c.id _) hS d).1 hd) ((flatten_spec (G.sinv.inv _) hH d').1 hd') ha hb hXi ?_
  · intro o ho p hp hpo
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 ((Mochi.Lines.Proof.hist_basic hS).2.1 o ho p.id hpo)
    have : q = p := Mochi.Impl.Proof.eq_of_id_eq hidsH (G.sinv.subL c.id _ q hq) hp hqe
    exact this ▸ hq
  · intro o ho hoS y hy
    exact hU o ho (fun h => hoS ((memS o).2 h)) y (spanSafe_covers memS hy)

/-- **Not `StaleD` gives declaration-level S1.** On a store built by `mochi`,
let `c` be landed and `M'` hold every other landed change. For a declaration
read `r ∈ D` at file `f`, with ends those of the block `X` of `c`'s document
and a span covering what `land` reads for `X`: if the landing is not
`StaleD`, `X` is the same block on `main`. -/
theorem land_declS1_of_not_staleD {s : EStore} (G : Good s) {c : Change R} (hc : c ∈ s.repo.store)
    (hm : c.id ∈ s.repo.main) {M' : List ChangeId} (hM : ∀ i ∈ s.repo.main, i ≠ c.id → i ∈ M')
    (f : Nat) {d d' : Lines.Doc}
    (hd : flatten (s.snapAt c.id (fileKey f)).asLines = some d)
    (hd' : flatten (s.head.get (fileKey f)).asLines = some d') {X : List Lines.OpId}
    (hXi : ∃ i, X = (d.drop i).take X.length) {L : List Path} {D : List DRead} {r : DRead}
    (hr : r ∈ D) (hk : r.key = fileKey f) (ha : X.head? = some r.a) (hb : X.getLast? = some r.b)
    (hR : ∀ y ∈ spanSafe (pastOps s.repo.store c (fileKey f)) X, y ∈ r.span)
    (hns : ¬ StaleD s.repo.store M' c L D) : SameBlock d d' X := by
  refine land_declS1E G hc hm f hd hd' ha hb hXi fun o ho hop y hy hyo => hns ?_
  obtain ⟨c', hc', hcm, ho'⟩ := G.headL "f" [toString f] o ho
  have hne : c'.id ≠ c.id := fun h => hop (mem_pastOps.2 ⟨c', hc', .inl h, ho'⟩)
  have hnp : ¬ InPast s.repo.store c.id c'.id := fun h => hop (mem_pastOps.2 ⟨c', hc', .inr h, ho'⟩)
  refine ⟨c', Store.mem_landed.2 ⟨hc', hM _ hcm hne⟩, hnp, hne, .inr ⟨r, hr, y, hR y hy, ?_⟩⟩
  rw [hk]
  exact List.mem_flatMap.2 ⟨o, ho', hyo⟩

/-! ## End to end, with C9's declarations -/

/-- The file key `land` reads for path `p` in `c`'s view (`spanOf`'s lookup). -/
def keyOf (st : Fast.FState) (c : Change R) (p : List String) : Option Path :=
  let tops := ((st.changeView c.id).get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t => ((liveFiles tops t).find? (·.2 == p)).map fun x => fileKey x.1

theorem keyOf_file {st : Fast.FState} {c : Change R} {t : List (Tree.Inode × Tree.Loc)}
    (ht : TreeK.flatten ⟨((st.changeView c.id).get treePath).treeOps.toList⟩ = some t)
    {f : Tree.Inode} {p : List String}
    (hf : (f, p) ∈ liveFiles ((st.changeView c.id).get treePath).treeOps.toList t) :
    keyOf st c p = some (fileKey f) := by
  unfold keyOf
  dsimp only
  rw [ht]
  dsimp only
  cases hfind : (liveFiles ((st.changeView c.id).get treePath).treeOps.toList t).find? (·.2 == p) with
  | none =>
    exact absurd (List.find?_eq_none.1 hfind (f, p) hf) (by simp)
  | some x =>
    have hx := List.mem_of_find?_eq_some hfind
    have hxp : x.2 = p := by simpa using List.find?_some hfind
    have := liveFiles_path_unique ht _ hx hf hxp
    subst this
    rfl

/-- **The per-declaration stale flag gives declaration-level S1, end to end.**
On a store built by `mochi` (`Good`), simulated by the fast store `land` reads,
let `c` be landed and `Dc` a declaration of C9's index of `c`'s view. Let `r`
be a declaration read at `Dc`'s file (`keyOf`), with `Dc`'s first and last
line and a span covering `spanOf st c Dc.path Dc.ids`. If the landing is not
`StaleD` against every other landed change, `Dc`'s lines are the same block on
`main` wherever `main`'s file is clean. -/
theorem land_decl_same_blockD {s : EStore} (G : Good s) {st : Fast.FState} (I : st.Inv)
    (hr : st.SRel s) {c : Change R} (hc : c ∈ s.repo.store) (hm : c.id ∈ s.repo.main)
    {Dc : Mochi.Search.Decl} (hD : Dc ∈ (Mochi.Search.fastSource st (st.changeView c.id)).decls)
    {L : List Path} {D : List DRead} {r : DRead} (hrD : r ∈ D)
    (hk : keyOf st c Dc.path = some r.key)
    (ha : Dc.ids.head? = some r.a) (hb : Dc.ids.getLast? = some r.b)
    (hR : ∀ y ∈ spanOf st c Dc.path Dc.ids, y ∈ r.span)
    (hns : ¬ StaleD (storeOf st) ((mainOf st).filter (· != c.id)) c L D) :
    ∃ f d, flatten (s.snapAt c.id (fileKey f)).asLines = some d ∧
      ∀ d', flatten (s.head.get (fileKey f)).asLines = some d' → SameBlock d d' Dc.ids := by
  unfold Mochi.Search.Source.decls at hD
  obtain ⟨⟨p, ls⟩, hfile, hD⟩ := List.mem_flatMap.1 hD
  simp only at hD
  split at hD
  case isFalse => cases hD
  change (p, ls) ∈ Mochi.Search.fastFiles (st.changeView c.id) at hfile
  unfold Mochi.Search.fastFiles at hfile
  dsimp only at hfile
  cases ht : TreeK.flatten ⟨((st.changeView c.id).get treePath).treeOps.toList⟩ with
  | none => rw [ht] at hfile; cases hfile
  | some t =>
    rw [ht] at hfile
    obtain ⟨⟨f, p0⟩, hlive, hfl⟩ := List.mem_filterMap.1 hfile
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hfl
    obtain ⟨ls', hls, rfl, rfl⟩ := hfl
    have hpath : Dc.path = p0 := fileDecls_path hD
    rw [hpath, spanOf_file ht hlive] at hR
    rw [hpath, keyOf_file ht hlive] at hk
    rw [storeOf_srel hr] at hR hns
    obtain ⟨d, hd, -, hi⟩ := decl_block_srel fileDecls_contiguous I hr hls hD
    refine ⟨f, d, hd, fun d' hd' => land_declS1_of_not_staleD G hc hm ?_ f hd hd' hi hrD
      (Option.some.inj hk).symm ha hb hR hns⟩
    intro i hi hic
    rw [hr.main] at hi
    exact List.mem_filter.2 ⟨hi, by simpa using hic⟩

end Mochi.Decl
