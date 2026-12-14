import Mochi.Foot.FlatPrefix
import Mochi.Disk.HeadTab

/-!
# C31-G7-mapped-indexes: the flat prefix table, kept on disk

After the head tree went lazy (`CompactHead`'s `compactHeadTaggedLazy`), the
mapped daemon's parent settles at 384 MB but still touches 2.3 GB once, at the
first publish: `workerFoot`'s `.publish` arm calls `advanceFlatParent`, and with
no previous table `advanceFlatParentRaw` is `some (buildFlatTab R n)` for
`n = R.main.back?` -- the live files at that change and each one's flattened line
ids, 2,423 files on a clone of today's production. The same structure is what
`workspace status` reads per file (`readFilesKeyB`: `readSnap R i (fileKey f)`
and a flatten for each of them), which is its 33 minutes.

So it is kept on disk, beside the writer tables and the head-files table, and
neither the first publish nor a status rebuilds it.

**What makes this provable without a word about hash sets or map equality.**
`TabI`'s payload is a `Std.HashMap`, and a round trip through bytes cannot be an
equality of map *values* -- insertion order is observable. It does not have to
be: what every consumer needs of a table is `TabI.OK`, which is **pointwise** --
`∀ f ids, t.m[f]? = some ids → flatOf st t.c f = some ids`. So the table is read
as rows, built by insertion, and `rowsMap_mem` says every entry it answers with
is one of the rows; a per-row premise -- each row is that change's flattening --
then gives `OK` through `flatFileRd_eq`. The premise is about the bytes on disk
and is the shell's to establish, exactly as `RdTables.Written` is for the writer
tables; nothing about hash maps is assumed.

* `rowsMap`, `rowsMap_mem`, `tabOfRows`, **`tabOfRows_ok`**: a table read from
  rows is `OK` when each row is the change's flattening.
* `flatSavedAt`, `flatSavedAt_tab`, `flatTabOf`, `flatTabOf_eq`,
  `flatTabOf_ok`, `flatTabOf_main`: the canonical build at main's last change --
  `buildFlatTab` with the paths it discards kept -- for the fallback.
* `flatRowsOf`: the rows to write.
* `flatSavedDataB`: the payload. The stamp is `Disk.HeadTreeStamp`, as the
  head-files table's is.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Codec
open Mochi.Remote Mochi.Disk

/-! ## A table read from rows -/

/-- The rows as a map: inserted in the rows' own order. -/
def rowsMap (rows : List (Nat × List Nat)) : Std.HashMap Nat (List Nat) :=
  rows.foldl (fun m r => m.insert r.1 r.2) {}

theorem rowsMap_from : ∀ (rows : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat))
    (f : Nat) (ids : List Nat),
    (rows.foldl (fun m r => m.insert r.1 r.2) m)[f]? = some ids →
      (f, ids) ∈ rows ∨ m[f]? = some ids
  | [], m, f, ids, h => Or.inr h
  | r :: rows, m, f, ids, h => by
    rcases rowsMap_from rows (m.insert r.1 r.2) f ids h with h' | h'
    · exact Or.inl (List.mem_cons_of_mem _ h')
    · rw [Std.HashMap.getElem?_insert] at h'
      cases hf : (r.1 == f) with
      | true =>
        rw [hf] at h'
        simp only [↓reduceIte, Option.some.injEq] at h'
        subst h'
        have : r.1 = f := beq_iff_eq.1 hf
        subst this
        exact Or.inl (by simp)
      | false =>
        rw [hf] at h'
        simp only [Bool.false_eq_true, ↓reduceIte] at h'
        exact Or.inr h'

/-- **Every entry the rows' map answers with is one of the rows.** -/
theorem rowsMap_mem (rows : List (Nat × List Nat)) (f : Nat) (ids : List Nat)
    (h : (rowsMap rows)[f]? = some ids) : (f, ids) ∈ rows := by
  rcases rowsMap_from rows {} f ids h with h' | h'
  · exact h'
  · simp at h'

/-- A table read from rows. -/
def tabOfRows (c : ChangeId) (rows : List (Nat × List Nat)) : TabI := ⟨c, rowsMap rows⟩

/-- **A table read from rows is `OK` when each row is that change's
flattening**, which is the only thing its consumers ask of it. -/
theorem tabOfRows_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (c : ChangeId) (rows : List (Nat × List Nat))
    (h : ∀ f ids, (f, ids) ∈ rows → flatFileRd R c f = some ids) :
    (tabOfRows c rows).OK st := by
  intro f ids hf
  have hr := h f ids (rowsMap_mem rows f ids hf)
  rw [flatFileRd_eq I hR c f] at hr
  exact hr

/-! ## The canonical build at main's last change -/

/-- `buildFlatTab` with the paths it discards kept. -/
structure FlatSaved where
  c : ChangeId
  files : List (Tree.Inode × List String)
  m : Std.HashMap Nat (List Nat)

def FlatSaved.tab (fp : FlatSaved) : TabI := ⟨fp.c, fp.m⟩

def flatSavedAt (R : Rd) (i : ChangeId) : FlatSaved :=
  let tops := (readSnap R i treePath).treeOps.toList
  let files := match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t
  ⟨i, files, KeyEnv.buildMap (flatFileRd R i) (files.map (·.1))⟩

/-- **It is `buildFlatTab`**, which is what the daemon's publish builds. -/
theorem flatSavedAt_tab (R : Rd) (i : ChangeId) :
    (flatSavedAt R i).tab = buildFlatTab R i := rfl

def flatSavedOf (R : Rd) : Option FlatSaved := R.main.back?.map (flatSavedAt R)

/-- The table at main's last change: `advanceFlatParentRaw`'s own build. -/
def flatTabOf (R : Rd) : Option TabI := (flatSavedOf R).map FlatSaved.tab

theorem flatTabOf_eq (R : Rd) : flatTabOf R = R.main.back?.map (buildFlatTab R) := by
  unfold flatTabOf flatSavedOf
  cases R.main.back? with
  | none => rfl
  | some n => simp only [Option.map_some, flatSavedAt_tab]

theorem back?_mem {α : Type} {a : Array α} {n : α} (h : a.back? = some n) : n ∈ a.toList := by
  rw [Array.back?_eq_getElem?, Array.getElem?_eq_some_iff] at h
  obtain ⟨hlt, rfl⟩ := h
  exact Array.mem_toList_iff.2 (Array.getElem_mem hlt)

theorem flatTabOf_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    TabIFor st (flatTabOf R) := by
  intro t ht
  rw [flatTabOf_eq] at ht
  cases hn : R.main.back? with
  | none => rw [hn] at ht; cases ht
  | some n =>
    rw [hn] at ht
    simp only [Option.map_some, Option.some.injEq] at ht
    subst ht
    rw [buildFlatTab_eq I hR n]
    exact TabI.build_ok st n

theorem flatTabOf_main {R : Rd} {st : FState} (hR : R.Agrees st) (t : TabI)
    (h : flatTabOf R = some t) : t.c ∈ st.main.toList := by
  rw [flatTabOf_eq] at h
  cases hn : R.main.back? with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [hR.main] at hn
    exact back?_mem hn

/-- The rows to write: each live file, its path, and its flattened line ids. -/
def flatRowsOf (fp : FlatSaved) : List (Nat × List String × List Nat) :=
  fp.files.map fun (f, p) => (f, p, (fp.m[f]?).getD [])

/-- The rows a table is read from, without the paths. -/
def flatRowIds (rows : List (Nat × List String × List Nat)) : List (Nat × List Nat) :=
  rows.map fun (f, _, ids) => (f, ids)

/-! ## The table from disk -/

/-- The flat prefix table: the one read from disk when there is one, else the
canonical build. -/
def flatTab (tab : Option TabI) (R : Rd) : Option TabI :=
  match tab with
  | some t => some t
  | none => flatTabOf R

/-- **The table from disk is `OK`** when its change is on main and each of its
rows is that change's flattening -- the shell's certificate about the bytes. -/
theorem flatTab_ok {R : Rd} {st : FState} {tab : Option TabI} (I : st.Inv) (hR : R.Agrees st)
    (h : ∀ t, tab = some t → ∃ rows, t = tabOfRows t.c rows ∧
      ∀ f ids, (f, ids) ∈ rows → flatFileRd R t.c f = some ids) :
    TabIFor st (flatTab tab R) := by
  cases htab : tab with
  | none => simpa only [flatTab, htab] using flatTabOf_ok I hR
  | some u =>
    intro t' ht'
    simp only [flatTab, htab, Option.some.injEq] at ht'
    subst ht'
    obtain ⟨rows, hrows, hall⟩ := h u htab
    rw [hrows]
    exact tabOfRows_ok I hR u.c rows hall

/-- And its change is on main when the shell checked that it is. -/
theorem flatTab_main {R : Rd} {st : FState} {tab : Option TabI} (hR : R.Agrees st)
    (hm : ∀ t, tab = some t → t.c ∈ st.main.toList) (t : TabI)
    (h : flatTab tab R = some t) : t.c ∈ st.main.toList := by
  cases htab : tab with
  | none =>
    simp only [flatTab, htab] at h
    exact flatTabOf_main hR t h
  | some u =>
    simp only [flatTab, htab, Option.some.injEq] at h
    subst h
    exact hm u htab

/-! ## The payload

The stamp is `Disk.HeadTreeStamp`, as the head-files table's is. -/

def flatSavedDataC : Codec (ChangeId × List (Nat × List String × List Nat)) :=
  Codec.prod Codec.nat (Codec.list (Codec.prod Codec.nat (Codec.prod pathC (Codec.list Codec.nat))))

def flatSavedDataB : BCodec flatSavedDataC :=
  BCodec.prod BCodec.nat (BCodec.list (BCodec.prod BCodec.nat (BCodec.prod pathB
    (BCodec.list BCodec.nat))))

theorem flatSavedData_roundtrip (x : ChangeId × List (Nat × List String × List Nat)) :
    flatSavedDataB.decode (flatSavedDataB.enc x ByteArray.empty) = some x := by
  rw [BCodec.decode_eq, flatSavedDataB.enc_ok]
  simp only [ByteArray.toList_empty, List.nil_append]
  exact Codec.decode_encode _ _

#print axioms rowsMap_mem
#print axioms tabOfRows_ok
#print axioms flatSavedAt_tab
#print axioms flatTabOf_eq
#print axioms flatTabOf_ok
#print axioms flatTabOf_main
#print axioms flatTab_ok
#print axioms flatTab_main
#print axioms flatSavedData_roundtrip

end Mochi.Foot
