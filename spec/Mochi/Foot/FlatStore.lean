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

/-- The rows to write: each live file, its path, and its flattened line ids --
**as an `Option`**, because a file whose graph does not flatten (a conflicted
file) has none, and a row that said `[]` for it would answer an empty file where
the reader fails. `flatFileRd` is read directly rather than taken from the
table's map, so the premise of `readFilesRows_eq` holds by construction: the
map's absence of an entry is not evidence that the file has no flattening. -/
def flatRowsAt (R : Rd) (c : ChangeId) (files : List (Tree.Inode × List String)) :
    List (Nat × List String × Option (List Nat)) :=
  files.map fun x => (x.1, x.2, flatFileRd R c x.1)

theorem flatRowsAt_ids (R : Rd) (c : ChangeId) (files : List (Tree.Inode × List String)) :
    ∀ r ∈ flatRowsAt R c files, flatFileRd R c r.1 = r.2.2 := by
  intro r hr
  obtain ⟨x, _, hx⟩ := List.mem_map.1 hr
  subst hx
  rfl

theorem flatRowsAt_files (R : Rd) (c : ChangeId) (files : List (Tree.Inode × List String)) :
    (flatRowsAt R c files).map (fun r => (r.1, r.2.1)) = files := by
  simp only [flatRowsAt, List.map_map, Function.comp_def]
  induction files with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, ih]

/-- The rows a table is read from, without the paths and without the files that
have no flattening. -/
def flatRowIds (rows : List (Nat × List String × Option (List Nat))) : List (Nat × List Nat) :=
  rows.filterMap fun r => r.2.2.map fun ids => (r.1, ids)

theorem flatRowIds_mem {rows : List (Nat × List String × Option (List Nat))} {f : Nat}
    {ids : List Nat} (h : (f, ids) ∈ flatRowIds rows) :
    ∃ r ∈ rows, r.1 = f ∧ r.2.2 = some ids := by
  obtain ⟨r, hr, hx⟩ := List.mem_filterMap.1 h
  cases hc : r.2.2 with
  | none => rw [hc] at hx; cases hx
  | some v =>
    rw [hc] at hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    exact ⟨r, hr, hx.1, by rw [hc, hx.2]⟩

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

/-! ## `workspace status` from the table

`statusKeyB` reads the workspace's base change file by file through
`readFilesKeyB`, and each of those reads is a `readSnap` for that key and a
flatten: 2,423 of them on a clone of today's production, which is its 33 minutes.
`Direct.fileTextsTab` already answers a file's texts from the table when the
table names that change, with `fileTextsTab_eq` saying it is the reader's own
answer; these put `readFilesKeyB` and `statusKeyB` over it. -/

/-- `fileTextsRd` is `readLinesA`'s texts: the same flatten, the same reads,
without the line ids beside them. -/
theorem mapM_map_snd {α β : Type} (g : α → Option β) : ∀ l : List α,
    l.mapM g = (l.mapM fun x => (g x).map (fun b => (x, b))).map (List.map (·.2))
  | [] => rfl
  | x :: l => by
    have ih := mapM_map_snd g l
    simp only [List.mapM_cons, ih]
    cases g x <;>
      cases (List.mapM (fun x => Option.map (fun b => (x, b)) (g x)) l) <;> simp

theorem directTexts_readLinesA (R : Rd) (i f : Nat) :
    Direct.fileTextsRd R i f = (readLinesA R (readSnap R i (fileKey f))).map (List.map (·.2)) := by
  simp only [Direct.fileTextsRd, readLinesA]
  cases readFlat R (readSnap R i (fileKey f)).asLines with
  | none => rfl
  | some ids => exact mapM_map_snd R.text ids

/-- `readFilesKeyB` with each file's texts from the table. -/
def readFilesTab (tab : Option TabI) (R : Rd) (i : ChangeId) : Option WorkspaceB :=
  let tops := (readSnap R i treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Nat × List String) =>
      (Direct.fileTextsTab tab R i x.1).map fun bs => (x.2, joinBA bs)).map mkWorkspaceB

/-- **It is `readFilesKeyB`**, given only that the table is `OK` for the state. -/
theorem readFilesTab_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (i : ChangeId) :
    readFilesTab tab R i = readFilesKeyB R i := by
  simp only [readFilesTab, readFilesKeyB]
  have hf : ∀ f : Nat, Direct.fileTextsTab tab R i f =
      (readLinesA (keyReads R (fileKey f)) (readSnap R i (fileKey f))).map (List.map (·.2)) := by
    intro f
    rw [Direct.fileTextsTab_eq tab I hR ht i f, keyReads_eq I hR]
    exact directTexts_readLinesA R i f
  cases TreeK.flatten ⟨(readSnap R i treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    congr 1
    congr 1
    funext x
    rw [hf x.1]
    cases readLinesA (keyReads R (fileKey x.1)) (readSnap R i (fileKey x.1)) <;> rfl

theorem mapM_congr_mem {α β : Type} (f g : α → Option β) : ∀ (l : List α),
    (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    have ih := mapM_congr_mem f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.mapM_cons, h a (List.mem_cons_self ..), ih]

/-- `readFilesKeyB` from the rows alone: the live files AND their line ids both
come from the table, so neither the base change's tree nor any per-key snapshot
is read. That is what `readFilesTab` above still pays -- it takes the file list
from `readSnap R i []`, which on a 1,175-landing clone is the whole cost. -/
def readFilesRows (rows : List (Nat × List String × Option (List Nat))) (R : Rd) :
    Option WorkspaceB :=
  ((rows.filter fun (r : Nat × List String × Option (List Nat)) =>
        !r.2.1.contains ".mochi").mapM
      fun (r : Nat × List String × Option (List Nat)) =>
        (r.2.2.bind (fun ids => ids.mapM R.text)).map fun bs => (r.2.1, joinBA bs)).map
    mkWorkspaceB

/-- **It is `readFilesKeyB`**, given that the rows are the change's live files
with their flattenings -- the shell's certificate about the bytes. -/
theorem readFilesRows_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (c : ChangeId) (rows : List (Nat × List String × Option (List Nat)))
    (t : List (Tree.Inode × Tree.Loc))
    (hflat : TreeK.flatten ⟨(readSnap R c treePath).treeOps.toList⟩ = some t)
    (hfs : rows.map (fun r => (r.1, r.2.1)) =
      liveFiles (readSnap R c treePath).treeOps.toList t)
    (hids : ∀ r ∈ rows, flatFileRd R c r.1 = r.2.2) :
    readFilesRows rows R = readFilesKeyB R c := by
  simp only [readFilesRows, readFilesKeyB, hflat, ← hfs, List.filter_map, List.mapM_map]
  congr 1
  refine mapM_congr_mem _ _ _ (fun r hr => ?_)
  have hmem : r ∈ rows := (List.mem_filter.1 hr).1
  have hd : Direct.fileTextsRd R c r.1 = r.2.2.bind (fun ids => ids.mapM R.text) := by
    show (flatFileRd R c r.1).bind (fun ids => ids.mapM R.text) = _
    rw [hids r hmem]
  have hl := directTexts_readLinesA R c r.1
  rw [hd] at hl
  simp only [Function.comp_def, keyReads_eq I hR]
  rw [hl, Option.map_map]
  rfl

/-- `statusKeyB` with the base change's files from the table. -/
def statusTabB (tab : Option TabI) (R : Rd) (json : Bool) (ws : String) (inp : InputB) :
    List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match readFilesTab tab R n with
    | some W => statusReport json ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []
    | none => statusV json ws inp.toInput (readMainHas R) (readSides R) (readView R)

/-- **It is `statusKeyB`**, so `statusKeyB_eq` and `statusB_eq` carry it to the
loaded state's own status. -/
theorem statusTabB_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (json : Bool) (ws : String) (inp : InputB) :
    statusTabB tab R json ws inp = statusKeyB R json ws inp := by
  simp only [statusTabB, statusKeyB, readFilesTab_eq I hR tab ht]
  rfl

/-- The rows are a change's live files with their flattenings: the property the
shell's stamp certifies, and the premise of `readFilesRows_eq`. -/
def RowsFor (R : Rd) (c : ChangeId) (rows : List (Nat × List String × Option (List Nat))) : Prop :=
  (∃ t, TreeK.flatten ⟨(readSnap R c treePath).treeOps.toList⟩ = some t ∧
      rows.map (fun r => (r.1, r.2.1)) = liveFiles (readSnap R c treePath).treeOps.toList t) ∧
    ∀ r ∈ rows, flatFileRd R c r.1 = r.2.2

/-- `statusKeyB` with the base change's files read from the rows when there are
rows for it, and exactly `statusKeyB`'s own read when there are not. -/
def statusRowsB (rowsFor : ChangeId → Option (List (Nat × List String × Option (List Nat))))
    (R : Rd) (json : Bool) (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA json s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA json s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA json s!"change {n} has not landed" else
    match (match rowsFor n with
           | some rows => readFilesRows rows R
           | none => readFilesKeyB R n) with
    | some W => statusReport json ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p, _) => !p.contains ".mochi")) W) []
    | none => statusV json ws inp.toInput (readMainHas R) (readSides R) (readView R)

/-- **It is `statusKeyB`**, so `statusKeyB_eq` and `statusB_eq` carry it to the
loaded state's own status. -/
theorem statusRowsB_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (rowsFor : ChangeId → Option (List (Nat × List String × Option (List Nat))))
    (h : ∀ c rows, rowsFor c = some rows → RowsFor R c rows)
    (json : Bool) (ws : String) (inp : InputB) :
    statusRowsB rowsFor R json ws inp = statusKeyB R json ws inp := by
  unfold statusRowsB statusKeyB
  cases Base.parse inp.base.toList with
  | none => rfl
  | some b =>
    cases b with
    | head hs => rfl
    | change n =>
      dsimp only
      split
      · rfl
      · cases hrf : rowsFor n with
        | none =>
          simp only [hrf]
          rfl
        | some rows =>
          obtain ⟨⟨t, hflat, hfs⟩, hids⟩ := h n rows hrf
          simp only [hrf, readFilesRows_eq I hR n rows t hflat hfs hids]
          rfl

/-! ## The payload

The stamp is `Disk.HeadTreeStamp`, as the head-files table's is. -/

def flatSavedDataC : Codec (ChangeId × List (Nat × List String × Option (List Nat))) :=
  Codec.prod Codec.nat (Codec.list (Codec.prod Codec.nat (Codec.prod pathC
    (Codec.option (Codec.list Codec.nat)))))

def flatSavedDataB : BCodec flatSavedDataC :=
  BCodec.prod BCodec.nat (BCodec.list (BCodec.prod BCodec.nat (BCodec.prod pathB
    (BCodec.option (BCodec.list BCodec.nat)))))

theorem flatSavedData_roundtrip (x : ChangeId × List (Nat × List String × Option (List Nat))) :
    flatSavedDataB.decode (flatSavedDataB.enc x ByteArray.empty) = some x := by
  rw [BCodec.decode_eq, flatSavedDataB.enc_ok]
  simp only [ByteArray.toList_empty, List.nil_append]
  exact Codec.decode_encode _ _

#print axioms mapM_map_snd
#print axioms directTexts_readLinesA
#print axioms readFilesTab_eq
#print axioms readFilesRows_eq
#print axioms statusTabB_eq
#print axioms statusRowsB_eq
#print axioms flatRowsAt_ids
#print axioms flatRowsAt_files
#print axioms flatRowIds_mem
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
