import Mochi.Forge.Repo

/-!
# Forge queries for the GitHub-parity views (C16)

`Forge/Repo.lean` answers changes, files, conflicts and blame. The forge UI
(`docs/forge-ui-plan.md`) also needs a directory listing, a history per file
and per directory, a change page, and search. Each is a query here, proved
against the same `Src`/`Faithful`/`Good` discipline, so the viewer still
computes nothing the forge does not answer.

* `entries p`: the immediate children of directory `p`, each a file (with its
  inode and whether it is clean) or a subdirectory. `mem_entries` reduces it
  to `files`, whose own soundness is `files_sound`: the entries are read off
  the tree the Level A tree view denotes, never guessed from a path string.
  `entry_file`, `entry_dir` and `entry_complete` say what one entry means and
  that none is missing; `childAt_iff` is the one fact about path arithmetic
  they need. `dirPaths` lists every directory, so one bundle can carry the
  whole tree.
* `history p`: the landed changes that wrote a file at or under `p`
  (`mem_history`, `history_sound`). A path is turned into file *keys* through
  the tree (`fileKey` of the inodes under `p`), so a rename keeps its history.
  `histories` answers every path's history in one load (`mem_histories`), for
  a snapshot of the whole site.
* `changeAt i` and `editsOf c`: one change's page. Per written key, the lines
  it inserted and the lines it deleted (`mem_insIds`, `mem_delIds`), with the
  key's display path when the tree names a live file there.
  `change_edits_sound`: the ids shown as inserted are exactly the lines that
  change inserted at that key, and no other change in the store inserted them
  (`inserts_unique`), so a change page is as exclusive as blame.
* `rawOf f`: the file's bytes, its lines' texts joined by newlines, the way
  `Impl.checkout` writes a workspace file. `raw_denotes`: the document is the
  one the Level A view denotes, one text per line, in order. `checkout_raw`:
  every file `checkout` writes is this answer, so with `Impl.show_file` these
  are the bytes `mochi show PATH` prints. `raws` answers every live file in
  one load (`mem_raws`), which is how the site publishes raw files.
* `searchPaths`/`searchLines needle`: live paths containing `needle`, and the
  lines of clean live files containing it, each attributed to the landed
  change that inserted it. `mem_searchLines` characterises a hit;
  `searchLines_sound` says every hit's change is landed and did insert that
  line, and that no other change did; `searchLines_complete` says no matching
  line of a clean live file is missing. Line *text* is display data
  (`lineText` decodes the stored bytes), so a match is a statement about those
  bytes; the *attribution* is proved.

The owner of a line is a parameter (`Owner`) so that `Forge/Fast.lean` can
pass its owner index and `ownerIx_get` carries every theorem over.
-/

namespace Mochi.Forge.Views

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.BuiltInv Mochi.Forge.Repo

/-! ## Display -/

/-- A display path back to its components: the query syntax, its own
specification (like `Cli.parse`). The root is `""`. -/
def pathParts (q : String) : List String := if q.isEmpty then [] else q.splitOn "/"

/-- A line's text, as UTF-8 (lossy only for invalid bytes). Display data: it
carries no claim beyond "these are the bytes the store holds for this line". -/
def lineText (text : Nat → Option Bytes) (x : Nat) : String :=
  match text x with
  | none => ""
  | some b => match String.fromUTF8? b.toByteArray with
    | some s => s
    | none => String.ofList (b.map fun u => Char.ofNat u.toNat)

/-! ## The tree: one directory's entries -/

/-- A file or subdirectory of one directory. A `dir` entry carries no inode:
a directory is not a key in the store, only a prefix of live paths. -/
structure Entry where
  name : String
  dir : Bool
  inode : Option Nat
  clean : Bool
  deriving Repr, DecidableEq

/-- `childAt p q`: if `q` is a path strictly below the directory `p`, the
next component after `p`, and whether more components follow (so it names a
subdirectory rather than a file of `p`). -/
def childAt : List String → List String → Option (String × Bool)
  | [], [] => none
  | [], [n] => some (n, false)
  | [], n :: _ :: _ => some (n, true)
  | _ :: _, [] => none
  | a :: p, b :: q => if a = b then childAt p q else none

/-- The distinct children of `p` among the live paths. -/
def childNames (fs : List (Nat × List String)) (p : List String) : List (String × Bool) :=
  (fs.filterMap fun x => childAt p x.2).eraseDups

def entryOf (src : Src) (fs : List (Nat × List String)) (p : List String) (x : String × Bool) : Entry :=
  if x.2 then ⟨x.1, true, none, true⟩
  else match fs.find? fun y => y.2 == p ++ [x.1] with
    | some y => ⟨x.1, false, some y.1, (src.doc y.1).isSome⟩
    | none => ⟨x.1, false, none, true⟩

/-- The entries of directory `p`; `none` when the tree itself is conflicted
(then no path is known at all). -/
def entries (src : Src) (p : List String) : Option (List Entry) :=
  (files src).map fun fs => (childNames fs p).map (entryOf src fs p)

/-- Every prefix of `p`, shortest first. -/
def prefixes : List String → List (List String)
  | [] => [[]]
  | a :: l => [] :: (prefixes l).map (a :: ·)

/-- Every directory of the tree: the root, and every proper ancestor of a
live path. -/
def dirPaths (fs : List (Nat × List String)) : List (List String) :=
  ([[]] ++ fs.flatMap fun x : Nat × List String => prefixes x.2.dropLast).eraseDups

/-! ## History per file and per directory -/

/-- The live files at or under a display path; a file path matches itself. -/
def filesUnder (fs : List (Nat × List String)) (p : List String) : List (Nat × List String) :=
  fs.filter fun x => p.isPrefixOf x.2

/-- The landed changes that wrote a file at or under `p`, in store order. -/
def history (src : Src) (p : List String) : List ChangeInfo :=
  let ks := (filesUnder ((files src).getD []) p).map fun x => fileKey x.1
  (changes src).filter fun c => c.landed && c.writes.any fun w => ks.contains w

/-- Every directory and every live file path. -/
def allPaths (src : Src) : List (List String) :=
  dirPaths ((files src).getD []) ++ ((files src).getD []).map (·.2)

/-- Every path's history, as change ids (the rows are in `changes`), so one
load answers every history the UI shows. -/
def histories (src : Src) : List (List String × List ChangeId) :=
  (allPaths src).map fun p => (p, (history src p).map (·.id))

/-! ## One change -/

/-- What a change did at one key: the lines it inserted and the lines it
deleted, with the key's display path when the tree names a live file there. -/
structure Edit where
  key : Path
  path : Option (List String)
  tree : Bool
  ins : List Nat
  del : List Nat
  deriving Repr, DecidableEq

def insIds (c : Change R) (p : Path) : List Nat :=
  (lopsAt c p).filterMap fun o => if isIns o then some o.id else none

def delIds (c : Change R) (p : Path) : List Nat :=
  (lopsAt c p).filterMap fun o =>
    match o.raw with
    | .del x => some x
    | .ins _ _ => none

def changeAt (src : Src) (i : ChangeId) : Option (Change R) := src.store.find? fun c => c.id == i

def editsOf (src : Src) (c : Change R) : List Edit :=
  c.writes.eraseDups.map fun p =>
    ⟨p, (((files src).getD []).find? fun x => fileKey x.1 == p).map (·.2), decide (p = treePath),
      insIds c p, delIds c p⟩

/-! ## A file's bytes -/

/-- The bytes of file inode `f`: its lines' texts joined by newlines, the way
`Impl.checkout` writes a workspace file. `none` when the file is conflicted
or a line has no text. -/
def rawOf (src : Src) (f : Nat) : Option Bytes := do
  let d ← src.doc f
  let ls ← d.mapM src.text
  pure (joinLines ls)

/-- Every live file with its bytes, in one load. -/
def raws (src : Src) : List (List String × Option Bytes) :=
  ((files src).getD []).map fun x => (x.2, rawOf src x.1)

/-! ## Search -/

/-- Where a line's owner comes from: `Repo.owner`, or `Fast`'s owner index. -/
abbrev Owner := Path → Nat → Option (Change R)

/-- `needle` occurs in `s` (`List.IsInfix` of their character lists). -/
def occurs (needle s : String) : Bool := needle.toList.isInfixOf_internal s.toList

/-- One search hit: a line of a live file, and the change that inserted it. -/
structure Hit where
  inode : Nat
  path : List String
  line : Nat
  change : ChangeId
  deriving Repr, DecidableEq

def fileHits (src : Src) (own : Owner) (needle : String) (x : Nat × List String) : List Hit :=
  match src.doc x.1 with
  | none => []
  | some d => d.filterMap fun l =>
    if occurs needle (lineText src.text l) then (own (fileKey x.1) l).map fun c => ⟨x.1, x.2, l, c.id⟩
    else none

def searchLines (src : Src) (own : Owner) (needle : String) : List Hit :=
  ((files src).getD []).flatMap (fileHits src own needle)

def searchPaths (src : Src) (needle : String) : List (Nat × List String) :=
  ((files src).getD []).filter fun x => occurs needle (pathStr x.2)

/-! ## Specifications: the tree -/

theorem childAt_iff : ∀ (p q : List String) (n : String) (d : Bool),
    childAt p q = some (n, d) ↔
      (d = false ∧ q = p ++ [n]) ∨ (d = true ∧ ∃ r, r ≠ [] ∧ q = p ++ n :: r)
  | [], [], n, d => by simp [childAt]
  | [], [m], n, d => by
    constructor
    · intro h
      simp only [childAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, r, hr, h⟩)
      · simp only [List.nil_append, List.cons.injEq, and_true] at h
        subst h; rfl
      · simp only [List.nil_append, List.cons.injEq] at h
        exact absurd h.2.symm hr
  | [], m :: b :: t, n, d => by
    constructor
    · intro h
      simp only [childAt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨rfl, b :: t, List.cons_ne_nil _ _, rfl⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, r, hr, h⟩)
      · simp at h
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  | a :: p, [], n, d => by simp [childAt]
  | a :: p, b :: q, n, d => by
    by_cases hab : a = b
    · subst hab
      rw [show childAt (a :: p) (a :: q) = childAt p q from by simp [childAt], childAt_iff p q n d]
      simp only [List.cons_append, List.cons.injEq, true_and]
    · constructor
      · intro h
        rw [show childAt (a :: p) (b :: q) = none from by simp [childAt, hab]] at h
        cases h
      · rintro (⟨-, h⟩ | ⟨-, r, -, h⟩) <;>
          · simp only [List.cons_append, List.cons.injEq] at h
            exact absurd h.1.symm hab

theorem mem_childNames {fs : List (Nat × List String)} {p : List String} {x : String × Bool} :
    x ∈ childNames fs p ↔ ∃ y ∈ fs, childAt p y.2 = some x := by
  simp [childNames, List.mem_eraseDups, List.mem_filterMap]

/-- The entries of a directory, when the tree is not conflicted. -/
theorem entries_eq {src : Src} {fs : List (Nat × List String)} (hf : files src = some fs)
    (p : List String) : entries src p = some ((childNames fs p).map (entryOf src fs p)) := by
  simp [entries, hf]

theorem entries_none {src : Src} (p : List String) : entries src p = none ↔ files src = none := by
  cases h : files src <;> simp [entries, h]

theorem entryOf_dir (src : Src) (fs : List (Nat × List String)) (p : List String) (n : String) :
    entryOf src fs p (n, true) = ⟨n, true, none, true⟩ := rfl

theorem entryOf_file (src : Src) (fs : List (Nat × List String)) (p : List String) (n : String) :
    entryOf src fs p (n, false) = match fs.find? fun y => y.2 == p ++ [n] with
      | some y => ⟨n, false, some y.1, (src.doc y.1).isSome⟩
      | none => ⟨n, false, none, true⟩ := rfl

theorem entryOf_name_dir (src : Src) (fs : List (Nat × List String)) (p : List String)
    (x : String × Bool) : (entryOf src fs p x).name = x.1 ∧ (entryOf src fs p x).dir = x.2 := by
  unfold entryOf
  split
  · next h => exact ⟨rfl, h.symm⟩
  · next h =>
    have hx : x.2 = false := by simpa using h
    split <;> exact ⟨rfl, hx.symm⟩

/-- **A directory listing is read off `files`.** An entry is in the listing
of `p` exactly when some live path is a child of `p` with that name and kind,
and the entry is what `entryOf` reads off `files` for it. With `files_sound`,
those paths come from the tree the Level A tree view denotes: the listing is
never guessed from a path string. -/
theorem mem_entries {src : Src} {fs : List (Nat × List String)} (hf : files src = some fs)
    {p : List String} {es : List Entry} (he : entries src p = some es) (e : Entry) :
    e ∈ es ↔ (∃ y ∈ fs, childAt p y.2 = some (e.name, e.dir)) ∧
      e = entryOf src fs p (e.name, e.dir) := by
  rw [entries_eq hf p] at he
  cases he
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hn, hd⟩ := entryOf_name_dir src fs p x
    rw [hn, hd]
    exact ⟨mem_childNames.1 hx, rfl⟩
  · rintro ⟨hc, hef⟩
    have hm : entryOf src fs p (e.name, e.dir) ∈ (childNames fs p).map (entryOf src fs p) :=
      List.mem_map.2 ⟨(e.name, e.dir), mem_childNames.2 hc, rfl⟩
    rwa [← hef] at hm

/-- A file entry names a live file of that path, and carries its inode and
whether its content on `main` is clean. -/
theorem entry_file {src : Src} {fs : List (Nat × List String)} (hf : files src = some fs)
    {p : List String} {es : List Entry} (he : entries src p = some es) {e : Entry} (hm : e ∈ es)
    (hd : e.dir = false) :
    ∃ f, e.inode = some f ∧ (f, p ++ [e.name]) ∈ fs ∧ e.clean = (src.doc f).isSome := by
  obtain ⟨⟨y, hy, hc⟩, hef⟩ := (mem_entries hf he e).1 hm
  rw [hd] at hc hef
  obtain ⟨-, hq⟩ | ⟨hdt, -⟩ := (childAt_iff p y.2 e.name false).1 hc
  · have hs : (fs.find? fun x => x.2 == p ++ [e.name]).isSome :=
      List.find?_isSome.2 ⟨y, hy, by simp [hq]⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    have hz2 : z.2 = p ++ [e.name] := by simpa using List.find?_some hz
    refine ⟨z.1, ?_, hz2 ▸ List.mem_of_find?_eq_some hz, ?_⟩ <;>
      rw [hef, entryOf_file, hz]
  · cases hdt

/-- A directory entry names a proper prefix of a longer live path. -/
theorem entry_dir {src : Src} {fs : List (Nat × List String)} (hf : files src = some fs)
    {p : List String} {es : List Entry} (he : entries src p = some es) {e : Entry} (hm : e ∈ es)
    (hd : e.dir = true) : e.inode = none ∧ e.clean = true ∧
      ∃ f r, r ≠ [] ∧ (f, p ++ e.name :: r) ∈ fs := by
  obtain ⟨⟨y, hy, hc⟩, hef⟩ := (mem_entries hf he e).1 hm
  rw [hd] at hc hef
  obtain ⟨hdf, -⟩ | ⟨-, r, hr, hq⟩ := (childAt_iff p y.2 e.name true).1 hc
  · cases hdf
  · rw [hef, entryOf_dir]
    exact ⟨rfl, rfl, y.1, r, hr, hq ▸ hy⟩

/-- Nothing under `p` is missing: every live path that is a child of `p` has
its entry. -/
theorem entry_complete {src : Src} {fs : List (Nat × List String)} (hf : files src = some fs)
    {p : List String} {es : List Entry} (he : entries src p = some es)
    {y : Nat × List String} (hy : y ∈ fs) {n : String} {d : Bool}
    (hc : childAt p y.2 = some (n, d)) : ∃ e ∈ es, e.name = n ∧ e.dir = d := by
  rw [entries_eq hf p] at he
  cases he
  refine ⟨entryOf src fs p (n, d), List.mem_map.2 ⟨(n, d), mem_childNames.2 ⟨y, hy, hc⟩, rfl⟩, ?_⟩
  exact entryOf_name_dir src fs p (n, d)

theorem mem_prefixes : ∀ (p q : List String), q ∈ prefixes p ↔ q <+: p
  | [], q => by
    simp only [prefixes, List.mem_singleton]
    constructor
    · rintro rfl; exact List.prefix_rfl
    · intro h; exact List.eq_nil_of_prefix_nil h
  | a :: p, q => by
    simp only [prefixes, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact List.nil_prefix
      · exact List.cons_prefix_cons.2 ⟨rfl, (mem_prefixes p r).1 hr⟩
    · intro h
      cases q with
      | nil => exact .inl rfl
      | cons b q =>
        obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.1 h
        exact .inr ⟨q, (mem_prefixes p q).2 hq, rfl⟩

theorem mem_dirPaths {fs : List (Nat × List String)} {q : List String} :
    q ∈ dirPaths fs ↔ q = [] ∨ ∃ x ∈ fs, q <+: x.2.dropLast := by
  rw [dirPaths, List.mem_eraseDups]
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap]
  constructor
  · rintro (rfl | ⟨x, hx, hq⟩)
    · exact .inl rfl
    · exact .inr ⟨x, hx, (mem_prefixes _ _).1 hq⟩
  · rintro (rfl | ⟨x, hx, hq⟩)
    · exact .inl rfl
    · exact .inr ⟨x, hx, (mem_prefixes _ _).2 hq⟩

/-! ## Specifications: history -/

theorem mem_writes_of {m : List ChangeId} {c : Change R} {w : Path} :
    w ∈ (ChangeInfo.of m c).writes ↔ w ∈ c.writes := by
  simp [ChangeInfo.of, List.mem_eraseDups]
theorem mem_writes_folded {S : List (Change R)} {m : List ChangeId} {c : Change R} {w : Path} :
    w ∈ (ChangeInfo.folded S m c).writes ↔ w ∈ c.writes := by
  simp [ChangeInfo.folded, ChangeInfo.of, List.mem_eraseDups]

theorem mem_history {src : Src} (p : List String) (x : ChangeInfo) :
    x ∈ history src p ↔ x ∈ changes src ∧ x.landed = true ∧
      ∃ f q, (f, q) ∈ (files src).getD [] ∧ p <+: q ∧ fileKey f ∈ x.writes := by
  simp only [history, List.mem_filter, Bool.and_eq_true, List.any_eq_true, List.elem_eq_mem,
    decide_eq_true_eq, List.mem_map, filesUnder, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨hc, hl, w, hw, ⟨f, q⟩, hm, rfl⟩
    exact ⟨hc, hl, f, q, hm.1, hm.2, hw⟩
  · rintro ⟨hc, hl, f, q, hm, hp, hw⟩
    exact ⟨hc, hl, fileKey f, hw, (f, q), ⟨hm, hp⟩, rfl⟩

/-- **A history entry is a landed change that wrote a file under the path.** -/
theorem history_sound {src : Src} {s : EStore} (F : Faithful src s) (p : List String)
    {x : ChangeInfo} (h : x ∈ history src p) :
    ∃ c ∈ s.repo.store, x = ChangeInfo.folded s.repo.store s.repo.main c ∧ c.id ∈ s.repo.main ∧
      ∃ f q, (f, q) ∈ (files src).getD [] ∧ p <+: q ∧ fileKey f ∈ c.writes := by
  obtain ⟨hc, hl, f, q, hm, hp, hw⟩ := (mem_history p x).1 h
  obtain ⟨c, hcs, -, rfl⟩ := (mem_changes F).1 hc
  exact ⟨c, hcs, rfl, ChangeInfo.folded_landed.1 hl, f, q, hm, hp, mem_writes_folded.1 hw⟩

theorem mem_histories {src : Src} {p : List String} {ids : List ChangeId} :
    (p, ids) ∈ histories src ↔ p ∈ allPaths src ∧ ids = (history src p).map (·.id) := by
  simp only [histories, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

/-! ## Specifications: one change -/

theorem mem_insIds (c : Change R) (p : Path) (x : Nat) : x ∈ insIds c p ↔ Inserts c p x := by
  simp only [insIds, List.mem_filterMap, Inserts]
  constructor
  · rintro ⟨o, ho, hx⟩
    split at hx
    · next hi =>
      simp only [Option.some.injEq] at hx
      exact ⟨o, ho, hx, (isIns_iff o).1 hi⟩
    · cases hx
  · rintro ⟨o, ho, rfl, hu⟩
    exact ⟨o, ho, by simp [(isIns_iff o).2 hu]⟩

theorem mem_delIds (c : Change R) (p : Path) (x : Nat) :
    x ∈ delIds c p ↔ ∃ o ∈ lopsAt c p, o.raw = .del x := by
  simp only [delIds, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hx⟩
    refine ⟨o, ho, ?_⟩
    split at hx
    · next y hy => simp only [Option.some.injEq] at hx; rw [hy, hx]
    · cases hx
  · rintro ⟨o, ho, hr⟩
    exact ⟨o, ho, by rw [hr]⟩

theorem changeAt_spec {src : Src} {i : ChangeId} {c : Change R} (h : changeAt src i = some c) :
    c ∈ src.store ∧ c.id = i := by
  have h' : src.store.find? (fun c => c.id == i) = some c := h
  exact ⟨List.mem_of_find?_eq_some h', by simpa using List.find?_some h'⟩

theorem mem_editsOf {src : Src} {c : Change R} {e : Edit} :
    e ∈ editsOf src c ↔ ∃ p ∈ c.writes, e.key = p ∧ e.ins = insIds c p ∧ e.del = delIds c p ∧
      e.tree = decide (p = treePath) ∧
      e.path = (((files src).getD []).find? fun x => fileKey x.1 == p).map (·.2) := by
  simp only [editsOf, List.mem_map, List.mem_eraseDups]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨p, hp, h1, h2, h3, h4, h5⟩
    refine ⟨p, hp, ?_⟩
    cases e
    simp_all

/-- **A change page is exact.** The change is one of the store's; at each key
it edited, the ids shown as inserted are exactly the lines it inserted there,
no other change in the store inserted them, and the ids shown as deleted are
exactly the lines it deleted. -/
theorem change_edits_sound {src : Src} {s : EStore} (G : Good s) (F : Faithful src s)
    {i : ChangeId} {c : Change R} (h : changeAt src i = some c) :
    c ∈ s.repo.store ∧ c.id = i ∧
      ∀ e ∈ editsOf src c, (∀ x, x ∈ e.ins ↔ Inserts c e.key x) ∧
        (∀ x ∈ e.ins, ∀ c' ∈ s.repo.store, Inserts c' e.key x → c' = c) ∧
        (∀ x, x ∈ e.del ↔ ∃ o ∈ lopsAt c e.key, o.raw = .del x) := by
  obtain ⟨hc, hid⟩ := changeAt_spec h
  rw [F.store] at hc
  refine ⟨hc, hid, fun e he => ?_⟩
  obtain ⟨p, -, hkey, hins, hdel, -, -⟩ := mem_editsOf.1 he
  subst hkey
  refine ⟨fun x => by rw [hins]; exact mem_insIds c e.key x, fun x hx c' hc' hi => ?_,
    fun x => by rw [hdel]; exact mem_delIds c e.key x⟩
  rw [hins] at hx
  exact inserts_unique G hc' hc hi ((mem_insIds c e.key x).1 hx)

/-! ## Specifications: a file's bytes -/

theorem mapM_length {α β} {g : α → Option β} :
    ∀ {l : List α} {m : List β}, l.mapM g = some m → m.length = l.length
  | [], m, h => by simp at h; subst h; rfl
  | x :: l, m, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, -, m', hm', rfl⟩ := h
    simp [mapM_length hm']

theorem mem_mapM {α β} {g : α → Option β} :
    ∀ {l : List α} {m : List β}, l.mapM g = some m → ∀ y ∈ m, ∃ x ∈ l, g x = some y
  | [], m, h => by simp at h; subst h; simp
  | x :: l, m, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, m', hm', rfl⟩ := h
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, List.mem_cons_self .., hy⟩
    · obtain ⟨w, hw, hgw⟩ := mem_mapM hm' z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hgw⟩

/-- Pairing each element with its result and dropping it again is the plain
`mapM`. -/
theorem mapM_pair {α β} {g : α → Option β} : ∀ (l : List α),
    (l.mapM fun x => (g x).map (x, ·)).map (fun m => m.map (·.2)) = l.mapM g
  | [] => rfl
  | x :: l => by
    have ih := mapM_pair (g := g) l
    simp only [List.mapM_cons, Option.bind_eq_bind]
    cases hx : g x with
    | none => simp
    | some y =>
      cases hl : l.mapM (fun z => (g z).map (z, ·)) with
      | none =>
        rw [hl] at ih
        simp only [Option.map_none] at ih
        simp [hx, hl, ← ih]
      | some m =>
        rw [hl] at ih
        simp only [Option.map_some] at ih
        simp [hx, hl, ← ih]

theorem rawOf_eq {src : Src} {f : Nat} {b : Bytes} (h : rawOf src f = some b) :
    ∃ d ls, src.doc f = some d ∧ d.mapM src.text = some ls ∧ b = joinLines ls := by
  unfold rawOf at h
  cases hd : src.doc f with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ls, hls, rfl⟩ := h
    exact ⟨d, ls, rfl, hls, rfl⟩

/-- **The bytes are the content on `main`, line by line.** The document is the
one the Level A view denotes (`doc_iff`); the bytes are its lines' texts, one
per line and in order, joined by newlines, exactly as `Impl.checkout` builds a
file. The texts are the ones the source reports, as for `lineText`. -/
theorem raw_denotes {src : Src} {s : EStore} (G : Good s) (F : Faithful src s) {f : Nat}
    {b : Bytes} (h : rawOf src f = some b) :
    ∃ d ls, Store.Graggle.Denotes (s.repo.content (fileKey f)) d ∧
      d.mapM src.text = some ls ∧ ls.length = d.length ∧ b = joinLines ls := by
  obtain ⟨d, ls, hd, hls, rfl⟩ := rawOf_eq h
  exact ⟨d, ls, (doc_iff G F f d).1 hd, hls, mapM_length hls, rfl⟩

/-- A conflicted file has no bytes. -/
theorem raw_conflicted {src : Src} {s : EStore} (G : Good s) (F : Faithful src s) {f : Nat}
    (h : ¬ Store.Graggle.Clean (s.repo.content (fileKey f))) : rawOf src f = none := by
  unfold rawOf
  rw [(doc_none G F f).2 h]
  rfl

theorem mem_raws {src : Src} {p : List String} {b : Option Bytes} :
    (p, b) ∈ raws src ↔ ∃ x ∈ (files src).getD [], x.2 = p ∧ b = rawOf src x.1 := by
  simp only [raws, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
  · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨x, hx, rfl, rfl⟩

/-! ### The same bytes `mochi` checks out

`Impl.checkout` builds each workspace file as the texts of its lines joined by
newlines, and `show_file` proves `mochi show PATH` prints exactly that. On a
view the source reads, this query computes the same function, so every file
`checkout` writes is the bytes it answers. -/

theorem raw_fileLines {src : Src} {v : View}
    (hd : ∀ f, src.doc f = LinesS.flatten (v.get (fileKey f)).asLines)
    (ht : ∀ x, src.text x = v.texts.lookup x) (f : Nat) :
    rawOf src f = (fileLines v f).map fun ls => joinLines (ls.map (·.2)) := by
  have hg : src.text = fun x => v.texts.lookup x := funext ht
  unfold rawOf fileLines
  rw [hd f, hg]
  cases LinesS.flatten (v.get (fileKey f)).asLines with
  | none => rfl
  | some d =>
    have hp := mapM_pair (g := fun x => v.texts.lookup x) d
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [← hp]
    cases d.mapM (fun x => (v.texts.lookup x).map (x, ·)) <;> rfl

/-- **Every file `mochi` checks out is this query's answer.** With
`Impl.show_file`, `mochi show PATH` prints exactly these bytes. -/
theorem checkout_raw {src : Src} {v : View}
    (hd : ∀ f, src.doc f = LinesS.flatten (v.get (fileKey f)).asLines)
    (ht : ∀ x, src.text x = v.texts.lookup x) {W : Workspace} (hc : checkout v = some W) :
    ∀ x ∈ W, ∃ f, rawOf src f = some x.2 := by
  unfold checkout at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨t, -, hm⟩ := hc
  intro x hx
  obtain ⟨⟨f, p⟩, -, hfx⟩ := mem_mapM hm x hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hfx
  obtain ⟨ls, hls, rfl⟩ := hfx
  exact ⟨f, by rw [raw_fileLines hd ht f, hls]; rfl⟩

/-! ## Specifications: search -/

theorem occurs_iff (needle s : String) : occurs needle s = true ↔ needle.toList <:+: s.toList := by
  simp [occurs, List.isInfixOf_internal_iff_isInfix]

theorem fileHits_conflicted {src : Src} {own : Owner} {needle : String} {x : Nat × List String}
    (hd : src.doc x.1 = none) : fileHits src own needle x = [] := by
  unfold fileHits; rw [hd]

theorem mem_fileHits {src : Src} {own : Owner} {needle : String} {x : Nat × List String}
    {d : Lines.Doc} (hd : src.doc x.1 = some d) {h : Hit} :
    h ∈ fileHits src own needle x ↔ h.line ∈ d ∧ h.inode = x.1 ∧ h.path = x.2 ∧
      occurs needle (lineText src.text h.line) = true ∧
      ∃ c, own (fileKey x.1) h.line = some c ∧ h.change = c.id := by
  unfold fileHits
  rw [hd]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hx⟩
    split at hx
    · next hmt =>
      simp only [Option.map_eq_some_iff] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨hl, rfl, rfl, hmt, c, hc, rfl⟩
    · cases hx
  · rintro ⟨hl, hin, hpa, hmt, c, hc, hch⟩
    obtain ⟨i, pp, l, ch⟩ := h
    replace hin : i = x.1 := hin
    replace hpa : pp = x.2 := hpa
    replace hch : ch = c.id := hch
    subst hin; subst hpa; subst hch
    exact ⟨l, hl, by simp [hmt, hc]⟩

theorem mem_searchLines {src : Src} {own : Owner} {needle : String} {h : Hit} :
    h ∈ searchLines src own needle ↔ ∃ x ∈ (files src).getD [], ∃ d, src.doc x.1 = some d ∧
      h.line ∈ d ∧ h.inode = x.1 ∧ h.path = x.2 ∧
      occurs needle (lineText src.text h.line) = true ∧
      ∃ c, own (fileKey x.1) h.line = some c ∧ h.change = c.id := by
  simp only [searchLines, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hm⟩
    cases hdx : src.doc x.1 with
    | none => rw [fileHits_conflicted hdx] at hm; cases hm
    | some d => exact ⟨x, hx, d, hdx, (mem_fileHits hdx).1 hm⟩
  · rintro ⟨x, hx, d, hdx, hrest⟩
    exact ⟨x, hx, (mem_fileHits hdx).2 hrest⟩

theorem mem_searchPaths {src : Src} {needle : String} {x : Nat × List String} :
    x ∈ searchPaths src needle ↔ x ∈ (files src).getD [] ∧ occurs needle (pathStr x.2) = true := by
  simp [searchPaths, List.mem_filter]

section
variable {src : Src} {s : EStore} (G : Good s) (F : Faithful src s)
include G F

/-- **Every search hit is attributed to the change that inserted the line.**
The hit names a live file, a line of that file's content on `main`, and a
landed change that inserted that line — and no other change in the store
inserted it. The text match is over the bytes `lineText` decodes. -/
theorem searchLines_sound {needle : String} {h : Hit} (hm : h ∈ searchLines src (owner src) needle) :
    (h.inode, h.path) ∈ (files src).getD [] ∧
      (∃ d, src.doc h.inode = some d ∧ h.line ∈ d) ∧
      occurs needle (lineText src.text h.line) = true ∧
      ∃ c ∈ s.repo.landed, c.id = h.change ∧ Inserts c (fileKey h.inode) h.line ∧
        ∀ c' ∈ s.repo.store, Inserts c' (fileKey h.inode) h.line → c' = c := by
  obtain ⟨⟨f, p⟩, hx, d, hdx, hl, hin, hpa, hmt, c, hc, hch⟩ := mem_searchLines.1 hm
  rw [hin, hpa]
  obtain ⟨hcl, hins⟩ := owner_sound F hc
  exact ⟨hx, ⟨d, hdx, hl⟩, hmt, c, hcl, hch.symm, hins,
    fun c' hc' hi => inserts_unique G hc' (Store.mem_landed.1 hcl).1 hi hins⟩

/-- **No matching line of a clean live file is missing.** -/
theorem searchLines_complete {needle : String} {f : Nat} {p : List String}
    (hx : (f, p) ∈ (files src).getD []) {d : Lines.Doc} (hd : src.doc f = some d)
    {l : Nat} (hl : l ∈ d) (hmt : occurs needle (lineText src.text l) = true) :
    ∃ c, owner src (fileKey f) l = some c ∧
      (⟨f, p, l, c.id⟩ : Hit) ∈ searchLines src (owner src) needle := by
  obtain ⟨c, hc⟩ := owner_complete F ((doc_iff G F f d).1 hd) hl
  exact ⟨c, hc, mem_searchLines.2 ⟨(f, p), hx, d, hd, hl, rfl, rfl, hmt, c, hc, rfl⟩⟩

end

-- No `sorry`, no new axiom (docs/proof-plan-lines.md).
#print axioms mem_entries
#print axioms entry_file
#print axioms entry_dir
#print axioms entry_complete
#print axioms mem_dirPaths
#print axioms history_sound
#print axioms change_edits_sound
#print axioms searchLines_sound
#print axioms searchLines_complete
#print axioms raw_denotes
#print axioms raw_conflicted
#print axioms checkout_raw

end Mochi.Forge.Views
