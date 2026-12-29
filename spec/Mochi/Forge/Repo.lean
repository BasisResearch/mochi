import Mochi.Impl.CliInv
import Mochi.Forge.Fold
import Mochi.Impl.Fast.ReadKeys

/-!
# Forge API over the `mochi` repository (C8)

Typed queries over what a `mochi` repository holds, each proved against
Level A/B on every store `mochi` builds (`Good`, which every `Built` state
has: `built_good`).

Queries read a `Src` (store, `main`, each file's document, the head tree,
texts). `Faithful src s` says `src` reads exactly what the reference store
`s` holds; `Src.ofE` reads a reference store, and `Forge/Api.lean` reads the
fast store the `mochi` binary writes (`faithful_ofF`). Every theorem assumes
`Good s` and `Faithful src s`, so the same proved queries run on either.

* `changes`: every submitted change with its dependencies, write set,
  provenance and whether it landed (`mem_changes`), except the `merge heads`
  changes, which record no content and nothing seen: each change's
  dependencies are folded through them (`Forge/Fold.lean`), which keeps the
  past relation between the changes shown (`changes_past_iff`).
* `src.doc f`: the lines of file inode `f` on `main`, or `none` when the file
  is conflicted. Exact: `doc_iff` (it is the document the Level A view
  denotes) and `doc_none` (`none` iff the view is not clean).
* `conflicts`: the conflicted files of `main`, i.e. the conflicted file inodes
  in its tree (`mem_conflicts`). An inode that is not in the tree (removed, or
  re-created by a resolve, which `snapshot` does with any conflicted file) is
  not part of `main`, so its conflict is not one of `main`'s; while the tree
  itself is conflicted no inode is known not to be live and every conflicted
  inode is listed. `conflicts_nil`: with a clean tree, `main` has no
  conflicts iff every file in its tree is clean.
* `blame f`: per-hunk provenance. The file's lines, split into maximal runs
  inserted by the same change, each with that change's id, agent and intent.
  `blame_isSome`: defined exactly when the file is clean. `blame_sound`: the
  hunks concatenate to the denoted document, are maximal, and each line of a
  hunk was inserted by its change, a landed change whose `Meta` the hunk
  carries. `blame_unique`: no other submitted change inserted that line, so
  the attribution is *the* author, not just *an* author.
* `files`: the live files and their paths (`files_sound`: read off the tree
  the Level A tree view denotes).

Brute-force evidence: `tools/forge_check.py`.
-/

namespace Mochi.Forge.Repo

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.BuiltInv Mochi.Impl.BuiltBase

/-! ## The source of answers

Queries read a `Src`: the store and `main`, each file's document, the head
tree's ops and line texts. `Src.ofE` reads them off a reference store;
`Forge/Api.lean` reads them off the fast store `mochi` writes. `Faithful src
s` says `src` reads exactly what `s` holds (texts are display only and carry
no claim); every theorem below assumes it, with `Good s`. -/

structure Src where
  store : List (Change R)
  main : List ChangeId
  doc : Nat → Option Lines.Doc
  tree : List Tree.Op
  text : Nat → Option Bytes

def Src.landed (src : Src) : List (Change R) := src.store.filter fun c => decide (c.id ∈ src.main)

/-- The lines of file inode `f` on `main` of a reference store; `none` if it
is conflicted. -/
def fileDocE (s : EStore) (f : Nat) : Option Lines.Doc := flatten (s.head.get (fileKey f)).asLines

def Src.ofE (s : EStore) (texts : List (Nat × Bytes)) : Src :=
  ⟨s.repo.store, s.repo.main, fileDocE s, (s.head.get treePath).asTree.ops, fun x => texts.lookup x⟩

structure Faithful (src : Src) (s : EStore) : Prop where
  store : src.store = s.repo.store
  main : src.main = s.repo.main
  doc : ∀ f, src.doc f = fileDocE s f
  tree : src.tree = (s.head.get treePath).asTree.ops

theorem faithful_ofE (s : EStore) (texts : List (Nat × Bytes)) : Faithful (Src.ofE s texts) s :=
  ⟨rfl, rfl, fun _ => rfl, rfl⟩

/-! ## Changes -/

structure ChangeInfo where
  id : ChangeId
  deps : List ChangeId
  writes : List Path
  agent : String
  intent : String
  landed : Bool
  deriving Repr, DecidableEq

def ChangeInfo.of (main : List ChangeId) (c : Change R) : ChangeInfo :=
  ⟨c.id, c.deps, c.writes.eraseDups, c.info.agent, c.info.intent, decide (c.id ∈ main)⟩

/-- A change's row with its dependencies folded through `merge heads` changes. -/
def ChangeInfo.folded (S : List (Change R)) (main : List ChangeId) (c : Change R) : ChangeInfo :=
  { ChangeInfo.of main c with deps := Fold.foldedDeps S c }

def changes (src : Src) : List ChangeInfo :=
  (src.store.filter fun c => decide (c.id ∉ Fold.mergeIds src.store)).map (ChangeInfo.folded src.store src.main)

/-! ## Files, conflicts, blame -/

/-- `c` inserted line `x` at key `p`. -/
def Inserts (c : Change R) (p : Path) (x : Lines.OpId) : Prop :=
  ∃ o ∈ lopsAt c p, o.id = x ∧ ∃ u v, o.raw = .ins u v

def isIns (o : Lines.Op) : Bool :=
  match o.raw with
  | .ins _ _ => true
  | .del _ => false

def insertsB (c : Change R) (p : Path) (x : Lines.OpId) : Bool :=
  (lopsAt c p).any fun o => o.id == x && isIns o

/-- Every conflicted file inode, in the tree or not. Inodes at or above
`nidOf` carry no lines. -/
def conflictedInodes (src : Src) : List Nat :=
  (List.range (nidOf src.store)).filter fun f => (src.doc f).isNone

/-- The live files with their paths, read off the head tree. -/
def files (src : Src) : Option (List (Tree.Inode × List String)) := do
  let t ← TreeK.flatten ⟨src.tree⟩
  pure (liveFiles src.tree t)

/-- File inode `f` is part of `main`: it is in the head tree, or the tree is
conflicted (so no inode is known not to be). -/
def InMain (src : Src) (f : Nat) : Prop :=
  files src = none ∨ ∃ fs p, files src = some fs ∧ (f, p) ∈ fs

/-- The conflicted files of `main`: the conflicted inodes in its tree. -/
def conflicts (src : Src) : List Nat :=
  match files src with
  | some fs => (conflictedInodes src).filter fun f => fs.any (·.1 == f)
  | none => conflictedInodes src

/-- The landed change that inserted line `x` at key `p`. -/
def owner (src : Src) (p : Path) (x : Lines.OpId) : Option (Change R) :=
  src.landed.find? fun c => insertsB c p x

/-- A maximal run of lines inserted by one change. -/
structure Hunk where
  change : ChangeId
  agent : String
  intent : String
  lines : List Lines.OpId
  deriving Repr, DecidableEq

def Hunk.single (x : Lines.OpId) (c : Change R) : Hunk := ⟨c.id, c.info.agent, c.info.intent, [x]⟩

/-- Group consecutive lines by the id of the change that owns them. -/
def group : List (Lines.OpId × Change R) → List Hunk
  | [] => []
  | (x, c) :: rest =>
    match group rest with
    | h :: hs => if h.change == c.id then { h with lines := x :: h.lines } :: hs
      else Hunk.single x c :: h :: hs
    | [] => [Hunk.single x c]

/-- One step of `group`, from the right. -/
def groupStep (hs : List Hunk) (y : Lines.OpId × Change R) : List Hunk :=
  match hs with
  | h :: hs => if h.change == y.2.id then { h with lines := y.1 :: h.lines } :: hs
    else Hunk.single y.1 y.2 :: h :: hs
  | [] => [Hunk.single y.1 y.2]

/-- `group` as a loop over the reversed list (`group_eq_groupTR`): its depth
does not grow with the file, so it runs on a browser's stack. -/
def groupTR (l : List (Lines.OpId × Change R)) : List Hunk := l.reverse.foldl groupStep []

theorem group_foldr : ∀ l : List (Lines.OpId × Change R), group l = l.foldr (fun y hs => groupStep hs y) []
  | [] => rfl
  | (x, c) :: rest => by
    rw [List.foldr_cons, ← group_foldr rest]
    simp only [group]
    unfold groupStep
    cases group rest <;> rfl

@[csimp] theorem group_eq_groupTR : @group = @groupTR := by
  funext l; rw [group_foldr, groupTR, List.foldl_reverse]

def blame (src : Src) (f : Nat) : Option (List Hunk) := do
  let d ← src.doc f
  let owned ← d.mapM fun x => (owner src (fileKey f) x).map (x, ·)
  pure (group owned)

/-- What a hunk claims: a nonempty run of lines, each inserted by the landed
change named, whose provenance the hunk carries. -/
def HunkOK (s : EStore) (p : Path) (h : Hunk) : Prop :=
  h.lines ≠ [] ∧ ∃ c ∈ s.repo.landed, c.id = h.change ∧ c.info.agent = h.agent ∧
    c.info.intent = h.intent ∧ ∀ x ∈ h.lines, Inserts c p x

/-- Adjacent hunks belong to different changes. -/
def Maximal : List Hunk → Prop
  | a :: b :: rest => a.change ≠ b.change ∧ Maximal (b :: rest)
  | _ => True

/-! ## Specifications -/

theorem Src.landed_eq {src : Src} {s : EStore} (F : Faithful src s) : src.landed = s.repo.landed := by
  simp [Src.landed, Repo.landed, F.store, F.main]

theorem isIns_iff (o : Lines.Op) : isIns o = true ↔ ∃ u v, o.raw = .ins u v := by
  unfold isIns
  split <;> simp_all

theorem insertsB_iff (c : Change R) (p : Path) (x : Lines.OpId) : insertsB c p x = true ↔ Inserts c p x := by
  simp only [insertsB, Inserts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, isIns_iff]

theorem owner_spec {src : Src} {p : Path} {x : Lines.OpId} {c : Change R} (h : owner src p x = some c) :
    c ∈ src.landed ∧ Inserts c p x := by
  have h' : src.landed.find? (fun c => insertsB c p x) = some c := h
  have hb := List.find?_some h'
  exact ⟨List.mem_of_find?_eq_some h', (insertsB_iff c p x).1 hb⟩

/-- The line content at a file key is the set-defined graggle of the landed ops there. -/
theorem content_fileKey (s : EStore) (f : Nat) :
    s.repo.content (fileKey f) = Store.render (Mochi.opsAt s.repo.landed (fileKey f)) := rfl

theorem denotes_nil : Store.Graggle.Denotes (Store.render []) [] := by
  refine ⟨?_, fun x => ?_, List.nodup_nil, List.Pairwise.nil, fun x hx => ?_⟩
  · rintro ⟨x, hx, -⟩
    exact absurd hx (by simp [Store.render, Lines.inserted])
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hx, -⟩
    exact absurd hx (by simp [Store.render, Lines.inserted])
  · exact absurd hx.1 (by simp [Store.render, Lines.inserted])

theorem fileDocE_iff {s : EStore} (G : Good s) (f : Nat) (d : Lines.Doc) :
    fileDocE s f = some d ↔ Store.Graggle.Denotes (s.repo.content (fileKey f)) d := by
  constructor
  · exact EStore.head_lines_flatten G.run "f" [toString f]
  · intro hd
    have hinv := EStore.head_inv G.run (fileKey f)
    rw [← EStore.head_eq_content G.run (fileKey f)] at hd
    exact flatten_complete hinv (G.histH f) ((LSnap.denotes_iff hinv d).2 hd)

/-- Grouping: the hunks' lines are the lines, in order. -/
theorem group_lines : ∀ l : List (Lines.OpId × Change R), (group l).flatMap (·.lines) = l.map (·.1)
  | [] => rfl
  | (x, c) :: rest => by
    have ih := group_lines rest
    unfold group
    split
    · rename_i h hs hg
      rw [hg] at ih
      split
      · simp only [List.flatMap_cons, List.cons_append, List.map_cons] at ih ⊢
        rw [ih]
      · simp only [List.flatMap_cons, Hunk.single, List.map_cons] at ih ⊢
        rw [← ih]; rfl
    · rename_i hg
      rw [hg] at ih
      simp only [List.flatMap_cons, Hunk.single, List.flatMap_nil, List.map_cons] at ih ⊢
      rw [← ih]; rfl

/-- The head hunk of a group starts with the first line's change. -/
theorem group_head {x : Lines.OpId} {c : Change R} {rest : List (Lines.OpId × Change R)}
    {h : Hunk} {hs : List Hunk} (hg : group ((x, c) :: rest) = h :: hs) : h.change = c.id := by
  unfold group at hg
  split at hg
  · split at hg
    · rename_i h' hs' _ he
      simp only [List.cons.injEq] at hg
      rw [← hg.1]; simpa using he
    · simp only [List.cons.injEq] at hg
      rw [← hg.1]; rfl
  · simp only [List.cons.injEq] at hg
    rw [← hg.1]; rfl

theorem group_maximal : ∀ l : List (Lines.OpId × Change R), Maximal (group l)
  | [] => trivial
  | (x, c) :: rest => by
    have ih := group_maximal rest
    unfold group
    split
    · rename_i h hs hg
      rw [hg] at ih
      split
      · cases hs with
        | nil => trivial
        | cons h2 hs2 => exact ⟨ih.1, ih.2⟩
      · rename_i hne
        exact ⟨fun he => hne (by simp [Hunk.single] at he; simp [he]), ih⟩
    · trivial

/-- Every hunk is nonempty, carries the provenance of a change of the list
with its id, and each of its lines is owned in the list by a change with that id. -/
theorem group_hunk : ∀ (l : List (Lines.OpId × Change R)) (hk : Hunk), hk ∈ group l →
    hk.lines ≠ [] ∧ (∃ q ∈ l, q.2.id = hk.change ∧ q.2.info.agent = hk.agent ∧
      q.2.info.intent = hk.intent) ∧ ∀ y ∈ hk.lines, ∃ q ∈ l, q.1 = y ∧ q.2.id = hk.change
  | [] => fun _ h => absurd h List.not_mem_nil
  | (x, c) :: rest => by
    have ih := group_hunk rest
    have lift : ∀ hk : Hunk, (hk.lines ≠ [] ∧ (∃ q ∈ rest, q.2.id = hk.change ∧ q.2.info.agent = hk.agent ∧
        q.2.info.intent = hk.intent) ∧ ∀ y ∈ hk.lines, ∃ q ∈ rest, q.1 = y ∧ q.2.id = hk.change) →
        (hk.lines ≠ [] ∧ (∃ q ∈ (x, c) :: rest, q.2.id = hk.change ∧ q.2.info.agent = hk.agent ∧
        q.2.info.intent = hk.intent) ∧ ∀ y ∈ hk.lines, ∃ q ∈ (x, c) :: rest, q.1 = y ∧ q.2.id = hk.change) := by
      rintro hk ⟨h1, ⟨q, hq, h2⟩, h3⟩
      exact ⟨h1, ⟨q, List.mem_cons_of_mem _ hq, h2⟩,
        fun y hy => let ⟨q, hq, h⟩ := h3 y hy; ⟨q, List.mem_cons_of_mem _ hq, h⟩⟩
    have single : ∀ hk : Hunk, hk = Hunk.single x c → (hk.lines ≠ [] ∧ (∃ q ∈ (x, c) :: rest, q.2.id = hk.change ∧
        q.2.info.agent = hk.agent ∧ q.2.info.intent = hk.intent) ∧
        ∀ y ∈ hk.lines, ∃ q ∈ (x, c) :: rest, q.1 = y ∧ q.2.id = hk.change) := by
      rintro hk rfl
      refine ⟨by simp [Hunk.single], ⟨(x, c), List.mem_cons_self .., rfl, rfl, rfl⟩, fun y hy => ?_⟩
      simp only [Hunk.single, List.mem_singleton] at hy
      exact ⟨(x, c), List.mem_cons_self .., hy.symm, rfl⟩
    unfold group
    split
    · rename_i h hs hg
      rw [hg] at ih
      split
      · rename_i he
        intro hk hk_mem
        rcases List.mem_cons.1 hk_mem with rfl | hk_mem
        · obtain ⟨h1, hq, h3⟩ := lift h (ih h (List.mem_cons_self ..))
          refine ⟨by simp, hq, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨(y, c), List.mem_cons_self .., rfl, (by simpa using he : h.change = c.id).symm⟩
          · exact h3 y hy
        · exact lift hk (ih hk (List.mem_cons_of_mem _ hk_mem))
      · intro hk hk_mem
        rcases List.mem_cons.1 hk_mem with rfl | hk_mem
        · exact single _ rfl
        · exact lift hk (ih hk hk_mem)
    · intro hk hk_mem
      rw [List.mem_singleton.1 hk_mem]
      exact single _ rfl

/-- `mapM` over owners: succeeds when every line has an owner, and then
pairs each line with its owner. -/
theorem mapM_owner_some {o : Lines.OpId → Option (Change R)} :
    ∀ (d : Lines.Doc), (∀ x ∈ d, (o x).isSome) →
      ∃ l, d.mapM (fun x => (o x).map (x, ·)) = some l
  | [], _ => ⟨[], rfl⟩
  | x :: d, h => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    obtain ⟨l, hl⟩ := mapM_owner_some d (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨(x, c) :: l, by simp [List.mapM_cons, hc, hl]⟩

theorem mapM_owner_spec {o : Lines.OpId → Option (Change R)} :
    ∀ {d : Lines.Doc} {l}, d.mapM (fun x => (o x).map (x, ·)) = some l →
      l.map (·.1) = d ∧ ∀ q ∈ l, o q.1 = some q.2
  | [], l, h => by simp at h; subst h; simp
  | x :: d, l, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨c, hc, rfl⟩, l', hl', rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_owner_spec hl'
    refine ⟨by simp [h1], fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hc
    · exact h2 q hq


theorem built_good {st : State} (h : Built st) : Good st.store := by
  induction h with
  | empty => exact BuiltInv.good_init
  | snapshot _ hW hs ih => exact BuiltMain.good_snapshotFolded ih hW hs
  | merge _ hl ih => exact BuiltMain.good_merge ih hl
  | mergeHeads _ hm ih => exact BuiltMain.good_mergeHeads ih hm
  | chmods _ hm ih => exact BuiltMain.good_chmods ih hm
theorem mem_changes {src : Src} {s : EStore} (F : Faithful src s) {x : ChangeInfo} :
    x ∈ changes src ↔ ∃ c ∈ s.repo.store, c.id ∉ Fold.mergeIds s.repo.store ∧
      x = ChangeInfo.folded s.repo.store s.repo.main c := by
  simp only [changes, F.store, F.main, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hm⟩, rfl⟩; exact ⟨c, hc, hm, rfl⟩
  · rintro ⟨c, hc, hm, rfl⟩; exact ⟨c, ⟨hc, hm⟩, rfl⟩
/-- **The folded history keeps the past.** Between the changes `changes`
lists, a path through their (folded) dependencies exists exactly when one
is in the other's past in the store. -/
theorem changes_past_iff {src : Src} {s : EStore} (F : Faithful src s) {x y : ChangeId}
    (hx : x ∉ Fold.mergeIds s.repo.store) (hy : y ∉ Fold.mergeIds s.repo.store) :
    Agent.Path' ((changes src).flatMap fun i => i.deps.map (i.id, ·)) x y ↔ InPast s.repo.store x y := by
  rw [← Fold.inPast_fold_iff hx hy]
  have : ((changes src).flatMap fun i => i.deps.map (i.id, ·)) = Fold.foldedEdges s.repo.store := by
    simp only [changes, F.store, F.main, Fold.foldedEdges, List.flatMap_map, ChangeInfo.folded, ChangeInfo.of]
  rw [this]
theorem ChangeInfo.of_landed {m : List ChangeId} {c : Change R} :
    (ChangeInfo.of m c).landed = true ↔ c.id ∈ m := by
  simp [ChangeInfo.of]
theorem ChangeInfo.folded_landed {S : List (Change R)} {m : List ChangeId} {c : Change R} :
    (ChangeInfo.folded S m c).landed = true ↔ c.id ∈ m := by
  simp [ChangeInfo.folded, ChangeInfo.of]
section
variable {src : Src} {s : EStore} (G : Good s) (F : Faithful src s)
include G F

theorem doc_iff (f : Nat) (d : Lines.Doc) :
    src.doc f = some d ↔ Store.Graggle.Denotes (s.repo.content (fileKey f)) d := by
  rw [F.doc]; exact fileDocE_iff G f d
theorem doc_none (f : Nat) :
    src.doc f = none ↔ ¬ Store.Graggle.Clean (s.repo.content (fileKey f)) := by
  constructor
  · rintro h ⟨d, hd⟩
    rw [(doc_iff G F f d).2 hd] at h; cases h
  · intro h
    cases hdoc : src.doc f with
    | none => rfl
    | some d => exact absurd ⟨d, (doc_iff G F f d).1 hdoc⟩ h
theorem mem_conflictedInodes (f : Nat) :
    f ∈ conflictedInodes src ↔ ¬ Store.Graggle.Clean (s.repo.content (fileKey f)) := by
  unfold conflictedInodes
  rw [F.store, List.mem_filter, List.mem_range, Option.isNone_iff_eq_none, doc_none G F]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Nat.lt_of_not_le fun hge => h ⟨[], ?_⟩, h⟩
    have : Mochi.opsAt s.repo.landed (fileKey f) = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun o ho => ?_
      obtain ⟨c, hc, ho⟩ := List.mem_flatMap.1 ho
      have := G.keyB c (Store.mem_landed.1 hc).1 f o ho
      omega
    rw [content_fileKey, this]
    exact denotes_nil
/-- **The conflicts of `main`**: the inode is conflicted and in `main`'s tree
(any inode, while the tree is conflicted). -/
theorem mem_conflicts (f : Nat) :
    f ∈ conflicts src ↔ ¬ Store.Graggle.Clean (s.repo.content (fileKey f)) ∧ InMain src f := by
  unfold conflicts InMain
  split
  · next fs hfs =>
    rw [List.mem_filter, mem_conflictedInodes G F, List.any_eq_true]
    constructor
    · rintro ⟨h, ⟨g, p⟩, hm, he⟩
      simp only [beq_iff_eq] at he
      subst he
      exact ⟨h, .inr ⟨fs, p, hfs, hm⟩⟩
    · rintro ⟨h, hn | ⟨fs', p, he, hm⟩⟩
      · rw [hfs] at hn; cases hn
      · rw [hfs] at he; cases he
        exact ⟨h, (f, p), hm, by simp⟩
  · next hfs =>
    rw [mem_conflictedInodes G F]
    exact ⟨fun h => ⟨h, .inl hfs⟩, fun h => h.1⟩
/-- **`main` is clean iff every file in its tree is**: with a clean tree, no
conflicts are listed exactly when each live file's content is clean. A
conflicted inode outside the tree (removed, or re-created by a resolve)
does not count. -/
theorem conflicts_nil {fs : List (Tree.Inode × List String)} (hfs : files src = some fs) :
    conflicts src = [] ↔ ∀ f p, (f, p) ∈ fs → Store.Graggle.Clean (s.repo.content (fileKey f)) := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h f p hm
    exact Classical.byContradiction fun hc => h f ((mem_conflicts G F f).2 ⟨hc, .inr ⟨fs, p, hfs, hm⟩⟩)
  · intro h f hf
    obtain ⟨hc, hn | ⟨fs', p, he, hm⟩⟩ := (mem_conflicts G F f).1 hf
    · rw [hfs] at hn; cases hn
    · rw [hfs] at he; cases he
      exact hc (h f p hm)
omit G in
theorem owner_sound {p : Path} {x : Lines.OpId} {c : Change R} (h : owner src p x = some c) :
    c ∈ s.repo.landed ∧ Inserts c p x := by
  have := owner_spec h
  rw [Src.landed_eq F] at this
  exact this
omit G in
/-- Every line of a clean file has an owner. -/
theorem owner_complete {f : Nat} {d : Lines.Doc}
    (hd : Store.Graggle.Denotes (s.repo.content (fileKey f)) d) {x : Lines.OpId} (hx : x ∈ d) :
    ∃ c, owner src (fileKey f) x = some c := by
  have hv : x ∈ Lines.inserted (Mochi.opsAt s.repo.landed (fileKey f)) := ((hd.2.1 x).1 hx).1
  obtain ⟨o, ho, rfl, u, v, hr⟩ := Lines.Proof.mem_inserted.1 hv
  obtain ⟨c, hc, hoc⟩ := List.mem_flatMap.1 ho
  have hi : insertsB c (fileKey f) o.id = true := (insertsB_iff _ _ _).2 ⟨o, hoc, rfl, u, v, hr⟩
  have hc' : c ∈ src.landed := (Src.landed_eq F) ▸ hc
  exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, hc', hi⟩)
theorem blame_isSome (f : Nat) :
    (blame src f).isSome ↔ Store.Graggle.Clean (s.repo.content (fileKey f)) := by
  unfold blame
  constructor
  · intro h
    cases hdoc : src.doc f with
    | none => simp [hdoc] at h
    | some d => exact ⟨d, (doc_iff G F f d).1 hdoc⟩
  · rintro ⟨d, hd⟩
    rw [(doc_iff G F f d).2 hd]
    obtain ⟨l, hl⟩ := mapM_owner_some (o := owner src (fileKey f)) d
      (fun x hx => Option.isSome_iff_exists.2 (owner_complete F hd hx))
    simp [hl]
theorem blame_sound {f : Nat} {hs : List Hunk} (h : blame src f = some hs) :
    Store.Graggle.Denotes (s.repo.content (fileKey f)) (hs.flatMap (·.lines)) ∧
      (∀ hk ∈ hs, HunkOK s (fileKey f) hk) ∧ Maximal hs := by
  unfold blame at h
  cases hdoc : src.doc f with
  | none => rw [hdoc] at h; cases h
  | some d =>
    rw [hdoc] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨hmap, hown⟩ := mapM_owner_spec hl
    refine ⟨?_, fun hk hk_mem => ?_, group_maximal l⟩
    · rw [group_lines, hmap]; exact (doc_iff G F f d).1 hdoc
    · obtain ⟨hne, ⟨q, hq, hid, hag, hin⟩, hlines⟩ := group_hunk l hk hk_mem
      obtain ⟨hql, -⟩ := owner_sound F (hown q hq)
      refine ⟨hne, q.2, hql, hid, hag, hin, fun y hy => ?_⟩
      obtain ⟨q', hq', rfl, hid'⟩ := hlines y hy
      obtain ⟨hql', hins⟩ := owner_sound F (hown q' hq')
      have : q'.2 = q.2 := Store.eq_of_key_eq G.snodup (Store.mem_landed.1 hql').1
        (Store.mem_landed.1 hql).1 (hid'.trans hid.symm)
      rw [← this]; exact hins
end

/-- Line ids are unique across the store: one inserter per line. -/
theorem inserts_unique {s : EStore} (G : Good s) {p : Path} {x : Lines.OpId} {c c' : Change R}
    (hc : c ∈ s.repo.store) (hc' : c' ∈ s.repo.store) (h : Inserts c p x) (h' : Inserts c' p x) :
    c = c' := by
  obtain ⟨o, ho, rfl, -⟩ := h
  obtain ⟨o', ho', he, -⟩ := h'
  exact Store.eq_of_key_eq G.snodup hc hc' (G.uniq c hc c' hc' p o ho o' ho' he.symm).1
theorem blame_unique {src : Src} {s : EStore} (G : Good s) (F : Faithful src s) {f : Nat}
    {hs : List Hunk} (h : blame src f = some hs) {hk : Hunk}
    (hk_mem : hk ∈ hs) {x : Lines.OpId} (hx : x ∈ hk.lines) {c : Change R}
    (hc : c ∈ s.repo.store) (hi : Inserts c (fileKey f) x) : c.id = hk.change := by
  obtain ⟨-, c0, hc0, hid, -, -, hins⟩ := (blame_sound G F h).2.1 hk hk_mem
  rw [inserts_unique G hc (Store.mem_landed.1 hc0).1 hi (hins x hx), hid]
theorem files_sound {src : Src} {s : EStore} (h : EStore.Run EStore.init s) (F : Faithful src s)
    {fs : List (Tree.Inode × List String)} (hf : files src = some fs) :
    ∃ t, TreeK.flatten ⟨(s.head.get treePath).asTree.ops⟩ = some t ∧
      TGraph.Denotes (s.repo.content treePath) (ofList t) ∧
      fs = liveFiles (s.head.get treePath).asTree.ops t := by
  unfold files at hf
  rw [F.tree] at hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hf
  obtain ⟨t, ht, rfl⟩ := hf
  exact ⟨t, ht, EStore.head_tree_flatten h ht, rfl⟩
end Mochi.Forge.Repo
