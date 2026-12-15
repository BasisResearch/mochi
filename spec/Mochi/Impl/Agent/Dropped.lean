import Mochi.Impl.Agent.Engine
import Mochi.Impl.Agent.Expand
import Mochi.Forge.Repo

/-!
# No silent drops, tree conflicts listed, checkout of a conflicted tree

**The bug (E1 run e1-pilot-C-W1-k3-s00-r3).** Two agents fixed the same
conflict at the same time, in fresh workspaces on different bases. The lines
theory never lets an op be written against a conflicted document (`Lines.Hist`:
its author's view of its past is clean), so `snapshot` resolves a conflicted
file by removing its inode from the tree and making it again under a new
inode. The first fix (change 8) had not seen the other agent's landing
(change 6), whose lines went into the old inode. Once change 8 removed that
inode, change 6's lines were in no file of `main` and in no listing: the
landing came out clean, and `mochi conflicts` (which since change 31 counts
only inodes in the tree) showed nothing for them. Change 6's own conflicted
landing then read as resolved. The second fix made a new inode at the same
path as the first, which conflicted the tree, and no item named a file to
resolve; `workspace new` and `refresh` refused a conflicted tree.

**What is stated here.**

* `gone src f`: inode `f` has no place on `main` (no alive candidate puts it
  anywhere).
* `settles src f c r`: landed change `r` saw `c` (strictly) and either removed
  `f` itself (its workspace showed `f` with `c`'s lines) or is a resolve naming
  `F<f>` (`mochi conflicts` showed `c`'s lines as dropped edits). Having `c` in
  one's past is not enough: lines on an inode with no place on `main` are in no
  checkout.
* `dropped src`: every gone inode with landed edits that no landed change
  settles, with those changes. `mochi conflicts` lists each as `F<f>`.
* `no_silent_drop`: every landed edit to a file inode is on an inode with a
  place on `main`, or settled, or listed in `dropped`.
* `treeConflicts ops`: the inodes a conflicted tree involves (no single place,
  no rooted parent, or a place shared with another inode).
  `treeConflicts_nil`: if none, the tree is clean, and flattens to
  `lenientPlaces`. So a conflicted tree always lists an inode.
* `lenientTree ops`: a tree for every op set (rooted entries with one place;
  later inodes sharing a place get the name `NAME~F<inode>`), and
  `lenientTree_clean`: on a clean tree it is exactly `flatten`'s. Checkout and
  refresh use it, so they work on a conflicted `main`.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.TreeK Mochi.Tree Mochi.Forge

/-- The last location the tree ops give inode `f` (its `mk`, or its last `mv`). -/
def lastLoc (ops : List Tree.Op) (f : Tree.Inode) : Option Tree.Loc :=
  ops.foldl (fun acc o => match o.raw with
    | .mk p n _ => if o.id == f then some (p, n) else acc
    | .mv g p n => if g == f then some (p, n) else acc
    | .chmod g p n _ => if g == f then some (p, n) else acc
    | .rm _ => acc) none

/-- The last known path of inode `f`, even if it is removed, conflicted or the
tree is not clean (display only). -/
def lastPath (ops : List Tree.Op) : Nat → Tree.Inode → Option (List String)
  | 0, _ => none
  | k + 1, f => do
    let (p, n) ← lastLoc ops f
    match p with
    | .root => pure [n]
    | .inode d => (lastPath ops k d).map (· ++ [n])

/-! ## Dropped edits -/

/-- The file inode a key holds, if it is a file key. -/
def keyInode : Path → Option Nat
  | ["f", n] => n.toNat?
  | _ => none

/-- `r` removes inode `f` (a tree `rm`). -/
def removesB (r : Change R) (f : Nat) : Bool :=
  (r.opsAt treePath).any fun (o : Tree.Op) => o.raw == .rm f

/-- Inode `f` has no place on `main`. -/
def gone (src : Repo.Src) (f : Nat) : Bool := placeOf src.tree f == some none

def lastPathOf (src : Repo.Src) (f : Nat) : Option (List String) :=
  lastPath src.tree (src.tree.length + 1) f

/-- The conflict ids a change names as resolved: the words after its intent's
last `resolve ` (`mochi resolve ID... ` records its intent as `[I; ]resolve ID...`). -/
def resolvedIds (r : Change R) : List String :=
  match (r.info.intent.splitOn "resolve ").getLast? with
  | some rest => if (r.info.intent.splitOn "resolve ").length ≥ 2 then rest.splitOn " " else []
  | none => []

/-- `r` saw `c` and decided about `c`'s edits to `f`. Only two changes can
have had those lines in view: one that removed `f` (its workspace showed `f`
with them), and a resolve naming `F<f>` (`mochi conflicts` showed them as
dropped edits). A change that merely has `c` in its past cannot have seen
lines that sit on an inode with no place on `main`. -/
def settles (_src : Repo.Src) (f : Nat) (c r : Change R) : Bool :=
  reachB (depPairs _src.store) r.id c.id && (removesB r f || (resolvedIds r).contains s!"F{f}")

/-- The landed changes whose edits to gone inode `f` nobody settled. -/
def droppedBy (src : Repo.Src) (f : Nat) : List ChangeId :=
  (src.landed.filter fun c => decide (fileKey f ∈ c.writes) && !src.landed.any (settles src f c)).map (·.id)

/-- The file inodes landed changes write. -/
def writtenInodes (src : Repo.Src) : List Nat :=
  (src.landed.flatMap fun c => c.writes.filterMap keyInode).eraseDups

/-- Gone inodes with unsettled landed edits, and those changes. -/
def dropped (src : Repo.Src) : List (Nat × List ChangeId) :=
  (writtenInodes src).filterMap fun f =>
    if gone src f then match droppedBy src f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem mem_droppedBy {src : Repo.Src} {f : Nat} {i : ChangeId} :
    i ∈ droppedBy src f ↔ ∃ c ∈ src.landed, c.id = i ∧ fileKey f ∈ c.writes ∧
      ∀ r ∈ src.landed, settles src f c r = false := by
  unfold droppedBy
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, Bool.not_eq_true]
  constructor
  · rintro ⟨c, ⟨hc, hw, hs⟩, rfl⟩
    exact ⟨c, hc, rfl, hw, hs⟩
  · rintro ⟨c, hc, rfl, hw, hs⟩
    exact ⟨c, ⟨hc, hw, hs⟩, rfl⟩

theorem keyInode_fileKey (f : Nat) : keyInode (fileKey f) = some f := by
  simp [keyInode, fileKey, Nat.toNat?_repr]

theorem mem_writtenInodes {src : Repo.Src} {c : Change R} (hc : c ∈ src.landed) {f : Nat}
    (hw : fileKey f ∈ c.writes) : f ∈ writtenInodes src := by
  unfold writtenInodes
  rw [List.mem_eraseDups]
  exact List.mem_flatMap.2 ⟨c, hc, List.mem_filterMap.2 ⟨_, hw, keyInode_fileKey f⟩⟩

theorem mem_dropped {src : Repo.Src} {f : Nat} {cs : List ChangeId} :
    (f, cs) ∈ dropped src ↔ f ∈ writtenInodes src ∧ gone src f = true ∧ cs = droppedBy src f ∧ cs ≠ [] := by
  unfold dropped
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, h⟩
    split at h
    · next hgone =>
      split at h
      · cases h
      · next ds hds =>
        cases h
        exact ⟨hg, hgone, rfl, by intro h; exact hds h⟩
    · cases h
  · rintro ⟨hf, hg, rfl, hne⟩
    refine ⟨f, hf, ?_⟩
    rw [if_pos hg]
    split
    · next h => exact absurd h hne
    · rfl

/-- **No silent drop.** Every landed edit to a file inode is on an inode that
has a place on `main` (or a conflicted place, which `treeConflicts` lists), or
a landed change that saw it removed the file or rewrote its path, or it is
listed in `dropped` (so `mochi conflicts` shows it). -/
theorem no_silent_drop (src : Repo.Src) {c : Change R} (hc : c ∈ src.landed) {f : Nat}
    (hw : fileKey f ∈ c.writes) :
    gone src f = false ∨ (∃ r ∈ src.landed, settles src f c r = true) ∨
      ∃ cs, (f, cs) ∈ dropped src ∧ c.id ∈ cs := by
  cases hg : gone src f
  · exact .inl rfl
  · right
    by_cases hs : ∃ r ∈ src.landed, settles src f c r = true
    · exact .inl hs
    · right
      have hin : c.id ∈ droppedBy src f :=
        mem_droppedBy.2 ⟨c, hc, rfl, hw, fun r hr => by
          cases h : settles src f c r
          · rfl
          · exact absurd ⟨r, hr, h⟩ hs⟩
      exact ⟨_, mem_dropped.2 ⟨mem_writtenInodes hc hw, hg, rfl, List.ne_nil_of_mem hin⟩, hin⟩

/-- **Settled means seen and decided.** A change that settles `c`'s edits to
`f` saw `c`, and removed `f` (with them in its view) or is a resolve naming
`F<f>` (with them listed). -/
theorem settles_sound {src : Repo.Src} {f : Nat} {c r : Change R} (h : settles src f c r = true) :
    reachB (depPairs src.store) r.id c.id = true ∧
      (removesB r f = true ∨ s!"F{f}" ∈ resolvedIds r) := by
  unfold settles at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  exact h

/-! ## Tree conflicts -/

/-- The entries with exactly one place. -/
def lenientPlaces (ops : List Tree.Op) : List (Inode × Loc) :=
  (support ops).filterMap fun f => match placeOf ops f with
    | some (some l) => some (f, l)
    | _ => none

/-- The inodes a conflicted tree involves: no single place (a zombie or
parallel moves), not rooted (a removed or cyclic parent), or sharing a place
with another inode. -/
def treeConflicts (ops : List Tree.Op) : List Inode :=
  let t := lenientPlaces ops
  let R := TreeK.grow t (t.length + 1) []
  ((support ops).filter fun f => placeOf ops f == none) ++
    (t.filter fun e => !R.contains e.1 || t.any fun e' => e'.2 == e.2 && e'.1 != e.1).map (·.1)

theorem foldr_places_lenient (ops : List Tree.Op) : ∀ (fs : List Inode), (∀ f ∈ fs, placeOf ops f ≠ none) →
    fs.foldr (fun f acc => acc.bind fun t =>
      (placeOf ops f).map fun x => match x with
        | none => t
        | some l => (f, l) :: t) (some []) =
    some (fs.filterMap fun f => match placeOf ops f with
      | some (some l) => some (f, l)
      | _ => none)
  | [], _ => rfl
  | f :: fs, h => by
    rw [List.foldr_cons, foldr_places_lenient ops fs (fun g hg => h g (List.mem_cons_of_mem _ hg)),
      List.filterMap_cons]
    have hf := h f List.mem_cons_self
    simp only [Option.bind_some]
    cases hp : placeOf ops f with
    | none => exact absurd hp hf
    | some x => cases x <;> rfl

theorem placesOf_lenient {ops : List Tree.Op} (h : ∀ f ∈ support ops, placeOf ops f ≠ none) :
    placesOf ops = some (lenientPlaces ops) :=
  foldr_places_lenient ops _ h

/-- **A conflicted tree lists an inode.** If `treeConflicts` is empty, the tree
is clean: it flattens, to `lenientPlaces`. -/
theorem treeConflicts_nil {ops : List Tree.Op} (h : treeConflicts ops = []) :
    flatten ⟨ops⟩ = some (lenientPlaces ops) := by
  unfold treeConflicts at h
  rw [List.append_eq_nil_iff, List.filter_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hp : ∀ f ∈ support ops, placeOf ops f ≠ none := fun f hf he => by
    have := h1 f hf; simp [he] at this
  unfold flatten
  dsimp only
  rw [placesOf_lenient hp, Option.bind_some]
  have hr : rootedAll (lenientPlaces ops) = true := by
    unfold rootedAll
    rw [List.all_eq_true]
    intro e he
    have := h2 e he
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at this
    exact this.1
  have hd : distinctPlaces (lenientPlaces ops) = true := by
    unfold distinctPlaces
    rw [List.all_eq_true]
    intro e he
    rw [List.all_eq_true]
    intro e' he'
    have h3 := h2 e' he'
    rw [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false] at h3
    have h4 := h3.2 e he
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases hl : e.2 = e'.2
    · exact .inr (Classical.byContradiction fun hne => h4 (by simp [hl, hne]))
    · exact .inl hl
  rw [hr, hd]
  rfl

/-- `n` with `~F<f>` appended: the name a later inode sharing a place gets. -/
def clashName (n : Name) (f : Inode) : Name := n ++ "~F" ++ toString f

/-- A tree for any op set: the rooted entries with one place; an inode that
shares its place with a smaller inode is shown at `NAME~F<inode>`. -/
def lenientTree (ops : List Tree.Op) : List (Inode × Loc) :=
  let t := lenientPlaces ops
  let R := TreeK.grow t (t.length + 1) []
  (t.filter fun e => R.contains e.1).map fun e =>
    if t.any (fun e' => e'.2 == e.2 && e'.1 < e.1) then (e.1, (e.2.1, clashName e.2.2 e.1)) else e

theorem flatten_places {ops : List Tree.Op} {t : List (Inode × Loc)} (h : flatten ⟨ops⟩ = some t) :
    placesOf ops = some t ∧ rootedAll t = true ∧ distinctPlaces t = true := by
  unfold flatten at h
  dsimp only at h
  cases hp : placesOf ops with
  | none => rw [hp] at h; cases h
  | some t' =>
    rw [hp, Option.bind_some] at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · cases h

theorem foldr_places_some (ops : List Tree.Op) : ∀ (fs : List Inode) (t : List (Inode × Loc)),
    fs.foldr (fun f acc => acc.bind fun t =>
      (placeOf ops f).map fun x => match x with
        | none => t
        | some l => (f, l) :: t) (some []) = some t → ∀ f ∈ fs, placeOf ops f ≠ none
  | [], _, _, f, hf => by cases hf
  | g :: gs, t, h, f, hf => by
    rw [List.foldr_cons] at h
    cases hr : List.foldr (fun f acc => acc.bind fun t =>
        (placeOf ops f).map fun x => match x with
          | none => t
          | some l => (f, l) :: t) (some []) gs with
    | none => rw [hr] at h; cases h
    | some t' =>
      rw [hr, Option.bind_some] at h
      rcases List.mem_cons.1 hf with rfl | hf
      · intro he; rw [he] at h; cases h
      · exact foldr_places_some ops gs t' hr f hf

theorem placesOf_some {ops : List Tree.Op} {t : List (Inode × Loc)} (h : placesOf ops = some t) :
    ∀ f ∈ support ops, placeOf ops f ≠ none :=
  foldr_places_some ops _ t h

/-- **On a clean tree, the lenient tree is the tree.** -/
theorem lenientTree_clean {ops : List Tree.Op} {t : List (Inode × Loc)} (h : flatten ⟨ops⟩ = some t) :
    lenientTree ops = t := by
  obtain ⟨hp, hr, hd⟩ := flatten_places h
  have ht : lenientPlaces ops = t := by
    rw [placesOf_lenient (placesOf_some hp)] at hp
    exact Option.some.inj hp
  unfold lenientTree
  dsimp only
  rw [ht]
  unfold rootedAll at hr
  rw [List.filter_eq_self.2 (fun e he => (List.all_eq_true.1 hr) e he)]
  conv => rhs; rw [← List.map_id t]
  apply List.map_congr_left
  intro e he
  rw [if_neg]
  · rfl
  · rw [Bool.not_eq_true, List.any_eq_false]
    intro e' he'
    unfold distinctPlaces at hd
    have := (List.all_eq_true.1 ((List.all_eq_true.1 hd) e he)) e' he'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
    intro hl hlt
    rcases this with h1 | h1
    · exact h1 hl.symm
    · exact Nat.lt_irrefl _ (h1 ▸ hlt)

end Mochi.Impl.Agent
