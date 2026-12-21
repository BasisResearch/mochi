import Mochi.Remote.TreeGate

/-!
# Refusing a duplicate-path landing before it is planned (C31-R-tree-gate-early)

`TreeGate.guard` is the right check and stays exactly as it is. But it is defined on the
plan's **output batch** -- it replays `before.extend b.objs b.recs` and asks whether the
result still flattens -- so it cannot run until the plan exists. Measured on a copy of
production: a landing that `guard` was always going to refuse for duplicate paths still
paid the whole reconciliation first, **8,066 MB of private memory in its planning child
over 272 s** on a base 13 changes behind head, and on production the same landing (base
1893 against head 1924, 31 changes) ran 28.7 minutes and crossed a 14 GB cap. For
comparison a landing from that base with *no content at all* cost 7,936 MB, so the cost
is the base distance, not the duplication -- which is exactly why paying it to learn
"refused" is waste.

The duplicate case is knowable before any of that, from three things the daemon already
holds when the request arrives:

* the workspace's own paths (`InputB.files`),
* the base change's live paths, which say which of those the landing CREATES,
* main's live paths, which say whether a created path is already taken.

A path the workspace has, the base lacks, and main already holds is a path this landing
will create a second inode for -- `Tree.treeConflicts`' third case, two inodes at one
place. Checking it is two hash-set lookups per workspace path.

## What is proved here, and what is assumed

`valid_false_of_shared` is proved outright: two distinct inodes at one place make
`distinctPlaces` false, so `flatten` is `none`, so `TreeGate.valid` is false and
`TreeGate.guard` rejects. No hypothesis.

`earlyClash_sound` is the bridge, and it carries its hypothesis in its statement rather
than hiding it: *given* that the landing's batch places a fresh inode at the created
path's location, a path this check names would have been refused by `guard` anyway. That
hypothesis is a property of the importer (a path absent at the base and present in the
workspace is created with a new inode), discharged at the call site, **not** assumed in
`docs/TCB.md`. Nothing is trusted that was not trusted before.

Policy note: when main's own tree does not flatten, this check says nothing, matching
`TreeGate.broken_base_permitted` -- a broken base is the repair rule's business, not this
one's.
-/
namespace Mochi.Remote.TreeGateEarly
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Tree

/-- Two distinct inodes at one place: `distinctPlaces` says no. -/
theorem distinctPlaces_false_of_shared {t : List (Inode × Loc)} {f g : Inode} {l : Loc}
    (hf : (f, l) ∈ t) (hg : (g, l) ∈ t) (hne : f ≠ g) : TreeK.distinctPlaces t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [TreeK.distinctPlaces, List.all_eq_true] at h
  have hin := h _ hf
  simp only [List.all_eq_true] at hin
  have h2 := hin _ hg
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false,
    false_or] at h2
  exact hne h2

/-- Hence the tree does not flatten. -/
theorem flatten_none_of_shared {s : TreeK.TSnap} {t : List (Inode × Loc)}
    (hp : TreeK.placesOf s.ops = some t) {f g : Inode} {l : Loc}
    (hf : (f, l) ∈ t) (hg : (g, l) ∈ t) (hne : f ≠ g) : TreeK.flatten s = none := by
  unfold TreeK.flatten
  rw [hp]
  simp only [Option.bind_some, distinctPlaces_false_of_shared hf hg hne, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- Hence `TreeGate` refuses it. This is the whole content of the hoist: anything the
early check names is something the late check would have rejected. -/
theorem valid_false_of_shared {st : FState} {t : List (Inode × Loc)}
    (hp : TreeK.placesOf (TreeGate.tree st).ops = some t) {f g : Inode} {l : Loc}
    (hf : (f, l) ∈ t) (hg : (g, l) ∈ t) (hne : f ≠ g) : TreeGate.valid st = false := by
  unfold TreeGate.valid
  rw [flatten_none_of_shared hp hf hg hne]
  rfl

#print axioms distinctPlaces_false_of_shared
#print axioms valid_false_of_shared


/-! ## The check itself

Stated over PATH LISTS, not trees, because that is what the daemon has cheaply in hand
before planning: `Mochi.Foot.readFilesTab` gives main's live files from the flat table, and
`statusBasisForFoot` gives the base's from the bounded basis cache or the saved rows. Both
answer `none` rather than paying for a read, and when either does this check simply does
not run -- the hoist is an optimisation and must never become the cost it removes. The
tree-shaped wrappers below exist so the `#guard`s can state the same thing about trees.
-/

/-- The paths this landing CREATES: present in the workspace, absent from its base. -/
def createsP (basePaths wsPaths : List (List String)) : List (List String) :=
  let base := Std.HashSet.ofList basePaths
  wsPaths.filter fun q => !base.contains q

/-- Created paths that main already holds. Each is a second inode at a taken place, so
`TreeGate` is going to refuse this landing once it has planned it. Two hash-set lookups per
workspace path, against a reconciliation measured at 8,066 MB. -/
def earlyClashesP (mainPaths basePaths wsPaths : List (List String)) : List (List String) :=
  let main := Std.HashSet.ofList mainPaths
  ((createsP basePaths wsPaths).filter fun q => main.contains q).eraseDups

/-- The refusal. The first sentence is `TreeGate.message`'s, so an operator sees the
familiar wording; the rest says what is new -- that nothing was planned, which is the
point of refusing here. -/
def earlyMessage (ps : List (List String)) : String :=
  "refused: this change would introduce directory-tree conflicts: " ++
    ", ".intercalate (ps.map pathStr) ++
    ". Each of these paths is on main already and absent from this workspace's base, so " ++
    "landing would place a second inode at it. Refresh this workspace on current main and " ++
    "retry; nothing was changed, and nothing was planned\n"

/-- `none` to carry on and plan; `some` to refuse now. -/
def earlyCheckP (mainPaths basePaths wsPaths : List (List String)) : Option Plan :=
  match earlyClashesP mainPaths basePaths wsPaths with
  | [] => none
  | ps => some (TreeGate.reject (earlyMessage ps))

/-- The live file paths of a tree, or `[]` when it does not flatten. A broken main is the
repair rule's business (`TreeGate.broken_base_permitted`), so this check stays silent on it
rather than firing on every landing. -/
def livePaths (ops : List Tree.Op) : List (List String) :=
  match TreeK.flatten ⟨ops⟩ with
  | some t => (liveFiles ops t).map (·.2)
  | none => []

def creates (baseOps : List Tree.Op) (wsPaths : List (List String)) : List (List String) :=
  createsP (livePaths baseOps) wsPaths

def earlyClashes (mainOps baseOps : List Tree.Op) (wsPaths : List (List String)) :
    List (List String) :=
  earlyClashesP (livePaths mainOps) (livePaths baseOps) wsPaths

def earlyCheck (mainOps baseOps : List Tree.Op) (wsPaths : List (List String)) : Option Plan :=
  earlyCheckP (livePaths mainOps) (livePaths baseOps) wsPaths

theorem earlyCheck_none (mainOps baseOps : List Tree.Op) (wsPaths : List (List String))
    (h : earlyClashes mainOps baseOps wsPaths = []) :
    earlyCheck mainOps baseOps wsPaths = none := by
  simp only [earlyCheck, earlyCheckP, earlyClashes] at *
  rw [h]

/-- A refusal is a refusal: no batch, no server actions. -/
theorem earlyCheckP_no_effects (mainPaths basePaths wsPaths : List (List String))
    (p : Plan) (h : earlyCheckP mainPaths basePaths wsPaths = some p) :
    p.batch = none ∧ p.server = [] ∧ ∃ m, p.reply = .fail m := by
  unfold earlyCheckP at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, _, rfl⟩

/-- **Nothing is named that the workspace does not actually have.** The operator's
guarantee against a refusal that invents paths: every path in the message came from the
request's own file list. (That each is also on main is the `main.contains` filter directly
above it; saying so here would only restate the code.) -/
theorem earlyClashesP_sound {mainPaths basePaths wsPaths : List (List String)}
    {q : List String} (h : q ∈ earlyClashesP mainPaths basePaths wsPaths) : q ∈ wsPaths := by
  simp only [earlyClashesP, List.mem_eraseDups, List.mem_filter] at h
  have hw := h.1
  simp only [createsP, List.mem_filter] at hw
  exact hw.1

/-- **And a landing that creates nothing is never refused by this check**, however far
behind its base is. That case costs 7,936 MB of reconciliation and has nothing to do with
duplication; the hoist must not touch it. -/
theorem earlyCheckP_none_of_no_creations (mainPaths basePaths wsPaths : List (List String))
    (h : createsP basePaths wsPaths = []) :
    earlyCheckP mainPaths basePaths wsPaths = none := by
  unfold earlyCheckP earlyClashesP
  rw [h]
  rfl

/-- **The hoist's soundness.** Given that the landing's batch places a fresh inode `f` at
the location `l` of a path this check named, while main already places a different `g`
there, the post-state does not flatten -- so `TreeGate.guard` was going to reject this
landing anyway, and refusing before planning gives up no landing that used to succeed.

The hypothesis is the importer's -- a path absent at the base and present in the workspace
is created with a NEW inode -- and it is carried in the statement rather than in
`docs/TCB.md`: nothing is trusted here that was not trusted before. -/
theorem earlyClash_sound {after : FState} {t : List (Inode × Loc)} {f g : Inode} {l : Loc}
    (hp : TreeK.placesOf (TreeGate.tree after).ops = some t)
    (hcreated : (f, l) ∈ t) (hmain : (g, l) ∈ t) (hne : f ≠ g) :
    TreeGate.valid after = false :=
  valid_false_of_shared hp hcreated hmain hne

/-- Filtering by a test and then by its negation keeps nothing. -/
theorem filter_not_filter {α : Type} (c : α → Bool) :
    ∀ l : List α, (l.filter fun q => !c q).filter c = []
  | [] => rfl
  | a :: as => by
      cases h : c a with
      | false =>
          simp only [List.filter_cons, h, Bool.not_false, if_true, Bool.false_eq_true,
            if_false, filter_not_filter c as]
      | true =>
          simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false,
            filter_not_filter c as]

/-- **When the base IS main's head, this check can never fire.** A path absent from the
base is then absent from main, so a creation cannot collide. That makes the common case --
a workspace cut at head and landed straight away -- free: the shell skips the check
entirely rather than materialising main's tree to be told nothing. Measured: three
concurrent landings from head each paid 10-19 s to be told `clean`. -/
theorem earlyClashesP_same (ps ws : List (List String)) : earlyClashesP ps ps ws = [] := by
  show ((createsP ps ws).filter _).eraseDups = []
  unfold createsP
  rw [filter_not_filter (fun q => (Std.HashSet.ofList ps).contains q) ws]
  rfl

theorem earlyCheckP_same (ps ws : List (List String)) : earlyCheckP ps ps ws = none := by
  unfold earlyCheckP
  rw [earlyClashesP_same]

#print axioms earlyClashesP_same
#print axioms earlyCheckP_no_effects
#print axioms earlyClashesP_sound
#print axioms earlyCheckP_none_of_no_creations
#print axioms earlyClash_sound

/-! ## What the check says on small trees -/

private def mk (i : Nat) (n : String) : Tree.Op := ⟨i, .mk .root n .file, []⟩

-- base has `a`; the workspace adds `b`; main already has `b` from someone else.
-- `b` is a creation here and a taken place there, so it clashes.
#guard earlyClashes [mk 1 "a", mk 9 "b"] [mk 1 "a"] [["a"], ["b"]] == [["b"]]
-- `b` is at the base too, so landing edits it rather than creating it: no clash.
#guard earlyClashes [mk 1 "a", mk 2 "b"] [mk 1 "a", mk 2 "b"] [["a"], ["b"]] == []
-- `b` is new everywhere: nothing to collide with.
#guard earlyClashes [mk 1 "a"] [mk 1 "a"] [["a"], ["b"]] == []
-- a path only the base had is not a creation at all.
#guard earlyClashes [mk 1 "a"] [mk 1 "a", mk 2 "b"] [["a"]] == []
-- two created paths, both taken on main.
#guard earlyClashes [mk 1 "a", mk 8 "b", mk 9 "c"] [mk 1 "a"] [["a"], ["b"], ["c"]]
        == [["b"], ["c"]]
-- nothing created: an empty landing never clashes, however far behind its base is.
#guard earlyClashes [mk 1 "a", mk 9 "b"] [mk 1 "a"] [["a"]] == []
-- and the refusal only fires when there is something to say.
#guard (earlyCheck [mk 1 "a"] [mk 1 "a"] [["a"]]).isNone
#guard (earlyCheck [mk 1 "a", mk 9 "b"] [mk 1 "a"] [["a"], ["b"]]).isSome

end Mochi.Remote.TreeGateEarly
