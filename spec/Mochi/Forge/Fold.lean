import Mochi.Impl.Agent.Reach
import Mochi.Spec.History

/-!
# Folding `merge heads` changes out of the history

**When a `merge heads` change appears.** A workspace lands on the change it
was made from (`snapshot --on N`, then `merge`). If `main` moved meanwhile,
the landed change depends on `N` only, so `main` now has two heads. The next
command that needs one change to stand on (`workspace new --base head`,
`refresh`) first lands a change with no edits whose dependencies are the
heads (`merge-heads`, intent `merge heads`), and works on it. Such a change
records no content and nothing an agent saw: only that the heads were joined.

**Why it is not removed from the store.** The other way to avoid it would be
for the landing itself to depend on the other heads. But a change's
dependencies are what it saw: stale flags (`InPast`), the sides of a
conflict and blame's provenance all read them, and the landing did not see
the other heads. So the store keeps the change, and the history shows its
meaning instead: each change's dependencies with the `merge heads` changes
folded through.

* `foldDeps M E ds`: each dependency, or, for a `merge heads` change, the
  changes it reaches through `merge heads` changes only, stopping at the
  first change that is not one.
* `fold_path_iff` (any graph, any set `M` of folded vertices): between
  vertices outside `M`, the folded graph has a path iff the original does.
* `inPast_fold_iff`: so, for the store, a change that is not a `merge heads`
  change is in the past of another such change through the folded
  dependencies exactly when it is in its past (`InPast`). The folded history
  keeps every other change, its provenance and the whole past relation.
-/

namespace Mochi.Forge.Fold

open Mochi.Impl.Agent

section Graph
variable {α : Type} [DecidableEq α]

/-- The edges leaving a vertex of `M`. -/
def outOf (M : List α) (E : List (α × α)) : List (α × α) := E.filter fun e => decide (e.1 ∈ M)

/-- Each of `ds`, or what it reaches through `M` only; never a vertex of `M`. -/
def foldDeps (M : List α) (E : List (α × α)) (ds : List α) : List α :=
  ((ds.flatMap fun d => d :: reachSet (outOf M E) d).filter fun y => decide (y ∉ M)).eraseDups

/-- The folded graph: each vertex outside `M` to its folded successors. -/
def foldEdges (M : List α) (E : List (α × α)) (V : List α) : List (α × α) :=
  (V.filter fun x => decide (x ∉ M)).flatMap fun x =>
    (foldDeps M E ((E.filter fun e => e.1 = x).map (·.2))).map (x, ·)

omit [DecidableEq α] in
theorem path_mono {E E' : List (α × α)} (h : ∀ e ∈ E, e ∈ E') {a b : α} (p : Path' E a b) : Path' E' a b := by
  induction p with
  | edge he => exact .edge (h _ he)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem mem_foldDeps {M : List α} {E : List (α × α)} {ds : List α} {y : α} :
    y ∈ foldDeps M E ds ↔ y ∉ M ∧ ∃ d ∈ ds, d = y ∨ Path' (outOf M E) d y := by
  unfold foldDeps
  rw [List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
  simp only [decide_eq_true_eq, List.mem_cons]
  constructor
  · rintro ⟨⟨d, hd, h⟩, hy⟩
    refine ⟨hy, d, hd, ?_⟩
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr ((reachB_iff _ _ _).1 (List.contains_iff_mem.2 h))
  · rintro ⟨hy, d, hd, h⟩
    refine ⟨⟨d, hd, ?_⟩, hy⟩
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (List.contains_iff_mem.1 ((reachB_iff _ _ _).2 h))

theorem mem_foldEdges {M : List α} {E : List (α × α)} {V : List α} {x y : α} :
    (x, y) ∈ foldEdges M E V ↔ x ∈ V ∧ x ∉ M ∧ y ∉ M ∧
      ∃ d, (x, d) ∈ E ∧ (d = y ∨ Path' (outOf M E) d y) := by
  unfold foldEdges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x', hx', hm⟩
    obtain ⟨y', hy', he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hv, hxm⟩ := List.mem_filter.1 hx'
    obtain ⟨hy, d, hd, h⟩ := mem_foldDeps.1 hy'
    obtain ⟨e, he0, rfl⟩ := List.mem_map.1 hd
    obtain ⟨he1, hex⟩ := List.mem_filter.1 he0
    simp only [decide_eq_true_eq] at hex hxm
    subst hex
    exact ⟨hv, hxm, hy, e.2, he1, h⟩
  · rintro ⟨hv, hxm, hy, d, hd, h⟩
    refine ⟨x, List.mem_filter.2 ⟨hv, by simpa using hxm⟩, List.mem_map.2 ⟨y, ?_, rfl⟩⟩
    exact mem_foldDeps.2 ⟨hy, d, List.mem_map.2 ⟨(x, d), List.mem_filter.2 ⟨hd, by simp⟩, rfl⟩, h⟩

/-- Paths built one edge at a time at the end. -/
inductive Chain (E : List (α × α)) : α → α → Prop
  | edge {a b} : (a, b) ∈ E → Chain E a b
  | snoc {a b c} : Chain E a b → (b, c) ∈ E → Chain E a c

omit [DecidableEq α] in
theorem Chain.append {E : List (α × α)} {a b c : α} (h₂ : Chain E b c) :
    Chain E a b → Chain E a c := by
  induction h₂ with
  | edge he => exact fun h => .snoc h he
  | snoc _ he ih => exact fun h => .snoc (ih h) he

omit [DecidableEq α] in
theorem chain_of_path {E : List (α × α)} {a b : α} (h : Path' E a b) : Chain E a b := by
  induction h with
  | edge he => exact .edge he
  | trans _ _ ih₁ ih₂ => exact ih₂.append ih₁

/-- Folding keeps the paths that start outside `M`: one ending outside `M`
is a folded path, and one ending in `M` is a folded path (or nothing)
followed by an edge into `M` and a walk through `M`. -/
theorem chain_fold {M : List α} {E : List (α × α)} {V : List α} (hV : ∀ e ∈ E, e.1 ∈ V)
    {a b : α} (h : Chain E a b) (ha : a ∉ M) :
    (b ∉ M → Path' (foldEdges M E V) a b) ∧
    (b ∈ M → ∃ a', (a' = a ∨ Path' (foldEdges M E V) a a') ∧ a' ∉ M ∧
      ∃ d, (a', d) ∈ E ∧ (d = b ∨ Path' (outOf M E) d b)) := by
  induction h with
  | @edge c he =>
    refine ⟨fun hc => .edge (mem_foldEdges.2 ⟨hV _ he, ha, hc, c, he, .inl rfl⟩),
      fun _ => ⟨a, .inl rfl, ha, c, he, .inl rfl⟩⟩
  | @snoc b c _ he ih =>
    by_cases hb : b ∈ M
    · obtain ⟨a', ha', hma', d, hd, hdb⟩ := ih.2 hb
      have hbc : (b, c) ∈ outOf M E := List.mem_filter.2 ⟨he, by simpa using hb⟩
      have hdc : Path' (outOf M E) d c := by
        rcases hdb with rfl | p
        · exact .edge hbc
        · exact .trans p (.edge hbc)
      refine ⟨fun hc => ?_, fun _ => ⟨a', ha', hma', d, hd, .inr hdc⟩⟩
      have e' : (a', c) ∈ foldEdges M E V := mem_foldEdges.2 ⟨hV _ hd, hma', hc, d, hd, .inr hdc⟩
      rcases ha' with rfl | p
      · exact .edge e'
      · exact .trans p (.edge e')
    · have pab := ih.1 hb
      refine ⟨fun hc => .trans pab (.edge (mem_foldEdges.2 ⟨hV _ he, hb, hc, c, he, .inl rfl⟩)),
        fun _ => ⟨b, .inr pab, hb, c, he, .inl rfl⟩⟩

theorem fold_path_sound {M : List α} {E : List (α × α)} {V : List α} {a b : α}
    (p : Path' (foldEdges M E V) a b) : Path' E a b := by
  induction p with
  | @edge x y he =>
    obtain ⟨-, -, -, d, hd, h⟩ := mem_foldEdges.1 he
    rcases h with rfl | q
    · exact .edge hd
    · exact .trans (.edge hd) (path_mono (fun e he => (List.mem_filter.1 he).1) q)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Folding keeps the past.** Between vertices outside `M`, the folded
graph has a path iff the original graph does (`V` holds every edge's
source). -/
theorem fold_path_iff {M : List α} {E : List (α × α)} {V : List α} (hV : ∀ e ∈ E, e.1 ∈ V)
    {a b : α} (ha : a ∉ M) (hb : b ∉ M) :
    Path' (foldEdges M E V) a b ↔ Path' E a b :=
  ⟨fold_path_sound, fun p => (chain_fold hV (chain_of_path p) ha).1 hb⟩

end Graph

/-! ## The store's history -/

open Mochi

/-- A change `merge-heads` made to join `main`'s heads: no edits, intent
`merge heads`. Claims and releases (also contentless) carry their own
intent and are kept. -/
def isMerge (c : Change R) : Bool := c.edits.isEmpty && c.info.intent == "merge heads"

/-- The ids of the `merge heads` changes. -/
def mergeIds (S : List (Change R)) : List ChangeId := (S.filter isMerge).map (·.id)

/-- Dependency edges: change to dependency. -/
def depEdges (S : List (Change R)) : List (ChangeId × ChangeId) := S.flatMap fun c => c.deps.map (c.id, ·)

/-- A change's dependencies in the folded history. -/
def foldedDeps (S : List (Change R)) (c : Change R) : List ChangeId :=
  foldDeps (mergeIds S) (depEdges S) c.deps

theorem inPast_iff_path (S : List (Change R)) (x y : ChangeId) :
    InPast S x y ↔ Path' (depEdges S) x y := by
  constructor
  · intro h
    induction h with
    | dep hc hd => exact .edge (List.mem_flatMap.2 ⟨_, hc, List.mem_map_of_mem hd⟩)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · intro h
    induction h with
    | @edge a b he =>
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 he
      obtain ⟨d, hd, hx⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .dep hc hd
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- The folded history's edges: each change that is not a `merge heads`
change to its folded dependencies. -/
def foldedEdges (S : List (Change R)) : List (ChangeId × ChangeId) :=
  ((S.filter fun c => decide (c.id ∉ mergeIds S)).flatMap fun c => (foldedDeps S c).map (c.id, ·))

/-- The folded history's edges are the generic folded graph's. -/
theorem foldedEdges_mem {S : List (Change R)} {x y : ChangeId} :
    (x, y) ∈ foldedEdges S ↔ (x, y) ∈ foldEdges (mergeIds S) (depEdges S) (S.map (·.id)) := by
  rw [mem_foldEdges]
  unfold foldedEdges foldedDeps
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hm⟩
    obtain ⟨hc, hcm⟩ := List.mem_filter.1 hc
    obtain ⟨y', hy', he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hy, d, hd, h⟩ := mem_foldDeps.1 hy'
    exact ⟨List.mem_map_of_mem hc, by simpa using hcm, hy, d,
      List.mem_flatMap.2 ⟨c, hc, List.mem_map_of_mem hd⟩, h⟩
  · rintro ⟨hx, hxm, hy, d, hd, h⟩
    obtain ⟨c, hc, hcd⟩ := List.mem_flatMap.1 hd
    obtain ⟨d', hd', he⟩ := List.mem_map.1 hcd
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using hxm⟩,
      List.mem_map.2 ⟨y, mem_foldDeps.2 ⟨hy, d', hd', h⟩, rfl⟩⟩

/-- **The folded history keeps the past relation.** For two changes that
are not `merge heads` changes, one is in the other's past through the
folded dependencies exactly when it is in its past in the store. -/
theorem inPast_fold_iff {S : List (Change R)} {x y : ChangeId}
    (hx : x ∉ mergeIds S) (hy : y ∉ mergeIds S) :
    Path' (foldedEdges S) x y ↔ InPast S x y := by
  have hV : ∀ e ∈ depEdges S, e.1 ∈ S.map (·.id) := by
    intro e he
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 he
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hm
    exact List.mem_map_of_mem hc
  rw [inPast_iff_path, ← fold_path_iff hV hx hy]
  exact ⟨path_mono fun e he => foldedEdges_mem.1 he, path_mono fun e he => foldedEdges_mem.2 he⟩

end Mochi.Forge.Fold
