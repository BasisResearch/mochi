import Mochi.Spec.Kind

/-!
# Level A: histories (what agents observe)

The repository is a set of immutable changes closed under dependencies. The
content at a path is the kind's view of every op that touches it. There are
no snapshots and no merge algorithm at this level: a merge is a union of
sets, so it is total and commutative by construction. Snapshots, pushouts
and caches appear only in the refinements below (Level D).
-/

namespace Mochi

abbrev Path := List String

/-- Which kind each path has. Fixed per path (a kind change is a new path). -/
structure Registry where
  kindOf : Path → Kind

structure Meta where
  agent : String
  /-- hash of the prompt or transcript that produced the change -/
  intent : String

structure Edit (R : Registry) where
  path : Path
  op : (R.kindOf path).Op

structure Change (R : Registry) where
  id : ChangeId
  deps : List ChangeId
  edits : List (Edit R)
  /-- The read set: paths the agent observed (file granularity; Lean files
  refine this to declarations, see `Facts`). -/
  reads : List Path
  info : Meta

variable {R : Registry}

def Change.writes (c : Change R) : List Path := c.edits.map (·.path)

/-- The ops a change makes at path `p`. -/
def Change.opsAt (c : Change R) (p : Path) : List (R.kindOf p).Op :=
  c.edits.filterMap fun e => if h : e.path = p then some (h ▸ e.op) else none

theorem Change.writes_of_opsAt {c : Change R} {p : Path} {o : (R.kindOf p).Op}
    (h : o ∈ c.opsAt p) : p ∈ c.writes := by
  simp only [Change.opsAt, List.mem_filterMap] at h
  obtain ⟨e, he, hx⟩ := h
  by_cases hp : e.path = p
  · subst hp; exact List.mem_map.2 ⟨e, he, rfl⟩
  · simp [hp] at hx

def opsAt (S : List (Change R)) (p : Path) : List (R.kindOf p).Op :=
  S.flatMap (·.opsAt p)

/-- The content at `p` of a set of changes. -/
def view (S : List (Change R)) (p : Path) : (R.kindOf p).View :=
  (R.kindOf p).render (opsAt S p)

/-- T2 at Level A: the view depends only on which changes there are. -/
theorem view_congr {S₁ S₂ : List (Change R)} (h : ∀ c, c ∈ S₁ ↔ c ∈ S₂) (p : Path) :
    view S₁ p = view S₂ p := by
  apply (R.kindOf p).render_perm
  intro o
  simp [opsAt, List.mem_flatMap, h]

/-- The view at `p` depends only on which ops touch `p`. -/
theorem view_congr_ops {S₁ S₂ : List (Change R)} (p : Path)
    (h : ∀ o, o ∈ opsAt S₁ p ↔ o ∈ opsAt S₂ p) : view S₁ p = view S₂ p :=
  (R.kindOf p).render_perm h

/-- T4 at Level A: every op of every change in `S` is visible in its file. -/
theorem view_conserves (S : List (Change R)) (c : Change R) (hc : c ∈ S)
    (p : Path) (o : (R.kindOf p).Op) (ho : o ∈ c.opsAt p) :
    (R.kindOf p).Reflected (view S p) o :=
  (R.kindOf p).conserve _ _ (List.mem_flatMap.2 ⟨c, hc, ho⟩)

/-- Causal past of a change inside `S`: its transitive dependencies. -/
inductive InPast (S : List (Change R)) : ChangeId → ChangeId → Prop
  | dep {c d} : c ∈ S → d ∈ c.deps → InPast S c.id d
  | trans {a b d} : InPast S a b → InPast S b d → InPast S a d

/-- Well-formed: ids unique, every dependency present. -/
structure WF (S : List (Change R)) : Prop where
  ids_unique : (S.map (·.id)).Nodup
  deps_closed : ∀ c ∈ S, ∀ d ∈ c.deps, ∃ c' ∈ S, c'.id = d

end Mochi
