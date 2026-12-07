import Mochi.Spec.Landing
import Mochi.Store.Pushout

/-!
# Level D, part 3: snapshots refine Level A content

A store keeps a snapshot per landed change and one for `main`. Landing `c`
merges the snapshots of `c`'s dependencies (pushouts, for lines) and then
applies `c`'s own ops; `main`'s snapshot is merged with the result. Nothing is
recomputed from the full history.

Generic over any kind whose views merge (`Merge`: the view of a concatenation
is the join of the views), and instantiated for lines with the graggle
pushout. Theorems:

* `step_refines`: every store step is a Level B step of its repo.
* `head_eq_content`: on every reachable store, `main`'s snapshot at every
  path is the Level A `Repo.content` of the landed set.
* `snap_eq_past`: each landed change's snapshot is the Level A view of its
  causal past (itself and its landed ancestors).
* `land_cost` (G2, lines): the edges a landing writes into its first parent's
  snapshot number at most the change's edges plus the edges of ops the other
  parents have and the first parent lacks; independent of the repo's size.

Brute-force evidence: `tools/store_check.py` (part 3).
-/

namespace Mochi

/-- A kind whose views merge: rendering a concatenation joins the renders. -/
structure Merge (K : Kind) where
  join : K.View → K.View → K.View
  empty : K.View
  render_nil : K.render [] = empty
  render_append : ∀ l₁ l₂, K.render (l₁ ++ l₂) = join (K.render l₁) (K.render l₂)

namespace Store

variable {R : Registry}

structure SnapStore (R : Registry) where
  repo : Repo R
  /-- The snapshot of each landed change. -/
  snap : ChangeId → (p : Path) → (R.kindOf p).View
  /-- The snapshot at `main`. -/
  head : (p : Path) → (R.kindOf p).View

variable (M : ∀ p, Merge (R.kindOf p))

/-- Merge the snapshots of a list of changes. -/
def mergeSnaps (snap : ChangeId → (p : Path) → (R.kindOf p).View) (p : Path) :
    List ChangeId → (R.kindOf p).View
  | [] => (M p).empty
  | d :: ds => (M p).join (snap d p) (mergeSnaps snap p ds)

/-- The snapshot of `c`: its dependencies' snapshots merged, then `c` applied. -/
def landSnap (s : SnapStore R) (c : Change R) (p : Path) : (R.kindOf p).View :=
  (M p).join (mergeSnaps M s.snap p c.deps) ((R.kindOf p).render (c.opsAt p))

inductive SStep (g : Gate R) : SnapStore R → SnapStore R → Prop
  | submit {s : SnapStore R} (c : Change R) (fresh : c.id ∉ s.repo.store.map (·.id)) :
      SStep g s { s with repo := { s.repo with store := s.repo.store ++ [c] } }
  | land {s : SnapStore R} (c : Change R) (hc : c ∈ s.repo.store) (hn : c.id ∉ s.repo.main)
      (deps : ∀ d ∈ c.deps, d ∈ s.repo.main)
      (ok : g s.repo { s.repo with main := s.repo.main ++ [c.id] }) :
      SStep g s
        { repo := { s.repo with main := s.repo.main ++ [c.id] }
          snap := fun i => if i = c.id then landSnap M s c else s.snap i
          head := fun p => (M p).join (s.head p) (landSnap M s c p) }

inductive SRun (g : Gate R) : SnapStore R → SnapStore R → Prop
  | refl (s) : SRun g s s
  | step {a b c} : SStep M g a b → SRun g b c → SRun g a c

def init : SnapStore R := ⟨⟨[], []⟩, fun _ p => (M p).empty, fun p => (M p).empty⟩

/-- `b` is `c` or one of its ancestors in `S`. -/
inductive Anc (S : List (Change R)) (c : Change R) : Change R → Prop
  | self : Anc S c c
  | dep {b b'} : Anc S c b → b' ∈ S → b'.id ∈ b.deps → Anc S c b'

/-! ## Proofs -/

theorem Anc.mono {S S' : List (Change R)} (hS : ∀ b ∈ S, b ∈ S') {c b : Change R}
    (h : Anc S c b) : Anc S' c b := by
  induction h with
  | self => exact .self
  | dep _ hb hd ih => exact .dep ih (hS _ hb) hd

theorem Anc.trans {S : List (Change R)} {c b x : Change R} (h₁ : Anc S c b) (h₂ : Anc S b x) :
    Anc S c x := by
  induction h₂ with
  | self => exact h₁
  | dep _ hb hd ih => exact .dep ih hb hd

variable {M} in
theorem view_nil (p : Path) : view ([] : List (Change R)) p = (M p).empty :=
  (M p).render_nil

variable {M} in
theorem view_append (S T : List (Change R)) (p : Path) :
    view (S ++ T) p = (M p).join (view S p) (view T p) := by
  unfold view opsAt
  rw [List.flatMap_append]
  exact (M p).render_append _ _

theorem view_single (c : Change R) (p : Path) : view [c] p = (R.kindOf p).render (c.opsAt p) := by
  unfold view opsAt
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mem_landed {r : Repo R} {b : Change R} : b ∈ r.landed ↔ b ∈ r.store ∧ b.id ∈ r.main := by
  unfold Repo.landed
  rw [List.mem_filter, decide_eq_true_iff]

/-- The store invariant. -/
structure Inv (s : SnapStore R) : Prop where
  ids : (s.repo.store.map (·.id)).Nodup
  main_sub : ∀ i ∈ s.repo.main, i ∈ s.repo.store.map (·.id)
  deps_main : ∀ c ∈ s.repo.landed, ∀ d ∈ c.deps, d ∈ s.repo.main
  head : ∀ p, s.head p = view s.repo.landed p
  snap : ∀ c ∈ s.repo.landed, ∀ p, ∃ T : List (Change R),
    (∀ b, b ∈ T ↔ b ∈ s.repo.landed ∧ Anc s.repo.landed c b) ∧ s.snap c.id p = view T p

theorem inv_init : Inv (init M) where
  ids := List.nodup_nil
  main_sub := fun _ h => absurd h List.not_mem_nil
  deps_main := fun _ h => absurd h List.not_mem_nil
  head := fun p => (view_nil (M := M) p).symm
  snap := fun _ h => absurd h List.not_mem_nil

theorem inv_submit {s : SnapStore R} (I : Inv s) (c : Change R)
    (fresh : c.id ∉ s.repo.store.map (·.id)) :
    Inv { s with repo := { s.repo with store := s.repo.store ++ [c] } } := by
  have hnot : c.id ∉ s.repo.main := fun h => fresh (I.main_sub _ h)
  have hL : ({ s.repo with store := s.repo.store ++ [c] } : Repo R).landed = s.repo.landed := by
    show (s.repo.store ++ [c]).filter _ = s.repo.store.filter _
    rw [List.filter_append, List.filter_cons, List.filter_nil]
    simp [hnot]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((s.repo.store ++ [c]).map (·.id)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨I.ids, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    rw [List.map_singleton, List.mem_singleton] at hb
    exact fresh (hb ▸ e ▸ ha)
  · intro i hi
    show i ∈ (s.repo.store ++ [c]).map (·.id)
    rw [List.map_append]
    exact List.mem_append_left _ (I.main_sub i hi)
  · rw [hL]; exact I.deps_main
  · rw [hL]; exact I.head
  · rw [hL]; exact I.snap

theorem inv_land {s : SnapStore R} (I : Inv s) (c : Change R) (hc : c ∈ s.repo.store)
    (hn : c.id ∉ s.repo.main) (hdeps : ∀ d ∈ c.deps, d ∈ s.repo.main) :
    Inv { repo := { s.repo with main := s.repo.main ++ [c.id] }
          snap := fun i => if i = c.id then landSnap M s c else s.snap i
          head := fun p => (M p).join (s.head p) (landSnap M s c p) } := by
  generalize hL : s.repo.landed = L
  generalize hL' : ({ s.repo with main := s.repo.main ++ [c.id] } : Repo R).landed = L'
  have memL : ∀ b, b ∈ L ↔ b ∈ s.repo.store ∧ b.id ∈ s.repo.main := fun b => by
    rw [← hL, mem_landed]
  have memL' : ∀ b, b ∈ L' ↔ b ∈ L ∨ b = c := by
    intro b
    rw [← hL', mem_landed, memL]
    show b ∈ s.repo.store ∧ b.id ∈ s.repo.main ++ [c.id] ↔ _
    rw [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hb, hm | he⟩
      · exact .inl ⟨hb, hm⟩
      · exact .inr (eq_of_key_eq I.ids hb hc he)
    · rintro (⟨hb, hm⟩ | rfl)
      · exact ⟨hb, .inl hm⟩
      · exact ⟨hc, .inr rfl⟩
  have hLm : ∀ b, b ∈ L' → b.id ∈ s.repo.main → b ∈ L := by
    intro b hb hm
    rcases (memL' b).1 hb with h | rfl
    · exact h
    · exact absurd hm hn
  have hLL' : ∀ b ∈ L, b ∈ L' := fun b hb => (memL' b).2 (.inl hb)
  have hcL' : c ∈ L' := (memL' c).2 (.inr rfl)
  have depsL : ∀ x ∈ L, ∀ d ∈ x.deps, d ∈ s.repo.main := by
    rw [← hL]; exact I.deps_main
  have anc_old : ∀ b ∈ L, ∀ x, Anc L' b x → x ∈ L ∧ Anc L b x := by
    intro b hb x h
    induction h with
    | self => exact ⟨hb, .self⟩
    | dep _ hx' hd ih =>
      have hx'L := hLm _ hx' (depsL _ ih.1 _ hd)
      exact ⟨hx'L, .dep ih.2 hx'L hd⟩
  have anc_new : ∀ x, Anc L' c x →
      x = c ∨ ∃ b₀ ∈ L, b₀.id ∈ c.deps ∧ x ∈ L ∧ Anc L b₀ x := by
    intro x h
    induction h with
    | self => exact .inl rfl
    | dep _ hx' hd ih =>
      rcases ih with rfl | ⟨b₀, hb₀, hb₀d, hxL, hanc⟩
      · have hx'L := hLm _ hx' (hdeps _ hd)
        exact .inr ⟨_, hx'L, hd, hx'L, .self⟩
      · have hx'L := hLm _ hx' (depsL _ hxL _ hd)
        exact .inr ⟨b₀, hb₀, hb₀d, hx'L, .dep hanc hx'L hd⟩
  have snapL : ∀ b ∈ L, ∀ p, ∃ T : List (Change R),
      (∀ x, x ∈ T ↔ x ∈ L ∧ Anc L b x) ∧ s.snap b.id p = view T p := by
    rw [← hL]; exact I.snap
  have merge : ∀ p (ds : List ChangeId), (∀ d ∈ ds, d ∈ s.repo.main) → ∃ U : List (Change R),
      (∀ x, x ∈ U ↔ ∃ b₀ ∈ L, b₀.id ∈ ds ∧ x ∈ L ∧ Anc L b₀ x) ∧
      mergeSnaps M s.snap p ds = view U p := by
    intro p ds hds
    induction ds with
    | nil =>
      refine ⟨[], fun x => ?_, (view_nil (M := M) p).symm⟩
      simp
    | cons d ds ih =>
      obtain ⟨U, hU, hUe⟩ := ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      have hd := hds d (List.mem_cons_self ..)
      obtain ⟨b₀, hb₀s, rfl⟩ := List.mem_map.1 (I.main_sub _ hd)
      have hb₀ : b₀ ∈ L := (memL b₀).2 ⟨hb₀s, hd⟩
      obtain ⟨T, hT, hTe⟩ := snapL b₀ hb₀ p
      refine ⟨T ++ U, fun x => ?_, ?_⟩
      · rw [List.mem_append, hT, hU]
        constructor
        · rintro (⟨hx, ha⟩ | ⟨b₁, hb₁, hb₁d, hx, ha⟩)
          · exact ⟨b₀, hb₀, List.mem_cons_self .., hx, ha⟩
          · exact ⟨b₁, hb₁, List.mem_cons_of_mem _ hb₁d, hx, ha⟩
        · rintro ⟨b₁, hb₁, hb₁d, hx, ha⟩
          rcases List.mem_cons.1 hb₁d with he | hb₁d
          · have : b₁ = b₀ := eq_of_key_eq I.ids ((memL b₁).1 hb₁).1 hb₀s he
            subst this
            exact .inl ⟨hx, ha⟩
          · exact .inr ⟨b₁, hb₁, hb₁d, hx, ha⟩
      · show (M p).join (s.snap b₀.id p) (mergeSnaps M s.snap p ds) = _
        rw [hTe, hUe, view_append]
  have land : ∀ p, ∃ T : List (Change R), (∀ x, x ∈ T ↔ x ∈ L' ∧ Anc L' c x) ∧
      landSnap M s c p = view T p := by
    intro p
    obtain ⟨U, hU, hUe⟩ := merge p c.deps hdeps
    refine ⟨U ++ [c], fun x => ?_, ?_⟩
    · rw [List.mem_append, List.mem_singleton, hU]
      constructor
      · rintro (⟨b₀, hb₀, hb₀d, hx, ha⟩ | rfl)
        · exact ⟨hLL' _ hx, Anc.trans (.dep .self (hLL' _ hb₀) hb₀d) (ha.mono hLL')⟩
        · exact ⟨hcL', .self⟩
      · rintro ⟨-, ha⟩
        rcases anc_new x ha with rfl | h
        · exact .inr rfl
        · exact .inl h
    · unfold landSnap
      rw [hUe, ← view_single, view_append]
  refine ⟨I.ids, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact I.main_sub i hi
    · rw [List.mem_singleton.1 hi]; exact List.mem_map_of_mem hc
  · rw [hL']
    intro b hb d hd
    show d ∈ s.repo.main ++ [c.id]
    rcases (memL' b).1 hb with hb | rfl
    · exact List.mem_append_left _ (depsL b hb d hd)
    · exact List.mem_append_left _ (hdeps d hd)
  · intro p
    rw [hL']
    obtain ⟨T, hT, hTe⟩ := land p
    show (M p).join (s.head p) (landSnap M s c p) = _
    rw [hTe, I.head, hL, ← view_append]
    apply view_congr
    intro x
    rw [List.mem_append, hT]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact hLL' _ h
      · exact h
    · intro h
      rcases (memL' x).1 h with h' | rfl
      · exact .inl h'
      · exact .inr ⟨h, .self⟩
  · rw [hL']
    intro b hb p
    show ∃ T, _ ∧ (if b.id = c.id then landSnap M s c else s.snap b.id) p = _
    rcases (memL' b).1 hb with hbL | rfl
    · have hne : b.id ≠ c.id := fun e => hn (e ▸ ((memL b).1 hbL).2)
      rw [ite_eq_right hne]
      obtain ⟨T, hT, hTe⟩ := snapL b hbL p
      refine ⟨T, fun x => ?_, hTe⟩
      rw [hT]
      constructor
      · rintro ⟨hx, ha⟩; exact ⟨hLL' _ hx, ha.mono hLL'⟩
      · rintro ⟨-, ha⟩; exact anc_old b hbL x ha
    · rw [ite_eq_left rfl]
      exact land p

theorem inv_run {g : Gate R} {a b : SnapStore R} (h : SRun M g a b) (I : Inv a) : Inv b := by
  induction h with
  | refl => exact I
  | step st _ ih =>
    apply ih
    cases st with
    | submit c fresh => exact inv_submit I c fresh
    | land c hc hn deps _ => exact inv_land M I c hc hn deps

/-- Refinement: every store step is a Level B step (abstraction `·.repo`). -/
theorem step_refines {g : Gate R} {s s' : SnapStore R} (h : SStep M g s s') :
    Step g s.repo s'.repo := by
  cases h with
  | submit c fresh => exact Step.submit c fresh
  | land c hc hn deps ok => exact Step.land c hc hn deps ok

theorem run_refines {g : Gate R} {s s' : SnapStore R} (h : SRun M g s s') :
    Run g s.repo s'.repo := by
  induction h with
  | refl s => exact Run.refl _
  | step st _ ih => exact Run.step (step_refines M st) ih

/-- The snapshot at `main` is the Level A content, at every path. -/
theorem head_eq_content {g : Gate R} {s : SnapStore R} (h : SRun M g (init M) s) (p : Path) :
    s.head p = s.repo.content p :=
  (inv_run M h (inv_init M)).head p

/-- Each landed change's snapshot is the Level A view of its causal past. -/
theorem snap_eq_past {g : Gate R} {s : SnapStore R} (h : SRun M g (init M) s)
    {c : Change R} (hc : c ∈ s.repo.landed) (T : List (Change R))
    (hT : ∀ b, b ∈ T ↔ b ∈ s.repo.landed ∧ Anc s.repo.landed c b) (p : Path) :
    s.snap c.id p = view T p := by
  obtain ⟨T', hT', he⟩ := (inv_run M h (inv_init M)).snap c hc p
  rw [he]
  exact view_congr (fun b => (hT' b).trans (hT b).symm) p

/-! ## Lines -/

open Mochi.Lines

/-- For lines, the merge is the graggle pushout. -/
def linesMerge : Merge linesKind where
  join := union
  empty := render []
  render_nil := rfl
  render_append := render_append

/-- Every path holds lines. -/
def linesRegistry : Registry := ⟨fun _ => linesKind⟩

/-- For lines: `main`'s snapshot is the content, and it denotes `d` exactly
when the serial specification of the landed ops does. -/
theorem lines_head {g : Gate linesRegistry} {s : SnapStore linesRegistry}
    (h : SRun (fun _ => linesMerge) g (init (R := linesRegistry) fun _ => linesMerge) s) (p : Path) :
    s.head p = s.repo.content p ∧
    (Hist (opsAt s.repo.landed p) → ∀ d, (s.head p).Denotes d ↔ SpecDenotes (opsAt s.repo.landed p) d) := by
  have he := head_eq_content _ h p
  refine ⟨he, fun hh d => ?_⟩
  rw [he]
  exact denotes_iff_spec hh d

deriving instance DecidableEq for Edge

/-- The edges written when landing a change with ops `C` whose first parent's
snapshot is the graggle of `A` and whose other parents bring `B`. -/
def touched (A B C : List Op) : List Edge := (edges (A ++ B ++ C)).filter (· ∉ edges A)

/-- The landed snapshot is the pushout of the parents' graggles, then `C`. -/
theorem render_land (A B C : List Op) :
    render (A ++ B ++ C) = union (union (render A) (render B)) (render C) := by
  rw [render_append, render_append]

theorem edges_append (A B : List Op) : edges (A ++ B) = edges A ++ edges B := by
  unfold edges; exact List.flatMap_append

/-- Edges of ops the first parent has are already in its snapshot. -/
theorem filter_edges_sublist (A B : List Op) :
    ((edges B).filter (· ∉ edges A)).Sublist (edges (B.filter (· ∉ A))) := by
  induction B with
  | nil => exact List.Sublist.slnil
  | cons o B ih =>
    rw [edges_cons, List.filter_append, List.filter_cons]
    by_cases ho : o ∈ A
    · have : (opEdges o).filter (· ∉ edges A) = [] := by
        apply List.filter_eq_nil_iff.2
        intro e he
        have hc := mem_opEdges he
        simp only [decide_eq_true_eq, Classical.not_not]
        exact mem_edges.2 ⟨hc ▸ ho, hc ▸ he⟩
      rw [this, List.nil_append, ite_eq_right (by simp [ho])]
      exact ih
    · rw [ite_eq_left (by simp [ho]), edges_cons]
      exact List.filter_sublist.append ih

/-- G2: cost is the change plus the merge, not the repo. -/
theorem land_cost (A B C : List Op) :
    (touched A B C).length ≤ (edges C).length + (edges (B.filter (· ∉ A))).length := by
  unfold touched
  rw [edges_append, edges_append, List.filter_append, List.filter_append]
  have hA : (edges A).filter (· ∉ edges A) = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simp [he]
  rw [hA, List.nil_append, List.length_append, Nat.add_comm]
  exact Nat.add_le_add (List.length_filter_le _ _) (filter_edges_sublist A B).length_le

end Store
end Mochi
