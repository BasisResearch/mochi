import Mochi.Impl.Repo

/-!
# The executable snapshot store, refining Level D and Level B

`EStore` is `Store.SnapStore` made executable: finite maps instead of
functions, concrete snapshots (`RC`: Track 1's `G` for line files, op lists
for the tree) instead of Level A views. Landing a change merges its
dependencies' snapshots, applies its ops, and merges the result into the head
snapshot; nothing is recomputed from the history.

Theorems:

* `submit_refines`, `land_refines`: every executable step is a `SStep` of
  the abstract snapshot store (abstraction `EStore.abs`), hence a Level B
  `Step` (`Store.step_refines`). The gate is trivial: merges never block (G5);
  gates are m1-land's.
* `head_eq_content`: on every reachable store, the head snapshot at every
  key abstracts to `Repo.content` of the landed set.
* `head_lines_flatten`, `head_tree_flatten`: what `flatten` reads off the head
  is what the Level A view denotes.
* `land_cost` (G2, inside the store): landing writes into its first parent's
  `G` only the edges of its own ops and of ops the other parents bring that
  the first parent lacks; independent of the repository's size.
-/

namespace Mochi.Impl

open Mochi.Impl.TreeK Mochi.Impl.LinesS

abbrev R := repoRegistry

/-- Concrete snapshots at the keys that have one. -/
abbrev PMap := List (Path × RC)

def PMap.get (m : PMap) (p : Path) : RC := (m.lookup p).getD (RC.empty p)

structure EStore where
  repo : Repo R
  snaps : List (ChangeId × PMap)
  head : PMap

namespace EStore

def init : EStore := ⟨⟨[], []⟩, [], []⟩

def snapMap (s : EStore) (i : ChangeId) : PMap := (s.snaps.lookup i).getD []

def snapAt (s : EStore) (i : ChangeId) (p : Path) : RC := (s.snapMap i).get p

def mergeSnaps (s : EStore) (p : Path) : List ChangeId → RC
  | [] => RC.empty p
  | d :: ds => RC.join p (s.snapAt d p) (mergeSnaps s p ds)

def landSnap (s : EStore) (c : Change R) (p : Path) : RC :=
  RC.apply p (c.opsAt p) (mergeSnaps s p c.deps)

/-- Land `c` (no checks). -/
def landC (s : EStore) (c : Change R) : EStore :=
  let K := (c.deps.flatMap (fun d => (s.snapMap d).map (·.1)) ++ c.writes).eraseDups
  let m : PMap := K.map fun p => (p, s.landSnap c p)
  let H := (s.head.map (·.1) ++ K).eraseDups
  { repo := { s.repo with main := s.repo.main ++ [c.id] }
    snaps := (c.id, m) :: s.snaps
    head := H.map fun p => (p, RC.join p (s.head.get p) (m.get p)) }

def find (s : EStore) (i : ChangeId) : Option (Change R) := s.repo.store.find? (·.id == i)

/-- Submit a change: its id must be fresh. -/
def submit (c : Change R) (s : EStore) : Option EStore :=
  if c.id ∈ s.repo.store.map (·.id) then none
  else some { s with repo := { s.repo with store := s.repo.store ++ [c] } }

/-- Land a submitted change: not yet landed, dependencies landed. -/
def land (i : ChangeId) (s : EStore) : Option EStore :=
  match s.find i with
  | none => none
  | some c => if c.id ∉ s.repo.main ∧ ∀ d ∈ c.deps, d ∈ s.repo.main then some (s.landC c) else none

/-- The abstract snapshot store. -/
def abs (s : EStore) : Store.SnapStore R :=
  ⟨s.repo, fun i p => (s.snapAt i p).absAt p, fun p => (s.head.get p).absAt p⟩

inductive Step : EStore → EStore → Prop
  | submit {s s' : EStore} (c : Change R) : s.submit c = some s' → Step s s'
  | land {s s' : EStore} (i : ChangeId) : s.land i = some s' → Step s s'

inductive Run : EStore → EStore → Prop
  | refl (s) : Run s s
  | step {a b c} : Step a b → Run b c → Run a c

/-- The trivial gate: merges never block. -/
def open_ : Gate R := fun _ _ => True

/-! ## Proof helpers -/

theorem get_map (K : List Path) (f : Path → RC) (p : Path) :
    PMap.get (K.map fun q => (q, f q)) p = if p ∈ K then f p else RC.empty p := by
  induction K with
  | nil => rfl
  | cons q K ih =>
    unfold PMap.get at *
    rw [List.map_cons, List.lookup_cons]
    by_cases h : p = q
    · subst h; simp
    · have : (p == q) = false := by simp [h]
      rw [this]; simp only at ih ⊢; rw [ih]; simp [h]

theorem get_of_not_mem {m : PMap} {p : Path} (h : p ∉ m.map (·.1)) : m.get p = RC.empty p := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨q, r⟩ := e
    have hpq : p ≠ q := fun e => h (e ▸ List.mem_cons_self ..)
    have h' : p ∉ m.map (·.1) := fun hm => h (List.mem_cons_of_mem _ hm)
    unfold PMap.get at *
    rw [List.lookup_cons]
    have : (p == q) = false := by simp [hpq]
    rw [this]; exact ih h'

theorem merge_empty_empty {K : Mochi.Kind} (M : Merge K) : M.join M.empty M.empty = M.empty := by
  have := M.render_append [] []
  rw [List.nil_append, M.render_nil] at this
  exact this.symm

theorem opsAt_nil {c : Change R} {p : Path} (h : p ∉ c.writes) : c.opsAt p = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ ho => h (Change.writes_of_opsAt ho)

/-- The concrete snapshot at `p` has the shape of `p`'s kind. -/
def Kinded : Path → RC → Prop
  | [], r => ∃ t, r = .tree t
  | _ :: _, r => ∃ l, r = .lines l

theorem kinded_empty (p : Path) : Kinded p (RC.empty p) := by cases p <;> exact ⟨_, rfl⟩
theorem kinded_join (p : Path) (a b : RC) : Kinded p (RC.join p a b) := by
  cases p <;> exact ⟨_, rfl⟩
theorem kinded_apply (p : Path) (l) (a : RC) : Kinded p (RC.apply p l a) := by
  cases p <;> exact ⟨_, rfl⟩

/-! ### Concrete `apply` -/

theorem tapply_append (l₁ l₂ : List Tree.Op) (s : TSnap) :
    TSnap.apply (l₁ ++ l₂) s = TSnap.apply l₂ (TSnap.apply l₁ s) := List.foldl_append

theorem tapply_of_sub (l : List Tree.Op) (s : TSnap) (h : ∀ o ∈ l, o ∈ s.ops) :
    TSnap.apply l s = s := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    show TSnap.apply l (if s.ops.contains o then s else _) = s
    rw [ite_eq_left (List.contains_iff_mem.2 (h o (List.mem_cons_self ..)))]
    exact ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')

theorem tapply_ops (l : List Tree.Op) (s : TSnap) (hn : l.Nodup) (hf : ∀ o ∈ l, o ∉ s.ops) :
    (TSnap.apply l s).ops = s.ops ++ l := by
  induction l generalizing s with
  | nil => simp [TSnap.apply]
  | cons o l ih =>
    show (TSnap.apply l (if s.ops.contains o then s else _)).ops = _
    have ho : ¬ s.ops.contains o := by
      rw [List.contains_iff_mem]; exact hf o (List.mem_cons_self ..)
    rw [ite_eq_right ho]
    have hn' := List.nodup_cons.1 hn
    rw [ih _ hn'.2]
    · simp
    · intro o' ho' hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hf o' (List.mem_cons_of_mem _ ho') hm
      · rw [List.mem_singleton.1 hm] at ho'; exact hn'.1 ho'

theorem step_ops (o : Lines.Op) (s : LSnap) : (LSnap.step o s).ops = s.ops ++ [o] := by
  unfold LSnap.step; split <;> rfl

theorem step_edges (o : Lines.Op) (s : LSnap) :
    (LSnap.step o s).g.edges = s.g.edges ++ Store.opEdges o := by
  unfold LSnap.step Store.opEdges Lines.edges
  cases hr : o.raw <;> simp [hr, LSnap.newEdges]

theorem lapply_append (l₁ l₂ : List Lines.Op) (s : LSnap) :
    LSnap.apply (l₁ ++ l₂) s = LSnap.apply l₂ (LSnap.apply l₁ s) := List.foldl_append

theorem lapply_of_sub (l : List Lines.Op) (s : LSnap) (h : ∀ o ∈ l, o ∈ s.ops) :
    LSnap.apply l s = s := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    show LSnap.apply l (if s.ops.contains o then s else _) = s
    rw [ite_eq_left (List.contains_iff_mem.2 (h o (List.mem_cons_self ..)))]
    exact ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')

theorem lapply_ops (l : List Lines.Op) (s : LSnap) (hn : l.Nodup) (hf : ∀ o ∈ l, o ∉ s.ops) :
    (LSnap.apply l s).ops = s.ops ++ l := by
  induction l generalizing s with
  | nil => simp [LSnap.apply]
  | cons o l ih =>
    show (LSnap.apply l (if s.ops.contains o then s else _)).ops = _
    have ho : ¬ s.ops.contains o := by
      rw [List.contains_iff_mem]; exact hf o (List.mem_cons_self ..)
    rw [ite_eq_right ho]
    have hn' := List.nodup_cons.1 hn
    rw [ih _ hn'.2, step_ops]
    · simp
    · intro o' ho' hm
      rw [step_ops] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hf o' (List.mem_cons_of_mem _ ho') hm
      · rw [List.mem_singleton.1 hm] at ho'; exact hn'.1 ho'

theorem len_edges_filter_mono (l : List Lines.Op) (P Q : Lines.Op → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x → Q x) :
    (Lines.edges (l.filter (P ·))).length ≤ (Lines.edges (l.filter (Q ·))).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons o l ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : P o
    · rw [ite_eq_left (by simpa using hp), ite_eq_left (by simpa using h o hp), Store.edges_cons,
        Store.edges_cons, List.length_append, List.length_append]
      exact Nat.add_le_add_left ih _
    · rw [ite_eq_right (by simpa using hp)]
      by_cases hq : Q o
      · rw [ite_eq_left (by simpa using hq), Store.edges_cons, List.length_append]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      · rw [ite_eq_right (by simpa using hq)]; exact ih

theorem len_edges_filter_le (l : List Lines.Op) (P : Lines.Op → Prop) [DecidablePred P] :
    (Lines.edges (l.filter (P ·))).length ≤ (Lines.edges l).length := by
  have := len_edges_filter_mono l P (fun _ => True) (fun _ _ => trivial)
  simp only [decide_true] at this
  rwa [List.filter_eq_self.2 (fun _ _ => rfl)] at this

theorem lapply_edges (l : List Lines.Op) (s : LSnap) :
    ∃ W, (LSnap.apply l s).g.edges = s.g.edges ++ W ∧
      W.length ≤ (Lines.edges (l.filter (· ∉ s.ops))).length := by
  induction l generalizing s with
  | nil => exact ⟨[], by simp [LSnap.apply], by simp⟩
  | cons o l ih =>
    show ∃ W, (LSnap.apply l (if s.ops.contains o then s else _)).g.edges = _ ∧ _
    by_cases ho : o ∈ s.ops
    · rw [ite_eq_left (List.contains_iff_mem.2 ho)]
      obtain ⟨W, hW, hl⟩ := ih s
      refine ⟨W, hW, ?_⟩
      rw [List.filter_cons, ite_eq_right (by simpa using ho)]
      exact hl
    · rw [ite_eq_right (by rw [List.contains_iff_mem]; exact ho)]
      obtain ⟨W, hW, hl⟩ := ih (LSnap.step o s)
      refine ⟨Store.opEdges o ++ W, by rw [hW, step_edges, List.append_assoc], ?_⟩
      rw [List.filter_cons, ite_eq_left (by simpa using ho), Store.edges_cons, List.length_append,
        List.length_append]
      refine Nat.add_le_add_left (Nat.le_trans hl ?_) _
      apply len_edges_filter_mono
      intro x hx hxs
      exact hx (by rw [step_ops]; exact List.mem_append_left _ hxs)

theorem empty_ops (p : Path) : (RC.empty p).asTree.ops = [] ∧ (RC.empty p).asLines.ops = [] := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem mem_join_left (p : Path) {a : RC} (b : RC) (ha : Kinded p a) :
    (∀ o, o ∈ a.asTree.ops → o ∈ (RC.join p a b).asTree.ops) ∧
    (∀ o, o ∈ a.asLines.ops → o ∈ (RC.join p a b).asLines.ops) := by
  cases p with
  | nil =>
    obtain ⟨t, rfl⟩ := ha
    exact ⟨fun _ h => TSnap.mem_apply_ops.2 (.inl h), fun _ h => absurd h List.not_mem_nil⟩
  | cons k ks =>
    obtain ⟨l, rfl⟩ := ha
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => LSnap.mem_apply_ops.2 (.inl h)⟩

theorem mem_join_right (p : Path) (a : RC) {b : RC} (hb : Kinded p b) :
    (∀ o, o ∈ b.asTree.ops → o ∈ (RC.join p a b).asTree.ops) ∧
    (∀ o, o ∈ b.asLines.ops → o ∈ (RC.join p a b).asLines.ops) := by
  cases p with
  | nil =>
    obtain ⟨t, rfl⟩ := hb
    exact ⟨fun _ h => TSnap.mem_apply_ops.2 (.inr h), fun _ h => absurd h List.not_mem_nil⟩
  | cons k ks =>
    obtain ⟨l, rfl⟩ := hb
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => LSnap.mem_apply_ops.2 (.inr h)⟩

theorem mem_join_inv (p : Path) (a b : RC) :
    (∀ o, o ∈ (RC.join p a b).asTree.ops → o ∈ a.asTree.ops ∨ o ∈ b.asTree.ops) ∧
    (∀ o, o ∈ (RC.join p a b).asLines.ops → o ∈ a.asLines.ops ∨ o ∈ b.asLines.ops) := by
  cases p with
  | nil => exact ⟨fun _ h => TSnap.mem_apply_ops.1 h, fun _ h => absurd h List.not_mem_nil⟩
  | cons k ks => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => LSnap.mem_apply_ops.1 h⟩

/-! ### Landing, concretely -/

/-- The keys a landing writes. -/
def keys (s : EStore) (c : Change R) : List Path :=
  (c.deps.flatMap (fun d => (s.snapMap d).map (·.1)) ++ c.writes).eraseDups

/-- The snapshot map of a landed change. -/
def newSnap (s : EStore) (c : Change R) : PMap := (s.keys c).map fun p => (p, s.landSnap c p)

theorem mem_keys {s : EStore} {c : Change R} {p : Path} :
    p ∈ s.keys c ↔ (∃ d ∈ c.deps, p ∈ (s.snapMap d).map (·.1)) ∨ p ∈ c.writes := by
  unfold keys
  rw [List.mem_eraseDups, List.mem_append, List.mem_flatMap]

theorem newSnap_get (s : EStore) (c : Change R) (p : Path) :
    (s.newSnap c).get p = if p ∈ s.keys c then s.landSnap c p else RC.empty p :=
  get_map _ _ _

theorem landC_snapAt (s : EStore) (c : Change R) (i : ChangeId) (p : Path) :
    (s.landC c).snapAt i p = if i = c.id then (s.newSnap c).get p else s.snapAt i p := by
  show ((((c.id, s.newSnap c) :: s.snaps).lookup i).getD []).get p = _
  rw [List.lookup_cons]
  by_cases h : i = c.id
  · subst h; simp
  · have : (i == c.id) = false := by simp [h]
    rw [this]; simp [h]; rfl

theorem landC_head_get (s : EStore) (c : Change R) (p : Path) :
    (s.landC c).head.get p =
      if p ∈ s.head.map (·.1) ∨ p ∈ s.keys c then RC.join p (s.head.get p) ((s.newSnap c).get p)
      else RC.empty p := by
  show PMap.get (((s.head.map (·.1) ++ s.keys c).eraseDups).map
    fun p => (p, RC.join p (s.head.get p) ((s.newSnap c).get p))) p = _
  rw [get_map]
  by_cases hp : p ∈ s.head.map (·.1) ∨ p ∈ s.keys c
  · rw [ite_eq_left hp, ite_eq_left (by rw [List.mem_eraseDups, List.mem_append]; exact hp)]
  · rw [ite_eq_right hp, ite_eq_right (by rw [List.mem_eraseDups, List.mem_append]; exact hp)]

/-! ### Abstraction -/

theorem absAt_mergeSnaps (s : EStore) (p : Path) (ds : List ChangeId) :
    (s.mergeSnaps p ds).absAt p = Store.mergeSnaps repoMerge s.abs.snap p ds := by
  induction ds with
  | nil => exact RC.absAt_empty p
  | cons d ds ih =>
    show (RC.join p _ _).absAt p = (repoMerge p).join _ _
    rw [RC.absAt_join, ih]; rfl

theorem absAt_landSnap (s : EStore) (c : Change R) (p : Path) :
    (s.landSnap c p).absAt p = Store.landSnap repoMerge s.abs c p := by
  unfold landSnap Store.landSnap
  rw [RC.absAt_apply, absAt_mergeSnaps]

theorem landSnap_empty (s : EStore) (c : Change R) {p : Path} (hp : p ∉ s.keys c) :
    Store.landSnap repoMerge s.abs c p = (repoMerge p).empty := by
  have hw : p ∉ c.writes := fun h => hp (mem_keys.2 (.inr h))
  have hm : ∀ ds : List ChangeId, (∀ d ∈ ds, d ∈ c.deps) →
      Store.mergeSnaps repoMerge s.abs.snap p ds = (repoMerge p).empty := by
    intro ds hds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      show (repoMerge p).join ((s.snapAt d p).absAt p) _ = _
      have : s.snapAt d p = RC.empty p :=
        get_of_not_mem fun h => hp (mem_keys.2 (.inl ⟨d, hds d (List.mem_cons_self ..), h⟩))
      rw [this, RC.absAt_empty, ih (fun d' h' => hds d' (List.mem_cons_of_mem _ h')),
        merge_empty_empty]
  unfold Store.landSnap
  rw [hm c.deps (fun _ h => h), opsAt_nil hw, (repoMerge p).render_nil, merge_empty_empty]

theorem absAt_newSnap (s : EStore) (c : Change R) (p : Path) :
    ((s.newSnap c).get p).absAt p = Store.landSnap repoMerge s.abs c p := by
  rw [newSnap_get]
  split
  · exact absAt_landSnap s c p
  · next h => rw [RC.absAt_empty, landSnap_empty s c h]

theorem abs_landC (s : EStore) (c : Change R) :
    (s.landC c).abs =
      { repo := { s.repo with main := s.repo.main ++ [c.id] }
        snap := fun i => if i = c.id then Store.landSnap repoMerge s.abs c else s.abs.snap i
        head := fun p => (repoMerge p).join (s.abs.head p) (Store.landSnap repoMerge s.abs c p) } := by
  show (⟨_, _, _⟩ : Store.SnapStore R) = ⟨_, _, _⟩
  congr 1
  · funext i p
    rw [landC_snapAt]
    by_cases h : i = c.id
    · rw [ite_eq_left h, ite_eq_left h]; exact absAt_newSnap s c p
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  · funext p
    rw [landC_head_get]
    split
    · rw [RC.absAt_join, absAt_newSnap]; rfl
    · next h =>
      have h1 : s.head.get p = RC.empty p := get_of_not_mem fun h' => h (.inl h')
      have h2 : p ∉ s.keys c := fun h' => h (.inr h')
      show _ = (repoMerge p).join ((s.head.get p).absAt p) _
      rw [RC.absAt_empty, h1, RC.absAt_empty, landSnap_empty s c h2, merge_empty_empty]

/-! ### The store invariant -/

structure SInv (s : EStore) : Prop where
  hk : ∀ p, Kinded p (s.head.get p)
  sk : ∀ i p, Kinded p (s.snapAt i p)
  inv : ∀ p, (s.head.get p).asLines.Inv
  subT : ∀ i p, ∀ o ∈ (s.snapAt i p).asTree.ops, o ∈ (s.head.get p).asTree.ops
  subL : ∀ i p, ∀ o ∈ (s.snapAt i p).asLines.ops, o ∈ (s.head.get p).asLines.ops

theorem sinv_init : SInv init where
  hk p := kinded_empty p
  sk _ p := kinded_empty p
  inv p := by cases p <;> exact LSnap.inv_empty
  subT _ p o ho := absurd ho (by rw [show init.snapAt _ p = RC.empty p from rfl, (empty_ops p).1]; exact List.not_mem_nil)
  subL _ p o ho := absurd ho (by rw [show init.snapAt _ p = RC.empty p from rfl, (empty_ops p).2]; exact List.not_mem_nil)

theorem sinv_landC {s : EStore} (I : SInv s) (c : Change R) : SInv (s.landC c) := by
  have hk : ∀ p, Kinded p ((s.landC c).head.get p) := by
    intro p; rw [landC_head_get]; split
    · exact kinded_join _ _ _
    · exact kinded_empty _
  have nk : ∀ p, Kinded p ((s.newSnap c).get p) := by
    intro p; rw [newSnap_get]; split
    · exact kinded_apply _ _ _
    · exact kinded_empty _
  have old : ∀ p, (∀ o, o ∈ (s.head.get p).asTree.ops → o ∈ ((s.landC c).head.get p).asTree.ops) ∧
      (∀ o, o ∈ (s.head.get p).asLines.ops → o ∈ ((s.landC c).head.get p).asLines.ops) := by
    intro p
    by_cases hp : p ∈ s.head.map (·.1)
    · rw [landC_head_get, ite_eq_left (Or.inl hp)]
      exact mem_join_left p _ (I.hk p)
    · rw [get_of_not_mem hp, (empty_ops p).1, (empty_ops p).2]
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  have new : ∀ p, (∀ o, o ∈ ((s.newSnap c).get p).asTree.ops →
        o ∈ ((s.landC c).head.get p).asTree.ops) ∧
      (∀ o, o ∈ ((s.newSnap c).get p).asLines.ops → o ∈ ((s.landC c).head.get p).asLines.ops) := by
    intro p
    by_cases hp : p ∈ s.keys c
    · rw [landC_head_get, ite_eq_left (Or.inr hp)]
      exact mem_join_right p _ (nk p)
    · rw [newSnap_get, ite_eq_right hp, (empty_ops p).1, (empty_ops p).2]
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · intro i p; rw [landC_snapAt]; split
    · exact nk p
    · exact I.sk i p
  · intro p; rw [landC_head_get]; split
    · cases p with
      | nil => exact LSnap.inv_empty
      | cons k ks => exact LSnap.inv_join _ (I.inv _)
    · cases p <;> exact LSnap.inv_empty
  · intro i p o ho
    rw [landC_snapAt] at ho
    split at ho
    · exact (new p).1 o ho
    · exact (old p).1 o (I.subT i p o ho)
  · intro i p o ho
    rw [landC_snapAt] at ho
    split at ho
    · exact (new p).2 o ho
    · exact (old p).2 o (I.subL i p o ho)

theorem sinv_run {a b : EStore} (h : Run a b) (I : SInv a) : SInv b := by
  induction h with
  | refl => exact I
  | step st _ ih =>
    apply ih
    cases st with
    | submit c h =>
      unfold submit at h
      split at h
      · cases h
      · cases h; exact ⟨I.hk, I.sk, I.inv, I.subT, I.subL⟩
    | land i h =>
      unfold land at h
      split at h
      · cases h
      · split at h
        · cases h; exact sinv_landC I _
        · cases h

theorem mergeSnaps_sub {s : EStore} (I : SInv s) (p : Path) (ds : List ChangeId) :
    (∀ o, o ∈ (s.mergeSnaps p ds).asTree.ops → o ∈ (s.head.get p).asTree.ops) ∧
    (∀ o, o ∈ (s.mergeSnaps p ds).asLines.ops → o ∈ (s.head.get p).asLines.ops) := by
  induction ds with
  | nil =>
    show (∀ o, o ∈ (RC.empty p).asTree.ops → _) ∧ (∀ o, o ∈ (RC.empty p).asLines.ops → _)
    rw [(empty_ops p).1, (empty_ops p).2]
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | cons d ds ih =>
    show (∀ o, o ∈ (RC.join p _ _).asTree.ops → _) ∧ (∀ o, o ∈ (RC.join p _ _).asLines.ops → _)
    refine ⟨fun o h => ?_, fun o h => ?_⟩
    · rcases (mem_join_inv p _ _).1 o h with h | h
      · exact I.subT d p o h
      · exact ih.1 o h
    · rcases (mem_join_inv p _ _).2 o h with h | h
      · exact I.subL d p o h
      · exact ih.2 o h

/-! ## The theorems -/

theorem abs_init : init.abs = Store.init repoMerge := by
  show (⟨_, _, _⟩ : Store.SnapStore R) = ⟨_, _, _⟩
  congr 1
  · funext i p; exact RC.absAt_empty p
  · funext p; exact RC.absAt_empty p

theorem submit_refines {s s' : EStore} {c : Change R} (h : s.submit c = some s') :
    Store.SStep repoMerge open_ s.abs s'.abs := by
  unfold submit at h
  split at h
  · cases h
  · next hf =>
    cases h
    exact Store.SStep.submit c hf

theorem land_refines {s s' : EStore} {i : ChangeId} (h : s.land i = some s') :
    Store.SStep repoMerge open_ s.abs s'.abs := by
  unfold land at h
  split at h
  · cases h
  · next c hfind =>
    split at h
    · next hcond =>
      cases h
      rw [abs_landC]
      have hc : c ∈ s.repo.store := List.mem_of_find?_eq_some hfind
      exact Store.SStep.land c hc hcond.1 hcond.2 trivial
    · cases h

theorem run_refines {s s' : EStore} (h : Run s s') : Store.SRun repoMerge open_ s.abs s'.abs := by
  induction h with
  | refl s => exact Store.SRun.refl _
  | step st _ ih =>
    cases st with
    | submit c h => exact Store.SRun.step (submit_refines h) ih
    | land i h => exact Store.SRun.step (land_refines h) ih

/-- Every reachable store is a Level B run from the empty repository. -/
theorem repo_run {s : EStore} (h : Run init s) : Mochi.Run open_ ⟨[], []⟩ s.repo := by
  have := Store.run_refines repoMerge (run_refines h)
  rwa [abs_init] at this

/-- The head snapshot is the Level A content, at every key. -/
theorem head_eq_content {s : EStore} (h : Run init s) (p : Path) :
    (s.head.get p).absAt p = s.repo.content p := by
  have := Store.head_eq_content repoMerge (g := open_) (by rw [← abs_init]; exact run_refines h) p
  exact this

/-- Every line snapshot in a reachable store has `G = canon ops`. -/
theorem head_inv {s : EStore} (h : Run init s) (p : Path) : (s.head.get p).asLines.Inv :=
  (sinv_run h sinv_init).inv p

theorem head_lines_flatten {s : EStore} (h : Run init s) (k : String) (ks : List String) {d : Lines.Doc}
    (hf : flatten (s.head.get (k :: ks)).asLines = some d) :
    Store.Graggle.Denotes (s.repo.content (k :: ks)) d := by
  have h1 := (LSnap.denotes_iff (head_inv h (k :: ks)) d).1 (Mochi.Impl.LinesS.flatten_sound hf)
  rw [← head_eq_content h]
  exact h1

theorem head_tree_flatten {s : EStore} (h : Run init s) {t : List (Tree.Inode × Tree.Loc)}
    (hf : TreeK.flatten (s.head.get treePath).asTree = some t) :
    TGraph.Denotes (s.repo.content treePath) (ofList t) := by
  have h1 := (Mochi.Impl.TreeK.flatten_sound hf).1
  rw [← head_eq_content h]
  exact (TreeK.denotes_iff _ _).2 h1

/-- Every landed change's snapshot has only ops the head has. -/
theorem snap_sub_head {s : EStore} (h : Run init s) (i : ChangeId) (p : Path) :
    (∀ o ∈ (s.snapAt i p).asTree.ops, o ∈ (s.head.get p).asTree.ops) ∧
    (∀ o ∈ (s.snapAt i p).asLines.ops, o ∈ (s.head.get p).asLines.ops) :=
  ⟨(sinv_run h sinv_init).subT i p, (sinv_run h sinv_init).subL i p⟩

set_option linter.unusedVariables false in
/-- Landing a change whose ops are new applies exactly those ops to the head. -/
theorem landC_head {s : EStore} (h : Run init s) (c : Change R)
    (hdeps : ∀ d ∈ c.deps, d ∈ s.repo.main)
    (hfresh : ∀ p, RC.Fresh p (c.opsAt p) (s.head.get p)) (p : Path) :
    (s.landC c).head.get p = RC.apply p (c.opsAt p) (s.head.get p) := by
  have I := sinv_run h sinv_init
  rw [landC_head_get]
  by_cases hk : p ∈ s.keys c
  · rw [ite_eq_left (Or.inr hk), newSnap_get, ite_eq_left hk]
    unfold landSnap
    have hsub := mergeSnaps_sub I p c.deps
    cases p with
    | nil =>
      obtain ⟨hn, hf⟩ := hfresh []
      show RC.tree (TSnap.apply (TSnap.apply (c.opsAt []) (s.mergeSnaps [] c.deps).asTree).ops
        (s.head.get []).asTree) = RC.tree ((s.head.get []).asTree.apply (c.opsAt []))
      rw [tapply_ops _ _ hn (fun o ho hm => hf o ho (hsub.1 o hm))]
      exact congrArg RC.tree ((tapply_append (s.mergeSnaps [] c.deps).asTree.ops (c.opsAt []) _).trans
        (congrArg _ (tapply_of_sub _ _ hsub.1)))
    | cons k ks =>
      obtain ⟨hn, hf⟩ := hfresh (k :: ks)
      show RC.lines (LSnap.apply (LSnap.apply (c.opsAt (k :: ks))
        (s.mergeSnaps (k :: ks) c.deps).asLines).ops (s.head.get (k :: ks)).asLines) =
        RC.lines ((s.head.get (k :: ks)).asLines.apply (c.opsAt (k :: ks)))
      rw [lapply_ops _ _ hn (fun o ho hm => hf o ho (hsub.2 o hm))]
      exact congrArg RC.lines ((lapply_append (s.mergeSnaps (k :: ks) c.deps).asLines.ops
        (c.opsAt (k :: ks)) _).trans (congrArg _ (lapply_of_sub _ _ hsub.2)))
  · have hw : p ∉ c.writes := fun h' => hk (mem_keys.2 (.inr h'))
    rw [opsAt_nil hw]
    have hn : (s.newSnap c).get p = RC.empty p := by rw [newSnap_get, ite_eq_right hk]
    split
    · rw [hn]
      cases p with
      | nil => obtain ⟨t, ht⟩ := I.hk []; rw [ht]; rfl
      | cons k ks => obtain ⟨l, hl⟩ := I.hk (k :: ks); rw [hl]; rfl
    · next hh =>
      rw [get_of_not_mem (fun h' => hh (.inl h'))]
      cases p <;> rfl

theorem land_cost_aux (A C : List Lines.Op) (D : LSnap) :
    ∃ W, (LSnap.apply C (LSnap.apply A D)).g.edges = D.g.edges ++ W ∧
      W.length ≤ (Lines.edges C).length + (Lines.edges (A.filter (· ∉ D.ops))).length := by
  obtain ⟨W, hW, hl⟩ := lapply_edges (A ++ C) D
  refine ⟨W, by rw [← lapply_append, hW], ?_⟩
  rw [List.filter_append, Store.edges_append, List.length_append] at hl
  have := len_edges_filter_le C (· ∉ D.ops)
  omega

/-- G2: the edges landing writes into the first parent's graph. -/
theorem land_cost (s : EStore) (c : Change R) {d₀ : ChangeId} {rest : List ChangeId}
    (hd : c.deps = d₀ :: rest) (k : String) (ks : List String) :
    ∃ W, (s.landSnap c (k :: ks)).asLines.g.edges = (s.snapAt d₀ (k :: ks)).asLines.g.edges ++ W ∧
      W.length ≤ (Lines.edges (c.opsAt (k :: ks) : List Lines.Op)).length +
        (Lines.edges ((s.mergeSnaps (k :: ks) rest).asLines.ops.filter
          (· ∉ (s.snapAt d₀ (k :: ks)).asLines.ops))).length := by
  unfold landSnap
  rw [hd]
  exact land_cost_aux (s.mergeSnaps (k :: ks) rest).asLines.ops (c.opsAt (k :: ks))
    (s.snapAt d₀ (k :: ks)).asLines

end EStore
end Mochi.Impl
