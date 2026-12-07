import Mochi.Impl.Landing
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# M1: the indexed landing engine (G2)

The list engine (`Impl/Landing.lean`) scans the landed set to decide `Stale`
and keeps its store, `main` and log as lists. This engine keeps them in
`Std.TreeMap`/`Std.TreeSet` indexes:

* `changes`: id ↦ change; `mainSet`: the ids on `main`; `log`: version ↦ entry.
* `writers`: path ↦ how often landed changes write it (one count per write).
* `info`: landed id ↦ `P` = the id and its causal past (a set), `C` = the
  write counts of `P`, and a rank (the version it landed at).

`Stale` by counting: `c` is stale iff some path `p` it reads has
`writers[p] ≠ K[p]`, where `K` counts the writes of `c`'s causal past. The
causal past lies on `main` (every recorded `main` is closed under
dependencies), so the difference counts the writes of landed changes `c`
did not see. A per-path last-writer index would not do: two concurrent
writers of `p`, with `c` seeing only the later one, make `c` stale although
the last writer is in its past (`tools/land_index_check.py --mutate
last_writer`).

The causal past of `c` reuses its first dependency's `P` and `C`. Further
dependencies (merges) are absorbed by a depth-first walk that stops at nodes
already in `P`, so it visits only what the other parents bring and the first
parent lacks.

Every map operation goes through `op`, which counts one, in the `Cost`
monad: a value plus a count. Each counted operation is one `TreeMap`/`TreeSet`
call, which is `O(log n)` in a balanced tree; the backend's `add`/`clean`
and the gate check count one each (their own cost is theirs). The store,
`main` and the log's `main`s are also kept as reversed lists (`cons` only)
for the abstraction.

Theorems:
* `submit_sim`, `land_sim`, `restore_sim`, `undo_sim`: each operation does
  what the list engine does (same result or error), keeping the simulation
  relation `Rel`. `iexec_refines`: every indexed run is a run of the list
  engine, hence (`exec_refines`) an `LRun` of the spec.
* `land_cost`: a landing costs at most
  `9 · (1 + |deps| + |reads| + |writes| + absorbed)` map operations, where
  `absorbed` sums `1 + |deps x| + |writes x|` over the changes in `c`'s causal
  past that its first dependency's past lacks: the merge, as in
  `Store.land_cost`. `land_cost_single`: with at most one dependency there is
  no merge term, so the cost is `O(|deps| + |reads| + |writes|)` map
  operations, independent of the history. `submit_cost`, `restore_cost`,
  `undo_cost`: at most 3.

Brute-force evidence: `tools/land_index_check.py` (differential against the
list engine, and the cost bound).
-/

namespace Mochi.Impl.Indexed

open Std Mochi.LeanFacts

universe u

/-! ## Counting map operations -/

/-- A value and the number of map operations spent computing it. -/
structure Cost (α : Type u) where
  val : α
  ops : Nat

instance : Monad Cost where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.ops + (f x.val).ops⟩

/-- One map operation, returning `a`. -/
def op {α : Type u} (a : α) : Cost α := ⟨a, 1⟩

@[simp] theorem val_pure {α : Type u} (a : α) : (pure a : Cost α).val = a := rfl
@[simp] theorem ops_pure {α : Type u} (a : α) : (pure a : Cost α).ops = 0 := rfl
@[simp] theorem val_bind {α β : Type u} (x : Cost α) (f : α → Cost β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem ops_bind {α β : Type u} (x : Cost α) (f : α → Cost β) :
    (x >>= f).ops = x.ops + (f x.val).ops := rfl
@[simp] theorem val_op {α : Type u} (a : α) : (op a).val = a := rfl
@[simp] theorem ops_op {α : Type u} (a : α) : (op a).ops = 1 := rfl

variable {R : Registry}

abbrev IdSet := TreeSet ChangeId compare
abbrev Counts := TreeMap Path Nat compare

/-! ## Spec-side counting -/

/-- The writes of the change with id `x` in `S` (with repetition). -/
def idWrites (S : List (Change R)) (x : ChangeId) : List Path :=
  ((S.find? (·.id == x)).map Change.writes).getD []

def idDeps (S : List (Change R)) (x : ChangeId) : List ChangeId :=
  ((S.find? (·.id == x)).map Change.deps).getD []

/-- How often the changes with ids in `M` write `p`. -/
def cnt (S : List (Change R)) (M : List ChangeId) (p : Path) : Nat :=
  (M.map fun x => (idWrites S x).count p).sum

/-- The merge term of `land_cost`. -/
def absorbSize (S : List (Change R)) (M : List ChangeId) : Nat :=
  (M.map fun x => 1 + (idDeps S x).length + (idWrites S x).length).sum

/-! ## The engine -/

/-- A gate decided on contents alone, agreeing with `g` on correct content. -/
structure CGate (B : Backend R) (g : Gate R) where
  check : B.σ → B.σ → Bool
  check_iff : ∀ store m s m' s', Holds B s ⟨store, m⟩ → Holds B s' ⟨store, m'⟩ →
    (check s s' = true ↔ g ⟨store, m⟩ ⟨store, m'⟩)

variable {B : Backend R}

def CGate.toExec {g : Gate R} (G : CGate B g) : ExecGate B g :=
  ⟨fun _ _ s _ s' => G.check s s', G.check_iff⟩

/-- The open gate. -/
def CGate.top : CGate B (fun _ _ => True) :=
  ⟨fun _ _ => true, fun _ _ _ _ _ _ _ => by simp⟩

/-- The proof gate P1-P3 over a content facts extractor. -/
def CGate.facts (extract : Repo R → Facts) (extB : B.σ → Facts)
    (hx : ∀ s r, Holds B s r → ∀ d, d ∈ extB s ↔ d ∈ extract r) (pol : Policy)
    [DecidablePred pol.approved] : CGate B (gate extract pol) where
  check s s' := decide (ProofGate pol (extB s) (extB s'))
  check_iff _ _ _ _ _ h h' := by
    rw [decide_eq_true_iff]
    exact ProofGate.congr (hx _ _ h) (hx _ _ h')

structure Info where
  /-- The change itself and its causal past. -/
  past : IdSet
  /-- Per path, how often the changes in `past` write it. -/
  counts : Counts
  /-- The version the change first landed at (kept when it lands again after
  a restore, so dependencies always rank lower). -/
  rank : Nat

structure IEntry (B : Backend R) where
  op : LogOp
  mainRev : List ChangeId
  mainSet : IdSet
  content : B.σ
  writers : Counts

structure IState (B : Backend R) where
  changes : TreeMap ChangeId (Change R) compare
  storeRev : List (Change R)
  mainRev : List ChangeId
  mainSet : IdSet
  content : B.σ
  writers : Counts
  info : TreeMap ChangeId Info compare
  log : TreeMap Nat (IEntry B) compare
  version : Nat

namespace IState

def init : IState B :=
  ⟨∅, [], [], ∅, B.empty, ∅, ∅, (∅ : TreeMap Nat (IEntry B) compare).insert 0 ⟨.init, [], ∅, B.empty, ∅⟩, 1⟩

def casOk (v : Nat) : Option Nat → Bool
  | none => true
  | some w => w == v

/-- Add one to `p`'s count for each write. Two operations per write. -/
def bump : Counts → List Path → Cost Counts
  | C, [] => pure C
  | C, p :: ps => do
    let n ← op (C.getD p 0)
    let C ← op (C.insert p (n + 1))
    bump C ps

def foldC {α : Type} (g : ChangeId → α → Cost α) : List ChangeId → α → Cost α
  | [], a => pure a
  | x :: xs, a => do
    let a ← g x a
    foldC g xs a

/-- Add `x` and its causal past to `(P, C)`, stopping at members of `P`.
Dependencies first, then `x`, so `P` stays closed under dependencies. -/
def absorb (changes : TreeMap ChangeId (Change R) compare) :
    Nat → ChangeId → IdSet × Counts → Cost (IdSet × Counts)
  | 0, _, acc => pure acc
  | f + 1, x, acc => do
    let isIn ← op (acc.1.contains x)
    if isIn then pure acc else
    let cx? ← op changes[x]?
    match cx? with
    | none => pure acc
    | some cx => do
      let acc ← foldC (absorb changes f) cx.deps acc
      let P ← op (acc.1.insert x)
      let C ← bump acc.2 cx.writes
      pure (P, C)

/-- The causal past of a change with these dependencies, and its write counts. -/
def pastOf (s : IState B) : List ChangeId → Cost (IdSet × Counts)
  | [] => pure (∅, ∅)
  | d :: ds => do
    let inf? ← op s.info[d]?
    match inf? with
    | none => pure (∅, ∅)
    | some inf => foldC (absorb s.changes s.version) ds (inf.past, inf.counts)

/-- The first dependency not on `main`. One operation per dependency checked. -/
def firstMissing (M : IdSet) : List ChangeId → Cost (Option ChangeId)
  | [] => pure none
  | d :: ds => do
    let b ← op (M.contains d)
    if b then firstMissing M ds else pure (some d)

/-- Stale iff some read path has more landed writes than the causal past has.
Two operations per read. -/
def staleC (W K : Counts) : List Path → Cost Bool
  | [] => pure false
  | p :: ps => do
    let a ← op (W.getD p 0)
    let b ← op (K.getD p 0)
    if a != b then pure true else staleC W K ps

def conflictC (content : B.σ) : List Path → Cost Bool
  | [] => pure false
  | p :: ps => do
    let b ← op (B.clean content p)
    if !b then pure true else conflictC content ps

def submitC (s : IState B) (c : Change R) : Cost (Except Err (IState B)) := do
  let has ← op (s.changes.contains c.id)
  if has then return .error .duplicate
  let changes ← op (s.changes.insert c.id c)
  let log ← op (s.log.insert s.version ⟨.submit c.id, s.mainRev, s.mainSet, s.content, s.writers⟩)
  return .ok { s with changes, storeRev := c :: s.storeRev, log, version := s.version + 1 }

def landC {g : Gate R} (G : CGate B g) (s : IState B) (i : ChangeId) (expect : Option Nat) :
    Cost (Except Err (IState B)) := do
  if !casOk s.version expect then return .error .casMismatch
  let c? ← op s.changes[i]?
  match c? with
  | none => return .error .missing
  | some c =>
    let isLanded ← op (s.mainSet.contains i)
    if isLanded then return .error .alreadyLanded
    let miss ← firstMissing s.mainSet c.deps
    match miss with
    | some d => return .error (.depMissing d)
    | none =>
      let acc ← s.pastOf c.deps
      let st ← staleC s.writers acc.2 c.reads
      let content' ← op (B.add s.content c)
      let kf ← conflictC content' c.writes
      let ok ← op (G.check s.content content')
      if !ok then return .error .gateRefused
      let fs := State.flags st kf
      let W ← bump s.writers c.writes
      let C ← bump acc.2 c.writes
      let P ← op (acc.1.insert i)
      let old ← op s.info[i]?
      let info ← op (s.info.insert i ⟨P, C, (old.map (·.rank)).getD s.version⟩)
      let mainSet ← op (s.mainSet.insert i)
      let log ← op (s.log.insert s.version ⟨.land i fs, i :: s.mainRev, mainSet, content', W⟩)
      return .ok { s with
        mainRev := i :: s.mainRev, mainSet, content := content', writers := W, info, log,
        version := s.version + 1 }

def restoreC {g : Gate R} (G : CGate B g) (s : IState B) (k : Nat) (expect : Option Nat) :
    Cost (Except Err (IState B)) := do
  if !casOk s.version expect then return .error .casMismatch
  let e? ← op s.log[k]?
  match e? with
  | none => return .error .badIndex
  | some e =>
    let ok ← op (G.check s.content e.content)
    if !ok then return .error .gateRefused
    let log ← op (s.log.insert s.version ⟨.restore k, e.mainRev, e.mainSet, e.content, e.writers⟩)
    return .ok { s with
      mainRev := e.mainRev, mainSet := e.mainSet, content := e.content, writers := e.writers, log,
      version := s.version + 1 }

def undoC {g : Gate R} (G : CGate B g) (s : IState B) (expect : Option Nat) :
    Cost (Except Err (IState B)) :=
  if s.version < 2 then pure (.error .nothingToUndo) else s.restoreC G (s.version - 2) expect

def submit (s : IState B) (c : Change R) := (s.submitC c).val
def land {g : Gate R} (G : CGate B g) (s : IState B) (i : ChangeId) (e : Option Nat) :=
  (s.landC G i e).val
def restore {g : Gate R} (G : CGate B g) (s : IState B) (k : Nat) (e : Option Nat) :=
  (s.restoreC G k e).val
def undo {g : Gate R} (G : CGate B g) (s : IState B) (e : Option Nat) := (s.undoC G e).val

end IState

/-! ## Simulation relation with the list engine -/

/-- A log entry's indexes describe its `main` over store `S`. -/
structure EntryOK (S : List (Change R)) (e : IEntry B) : Prop where
  set : ∀ i, i ∈ e.mainSet ↔ i ∈ e.mainRev
  writers : ∀ p, e.writers.getD p 0 = cnt S e.mainRev p
  nodup : e.mainRev.Nodup
  /-- Recorded `main`s are closed under dependencies. -/
  closed : ∀ x ∈ e.mainRev, ∀ y, InPast S x y → y ∈ e.mainRev

/-- A change's cached past and write counts over store `S`. -/
structure InfoOK (S : List (Change R)) (x : ChangeId) (inf : Info) : Prop where
  past : ∀ y, y ∈ inf.past ↔ y = x ∨ InPast S x y
  counts : ∃ L : List ChangeId, L.Nodup ∧ (∀ y, y ∈ L ↔ y ∈ inf.past) ∧
    ∀ p, inf.counts.getD p 0 = cnt S L p

structure Rel (is : IState B) (s : State B) : Prop where
  store : is.storeRev.reverse = s.store
  main : is.mainRev.reverse = s.main
  content : is.content = s.content
  version : is.version = s.log.length
  log : ∀ k (h : k < s.log.length), ∃ e, is.log[k]? = some e ∧ e.op = s.log[k].op ∧
    e.mainRev.reverse = s.log[k].main ∧ e.content = s.log[k].content ∧ EntryOK s.store e
  log_none : ∀ k, s.log.length ≤ k → is.log[k]? = none
  cur : EntryOK s.store ⟨.init, is.mainRev, is.mainSet, is.content, is.writers⟩
  changes : ∀ i, is.changes[i]? = s.store.find? (·.id == i)
  info : ∀ x inf, is.info[x]? = some inf → InfoOK s.store x inf ∧ inf.rank < is.version ∧
    ∃ cx ∈ s.store, cx.id = x ∧ ∀ d ∈ cx.deps, ∃ inf', is.info[d]? = some inf' ∧ inf'.rank < inf.rank
  info_main : ∀ k (h : k < s.log.length), ∀ i ∈ s.log[k].main, ∃ inf, is.info[i]? = some inf

/-- Indexed and list results agree: the same error, or related states. -/
inductive Match : Except Err (IState B) → Except Err (State B) → Prop
  | ok {is s} : Rel is s → Match (.ok is) (.ok s)
  | error (e : Err) : Match (.error e) (.error e)

/-! ## Proofs: helpers -/

open IState

section Helpers

variable {S : List (Change R)}

theorem find_some {x : ChangeId} {c : Change R} (h : S.find? (·.id == x) = some c) :
    c ∈ S ∧ c.id = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem idWrites_of_mem (hids : (S.map (·.id)).Nodup) {c : Change R} (hc : c ∈ S) :
    idWrites S c.id = c.writes := by
  simp [idWrites, State.find_id hids hc]

theorem idDeps_of_mem (hids : (S.map (·.id)).Nodup) {c : Change R} (hc : c ∈ S) :
    idDeps S c.id = c.deps := by
  simp [idDeps, State.find_id hids hc]

theorem find_append_of_mem {c : Change R} {x : ChangeId} (hx : x ∈ S.map (·.id)) :
    (S ++ [c]).find? (·.id == x) = S.find? (·.id == x) := by
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
  obtain ⟨c₀, h₀⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := (·.id == c'.id))).2 ⟨c', hc', beq_iff_eq.2 rfl⟩)
  rw [List.find?_append, h₀]
  rfl

theorem idWrites_append {c : Change R} {x : ChangeId} (hx : x ∈ S.map (·.id)) :
    idWrites (S ++ [c]) x = idWrites S x := by
  simp only [idWrites, find_append_of_mem hx]

theorem idDeps_append {c : Change R} {x : ChangeId} (hx : x ∈ S.map (·.id)) :
    idDeps (S ++ [c]) x = idDeps S x := by
  simp only [idDeps, find_append_of_mem hx]

@[simp] theorem cnt_nil (p : Path) : cnt S [] p = 0 := rfl

theorem cnt_cons (x : ChangeId) (M : List ChangeId) (p : Path) :
    cnt S (x :: M) p = (idWrites S x).count p + cnt S M p := by
  simp [cnt]

theorem cnt_append (M N : List ChangeId) (p : Path) : cnt S (M ++ N) p = cnt S M p + cnt S N p := by
  simp [cnt, List.sum_append]

theorem cnt_perm {M N : List ChangeId} (h : M.Perm N) (p : Path) : cnt S M p = cnt S N p :=
  (h.map _).sum_nat

theorem cnt_reverse (M : List ChangeId) (p : Path) : cnt S M.reverse p = cnt S M p :=
  cnt_perm (List.reverse_perm M) p

theorem cnt_store_append {c : Change R} {M : List ChangeId} (hM : ∀ x ∈ M, x ∈ S.map (·.id))
    (p : Path) : cnt (S ++ [c]) M p = cnt S M p := by
  unfold cnt
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [idWrites_append (hM x hx)]

/-- Weighted size of absorbed changes, as the walk spends it. -/
def wsum (S : List (Change R)) (A : List ChangeId) : Nat :=
  (A.map fun y => 3 + (idDeps S y).length + 2 * (idWrites S y).length).sum

theorem wsum_append (A A' : List ChangeId) : wsum S (A ++ A') = wsum S A + wsum S A' := by
  simp [wsum, List.sum_append]

theorem wsum_cons (x : ChangeId) (A : List ChangeId) :
    wsum S (x :: A) = 3 + (idDeps S x).length + 2 * (idWrites S x).length + wsum S A := by
  simp [wsum]

theorem wsum_le_absorbSize' (M : List ChangeId) : wsum S M ≤ 3 * absorbSize S M := by
  unfold wsum absorbSize
  induction M with
  | nil => simp
  | cons x M ih => simp only [List.map_cons, List.sum_cons]; omega

theorem wsum_le_absorbSize {A M : List ChangeId} (h : A.Perm M) : wsum S A ≤ 3 * absorbSize S M := by
  rw [show wsum S A = wsum S M from (h.map _).sum_nat]
  exact wsum_le_absorbSize' M

end Helpers

theorem getD_insert_path (C : Counts) (k q : Path) (v : Nat) :
    (C.insert k v).getD q 0 = if k = q then v else C.getD q 0 := by
  rw [TreeMap.getD_insert]
  simp only [compare_eq_iff_eq]

theorem bump_val (C : Counts) (ps : List Path) (q : Path) :
    (bump C ps).val.getD q 0 = C.getD q 0 + ps.count q := by
  induction ps generalizing C with
  | nil => simp [bump]
  | cons p ps ih =>
    simp only [bump, val_bind, val_op]
    rw [ih, getD_insert_path, List.count_cons]
    by_cases h : p = q
    · subst h; simp; omega
    · simp [h]

theorem bump_ops (C : Counts) (ps : List Path) : (bump C ps).ops = 2 * ps.length := by
  induction ps generalizing C with
  | nil => simp [bump]
  | cons p ps ih => simp only [bump, ops_bind, ops_op, ih, List.length_cons]; omega

theorem firstMissing_val (M : IdSet) (ds : List ChangeId) :
    (firstMissing M ds).val = ds.find? (fun d => !M.contains d) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [firstMissing, val_bind, val_op, List.find?_cons]
    cases h : M.contains d <;> simp [ih]

theorem firstMissing_ops (M : IdSet) (ds : List ChangeId) : (firstMissing M ds).ops ≤ ds.length := by
  induction ds with
  | nil => simp [firstMissing]
  | cons d ds ih =>
    simp only [firstMissing, ops_bind, ops_op, List.length_cons]
    cases M.contains d <;> simp <;> omega

theorem staleC_val (W K : Counts) (ps : List Path) :
    (staleC W K ps).val = ps.any fun p => W.getD p 0 != K.getD p 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [staleC, val_bind, val_op, List.any_cons]
    by_cases h : W.getD p 0 = K.getD p 0
    · simp [h, ih]
    · simp [h]

theorem staleC_ops (W K : Counts) (ps : List Path) : (staleC W K ps).ops ≤ 2 * ps.length := by
  induction ps with
  | nil => simp [staleC]
  | cons p ps ih =>
    simp only [staleC, ops_bind, ops_op, List.length_cons]
    by_cases h : W.getD p 0 = K.getD p 0
    · simp [h]; omega
    · simp [h]; omega

theorem conflictC_val (content : B.σ) (ps : List Path) :
    (conflictC content ps).val = ps.any fun p => !B.clean content p := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [conflictC, val_bind, val_op, List.any_cons]
    cases h : B.clean content p <;> simp [ih]

theorem conflictC_ops (content : B.σ) (ps : List Path) : (conflictC content ps).ops ≤ ps.length := by
  induction ps with
  | nil => simp [conflictC]
  | cons p ps ih =>
    simp only [conflictC, ops_bind, ops_op, List.length_cons]
    cases B.clean content p <;> simp <;> omega

/-! ## Proofs: causal pasts and the depth-first walk -/

section Walk

variable {S : List (Change R)}

/-- A change's causal past is its dependencies and their pasts. -/
theorem inPast_decomp (hids : (S.map (·.id)).Nodup) {c : Change R} (hc : c ∈ S) (y : ChangeId) :
    InPast S c.id y ↔ ∃ d ∈ c.deps, y = d ∨ InPast S d y := by
  constructor
  · have key : ∀ {a y}, InPast S a y → a = c.id → ∃ d ∈ c.deps, y = d ∨ InPast S d y := by
      intro a y h
      induction h with
      | @dep c₀ d hc₀ hd =>
        intro ha
        have : c₀ = c := Store.eq_of_key_eq hids hc₀ hc ha
        subst this
        exact ⟨d, hd, .inl rfl⟩
      | @trans a b y _ hby ih₁ _ =>
        intro ha
        obtain ⟨d, hd, hb⟩ := ih₁ ha
        refine ⟨d, hd, .inr ?_⟩
        rcases hb with rfl | hb
        · exact hby
        · exact .trans hb hby
    exact fun h => key h rfl
  · rintro ⟨d, hd, rfl | h⟩
    · exact .dep hc hd
    · exact .trans (.dep hc hd) h

/-- Ranks: every cached change is in the store, and its dependencies are
cached with smaller ranks. -/
def Ranked (S : List (Change R)) (info : TreeMap ChangeId Info compare) : Prop :=
  ∀ x inf, info[x]? = some inf → ∃ cx ∈ S, cx.id = x ∧
    ∀ d ∈ cx.deps, ∃ inf', info[d]? = some inf' ∧ inf'.rank < inf.rank

theorem inPast_rank (hids : (S.map (·.id)).Nodup) {info : TreeMap ChangeId Info compare}
    (hR : Ranked S info) {a b : ChangeId} (h : InPast S a b) :
    ∀ ia, info[a]? = some ia → ∃ ib, info[b]? = some ib ∧ ib.rank < ia.rank := by
  induction h with
  | @dep c₀ d hc₀ hd =>
    intro ia ha
    obtain ⟨cx, hcx, hid, hdeps⟩ := hR _ ia ha
    have : c₀ = cx := Store.eq_of_key_eq hids hc₀ hcx hid.symm
    subst this
    exact hdeps d hd
  | trans _ _ ih₁ ih₂ =>
    intro ia ha
    obtain ⟨ib, hb, hlt⟩ := ih₁ ia ha
    obtain ⟨ic, hc, hlt'⟩ := ih₂ ib hb
    exact ⟨ic, hc, by omega⟩

theorem inPast_irrefl (hids : (S.map (·.id)).Nodup) {info : TreeMap ChangeId Info compare}
    (hR : Ranked S info) {a : ChangeId} {ia : Info} (ha : info[a]? = some ia) : ¬ InPast S a a := by
  intro h
  obtain ⟨ib, hb, hlt⟩ := inPast_rank hids hR h ia ha
  rw [ha] at hb
  cases hb
  omega

theorem inPast_cached (hids : (S.map (·.id)).Nodup) {info : TreeMap ChangeId Info compare}
    (hR : Ranked S info) {a b : ChangeId} {ia : Info} (ha : info[a]? = some ia) (h : InPast S a b) :
    b ∈ S.map (·.id) := by
  obtain ⟨ib, hb, -⟩ := inPast_rank hids hR h ia ha
  obtain ⟨cx, hcx, rfl, -⟩ := hR _ ib hb
  exact List.mem_map_of_mem hcx

/-- A walk accumulator: a set closed under the causal past, with a list of
its members and their write counts. -/
structure AccOK (S : List (Change R)) (acc : IdSet × Counts) (L : List ChangeId) : Prop where
  nodup : L.Nodup
  mem : ∀ y, y ∈ L ↔ y ∈ acc.1
  counts : ∀ p, acc.2.getD p 0 = cnt S L p
  closed : ∀ y ∈ acc.1, ∀ z, InPast S y z → z ∈ acc.1

theorem mem_insert_id (P : IdSet) (x y : ChangeId) : y ∈ P.insert x ↔ y = x ∨ y ∈ P := by
  rw [TreeSet.mem_insert, compare_eq_iff_eq, eq_comm]

theorem contains_id (P : IdSet) (x : ChangeId) : P.contains x = true ↔ x ∈ P :=
  TreeSet.contains_iff_mem

variable {changes : TreeMap ChangeId (Change R) compare} {info : TreeMap ChangeId Info compare}

/-- What one call of the walk does at fuel `f`. -/
def WalkSpec (S : List (Change R)) (changes : TreeMap ChangeId (Change R) compare)
    (info : TreeMap ChangeId Info compare) (f : Nat) : Prop :=
  ∀ x acc L, AccOK S acc L → (∃ inf, info[x]? = some inf ∧ inf.rank < f) →
    ∃ A, AccOK S (absorb changes f x acc).val (A ++ L) ∧
      (∀ y, y ∈ A ↔ (y = x ∨ InPast S x y) ∧ y ∉ acc.1) ∧
      (absorb changes f x acc).ops ≤ 1 + wsum S A

theorem fold_spec {f : Nat} (W : WalkSpec S changes info f) :
    ∀ ds acc L, AccOK S acc L → (∀ d ∈ ds, ∃ inf, info[d]? = some inf ∧ inf.rank < f) →
      ∃ A, AccOK S (foldC (absorb changes f) ds acc).val (A ++ L) ∧
        (∀ y, y ∈ A ↔ (∃ d ∈ ds, y = d ∨ InPast S d y) ∧ y ∉ acc.1) ∧
        (foldC (absorb changes f) ds acc).ops ≤ ds.length + wsum S A := by
  intro ds
  induction ds with
  | nil =>
    intro acc L h _
    exact ⟨[], by simpa [foldC] using h, by simp, by simp [foldC, wsum]⟩
  | cons d ds ih =>
    intro acc L h hds
    obtain ⟨A₁, h₁, hA₁, hc₁⟩ := W d acc L h (hds d (List.mem_cons_self ..))
    obtain ⟨A₂, h₂, hA₂, hc₂⟩ := ih _ _ h₁ (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
    refine ⟨A₂ ++ A₁, ?_, ?_, ?_⟩
    · simp only [foldC, val_bind]
      rw [List.append_assoc]; exact h₂
    · intro y
      have e1 : y ∈ (absorb changes f d acc).val.1 ↔ y ∈ A₁ ∨ y ∈ acc.1 := by
        rw [← h₁.mem, List.mem_append, h.mem]
      rw [List.mem_append, hA₂, e1]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (⟨hex, hn⟩ | hy)
        · exact ⟨.inr hex, fun h' => hn (.inr h')⟩
        · obtain ⟨hcl, hn⟩ := (hA₁ y).1 hy
          exact ⟨.inl hcl, hn⟩
      · rintro ⟨hcl | hex, hn⟩
        · exact .inr ((hA₁ y).2 ⟨hcl, hn⟩)
        · by_cases hy1 : y = d ∨ InPast S d y
          · exact .inr ((hA₁ y).2 ⟨hy1, hn⟩)
          · exact .inl ⟨hex, fun h' => h'.elim (fun h'' => hy1 ((hA₁ y).1 h'').1) hn⟩
    · simp only [foldC, ops_bind, List.length_cons, wsum_append]
      omega

theorem walk_spec (hids : (S.map (·.id)).Nodup) (hch : ∀ i, changes[i]? = S.find? (·.id == i))
    (hR : Ranked S info) : ∀ f, WalkSpec S changes info f := by
  intro f
  induction f with
  | zero => intro x acc L _ ⟨inf, _, h⟩; omega
  | succ f ih =>
    intro x acc L h ⟨ix, hix, hrk⟩
    obtain ⟨cx, hcx, hid, hdeps⟩ := hR _ ix hix
    subst hid
    by_cases hin : acc.1.contains cx.id = true
    · have hin' := (contains_id _ _).1 hin
      refine ⟨[], ?_, ?_, ?_⟩
      · simp only [absorb, val_bind, val_op, hin, if_true, val_pure, List.nil_append]; exact h
      · intro y
        simp only [List.not_mem_nil, false_iff, not_and, Classical.not_not]
        rintro (rfl | hy)
        · exact hin'
        · exact h.closed _ hin' _ hy
      · simp [absorb, hin, wsum]
    · have hfind : changes[cx.id]? = some cx := by rw [hch]; exact State.find_id hids hcx
      have hds : ∀ d ∈ cx.deps, ∃ inf, info[d]? = some inf ∧ inf.rank < f := by
        intro d hd
        obtain ⟨inf, h₁, h₂⟩ := hdeps d hd
        exact ⟨inf, h₁, by omega⟩
      obtain ⟨A₁, h₁, hA₁, hc₁⟩ := fold_spec ih cx.deps acc L h hds
      generalize hacc : (foldC (absorb changes f) cx.deps acc).val = acc' at h₁
      have hxA : cx.id ∉ A₁ ++ L := by
        rw [List.mem_append, not_or]
        refine ⟨fun hx => ?_, fun hx => hin ((contains_id _ _).2 ((h.mem _).1 hx))⟩
        obtain ⟨⟨d, hd, hd'⟩, -⟩ := (hA₁ _).1 hx
        apply inPast_irrefl hids hR hix
        rcases hd' with hd' | hd'
        · exact hd' ▸ .dep hcx hd
        · exact .trans (.dep hcx hd) hd'
      refine ⟨cx.id :: A₁, ?_, ?_, ?_⟩
      · simp only [absorb, val_bind, val_op, hin, Bool.false_eq_true, if_false, hfind, hacc,
          val_pure]
        refine ⟨List.nodup_cons.2 ⟨hxA, h₁.nodup⟩, ?_, ?_, ?_⟩
        · intro y
          rw [List.cons_append, List.mem_cons, h₁.mem, mem_insert_id]
        · intro p
          rw [bump_val, h₁.counts, List.cons_append, cnt_cons, idWrites_of_mem hids hcx]
          omega
        · intro y hy z hz
          rw [mem_insert_id] at hy ⊢
          right
          rcases hy with rfl | hy
          · obtain ⟨d, hd, hzd⟩ := (inPast_decomp hids hcx z).1 hz
            rw [← h₁.mem, List.mem_append]
            by_cases hz' : z ∈ acc.1
            · exact .inr ((h.mem z).2 hz')
            · exact .inl ((hA₁ z).2 ⟨⟨d, hd, hzd⟩, hz'⟩)
          · exact h₁.closed y hy z hz
      · intro y
        rw [List.mem_cons, hA₁]
        constructor
        · rintro (rfl | ⟨⟨d, hd, hy⟩, hn⟩)
          · exact ⟨.inl rfl, fun hx => hin ((contains_id _ _).2 hx)⟩
          · refine ⟨.inr ?_, hn⟩
            rcases hy with rfl | hy
            · exact .dep hcx hd
            · exact .trans (.dep hcx hd) hy
        · rintro ⟨rfl | hy, hn⟩
          · exact .inl rfl
          · exact .inr ⟨(inPast_decomp hids hcx y).1 hy, hn⟩
      · simp only [absorb, ops_bind, ops_op, hin, Bool.false_eq_true, if_false, val_bind, val_op,
          hfind, ops_pure, bump_ops, wsum_cons, idDeps_of_mem hids hcx, idWrites_of_mem hids hcx]
        omega

end Walk

/-! ## Proofs: facts from the relation -/

section RelFacts

variable {is : IState B} {s : State B}

theorem Rel.ranked (H : Rel is s) : Ranked s.store is.info :=
  fun x inf h => (H.info x inf h).2.2

theorem Rel.mem_main (H : Rel is s) (i : ChangeId) : i ∈ is.mainSet ↔ i ∈ s.main := by
  rw [H.cur.set, ← H.main, List.mem_reverse]

theorem Rel.contains_main (H : Rel is s) (i : ChangeId) :
    is.mainSet.contains i = decide (i ∈ s.main) := by
  apply Bool.eq_iff_iff.2
  rw [contains_id, H.mem_main, decide_eq_true_iff]

theorem Rel.cached (H : Rel is s) (I : Inv s) : ∀ i ∈ s.main, ∃ inf, is.info[i]? = some inf := by
  obtain ⟨e, he, hm, -⟩ := I.last
  have hlen : s.log.length - 1 < s.log.length := by
    have := List.length_pos_of_mem (List.mem_of_getLast? he); omega
  have : s.log[s.log.length - 1] = e := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlen] at he
    exact Option.some.inj he
  intro i hi
  exact H.info_main _ hlen i (this ▸ hm ▸ hi)

theorem Rel.main_closed (H : Rel is s) : ∀ x ∈ s.main, ∀ y, InPast s.store x y → y ∈ s.main := by
  intro x hx y hy
  rw [← H.main, List.mem_reverse] at hx ⊢
  exact H.cur.closed x hx y hy

theorem Rel.casOk (H : Rel is s) (e : Option Nat) : IState.casOk is.version e = s.casOk e := by
  cases e <;> simp [IState.casOk, State.casOk, State.version, H.version]

theorem idWrites_landed {S : List (Change R)} (hids : (S.map (·.id)).Nodup) {p : Path} {x : ChangeId} :
    p ∈ idWrites S x ↔ ∃ c ∈ S, c.id = x ∧ p ∈ c.writes := by
  constructor
  · intro h
    unfold idWrites at h
    cases hf : S.find? (·.id == x) with
    | none => rw [hf] at h; cases h
    | some c =>
      rw [hf] at h
      exact ⟨c, (find_some hf).1, (find_some hf).2, h⟩
  · rintro ⟨c, hc, rfl, hp⟩
    rw [idWrites_of_mem hids hc]; exact hp

theorem cnt_eq_zero {S : List (Change R)} {N : List ChangeId} {p : Path} :
    cnt S N p = 0 ↔ ∀ x ∈ N, p ∉ idWrites S x := by
  induction N with
  | nil => simp
  | cons x N ih =>
    rw [cnt_cons, Nat.add_eq_zero_iff, ih, List.forall_mem_cons, List.count_eq_zero]

/-- Counting decides staleness: the landed writes of `p` exceed the past's
iff some landed change outside the past writes `p`. -/
theorem cnt_ne_iff {S : List (Change R)} {M L : List ChangeId} (hM : M.Nodup) (hL : L.Nodup)
    (hsub : ∀ y ∈ L, y ∈ M) (p : Path) :
    cnt S M p ≠ cnt S L p ↔ ∃ x ∈ M, x ∉ L ∧ p ∈ idWrites S x := by
  have hperm : (M.filter (fun x => decide (x ∈ L))).Perm L := by
    apply (List.perm_ext_iff_of_nodup (hM.filter _) hL).2
    intro y
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
  have hsplit := cnt_perm (S := S) (List.filter_append_perm (fun x => decide (x ∈ L)) M) p
  rw [cnt_append, cnt_perm hperm] at hsplit
  rw [← hsplit]
  have : cnt S L p + cnt S (M.filter fun x => !decide (x ∈ L)) p ≠ cnt S L p ↔
      cnt S (M.filter fun x => !decide (x ∈ L)) p ≠ 0 := by omega
  rw [this, Ne, cnt_eq_zero]
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    exact h fun x ⟨hx, hn⟩ hp => hne ⟨x, hx, hn, hp⟩
  · rintro ⟨x, hx, hn, hp⟩ h
    exact h x ⟨hx, hn⟩ hp

end RelFacts

section PastOf

variable {is : IState B} {s : State B}

theorem pastOf_spec (H : Rel is s) (I : Inv s) {c : Change R} (hc : c ∈ s.store)
    (hdeps : ∀ d ∈ c.deps, d ∈ s.main) :
    ∃ L, AccOK s.store (is.pastOf c.deps).val L ∧ (∀ y, y ∈ L ↔ InPast s.store c.id y) ∧
      ∃ A : List ChangeId, A.Nodup ∧
        (∀ y, y ∈ A ↔ InPast s.store c.id y ∧ ∀ d ∈ c.deps.head?, y ≠ d ∧ ¬ InPast s.store d y) ∧
        (is.pastOf c.deps).ops ≤ c.deps.length + wsum s.store A := by
  have hids := I.ids
  have hdec := inPast_decomp hids hc
  cases hd : c.deps with
  | nil =>
    refine ⟨[], ⟨List.nodup_nil, fun y => ?_, fun p => ?_, fun y hy => ?_⟩, fun y => ?_,
      [], List.nodup_nil, fun y => ?_, ?_⟩
    · simp [IState.pastOf, TreeSet.not_mem_emptyc]
    · simp [IState.pastOf, TreeMap.getD_emptyc]
    · simp [IState.pastOf, TreeSet.not_mem_emptyc] at hy
    · simp [hdec, hd]
    · simp [hdec, hd]
    · simp [IState.pastOf]
  | cons d ds =>
    rw [hd] at hdeps hdec
    obtain ⟨inf, hinf⟩ := H.cached I d (hdeps d (List.mem_cons_self ..))
    obtain ⟨⟨hpast, L₀, hL₀, hL₀m, hL₀c⟩, -, -⟩ := H.info d inf hinf
    have acc0 : AccOK s.store (inf.past, inf.counts) L₀ := by
      refine ⟨hL₀, hL₀m, hL₀c, ?_⟩
      intro y hy z hz
      show z ∈ inf.past
      rw [hpast] at hy ⊢
      rcases hy with rfl | hy
      · exact .inr hz
      · exact .inr (.trans hy hz)
    have hranks : ∀ d' ∈ ds, ∃ inf', is.info[d']? = some inf' ∧ inf'.rank < is.version := by
      intro d' hd'
      obtain ⟨inf', h'⟩ := H.cached I d' (hdeps d' (List.mem_cons_of_mem _ hd'))
      exact ⟨inf', h', (H.info d' inf' h').2.1⟩
    obtain ⟨A, hA, hAm, hAc⟩ :=
      fold_spec (walk_spec hids H.changes H.ranked is.version) ds _ L₀ acc0 hranks
    have hval : (is.pastOf (d :: ds)).val = (foldC (absorb is.changes is.version) ds
        (inf.past, inf.counts)).val := by
      simp [IState.pastOf, hinf]
    have hops : (is.pastOf (d :: ds)).ops = 1 + (foldC (absorb is.changes is.version) ds
        (inf.past, inf.counts)).ops := by
      simp [IState.pastOf, hinf]
    refine ⟨A ++ L₀, hval ▸ hA, fun y => ?_, A, (List.nodup_append.1 hA.nodup).1, fun y => ?_, ?_⟩
    · rw [List.mem_append, hAm, hL₀m, hpast, hdec]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (⟨hex, -⟩ | h)
        · exact .inr hex
        · exact .inl h
      · rintro (h | hex)
        · exact .inr h
        · by_cases h : y = d ∨ InPast s.store d y
          · exact .inr h
          · exact .inl ⟨hex, h⟩
    · rw [hAm, hpast, hdec]
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', List.mem_cons,
        exists_eq_or_imp, not_or]
      constructor
      · rintro ⟨hex, h₁, h₂⟩; exact ⟨.inr hex, h₁, h₂⟩
      · rintro ⟨h | hex, h₁, h₂⟩
        · exact absurd h (by rw [not_or]; exact ⟨h₁, h₂⟩)
        · exact ⟨hex, h₁, h₂⟩
    · rw [hops, List.length_cons]; omega

theorem stale_eq (H : Rel is s) (I : Inv s) {c : Change R} (hc : c ∈ s.store)
    (hdeps : ∀ d ∈ c.deps, d ∈ s.main) (hn : c.id ∉ s.main) :
    (staleC is.writers (is.pastOf c.deps).val.2 c.reads).val = s.staleB c := by
  obtain ⟨L, hacc, hLm, -⟩ := pastOf_spec H I hc hdeps
  rw [staleC_val]
  apply Bool.eq_iff_iff.2
  rw [I.staleB_iff hc hdeps]
  have hsub : ∀ y ∈ L, y ∈ is.mainRev := by
    intro y hy
    rw [hLm, inPast_decomp I.ids hc] at hy
    obtain ⟨d, hd, rfl | hy⟩ := hy
    · rw [← List.mem_reverse, H.main]; exact hdeps _ hd
    · rw [← List.mem_reverse, H.main]; exact H.main_closed d (hdeps d hd) y hy
  simp only [List.any_eq_true, bne_iff_ne, ne_eq, H.cur.writers, hacc.counts]
  unfold Stale
  constructor
  · rintro ⟨p, hp, hne⟩
    obtain ⟨x, hx, hxL, hpx⟩ := (cnt_ne_iff H.cur.nodup hacc.nodup hsub p).1 hne
    obtain ⟨c', hc', rfl, hw⟩ := (idWrites_landed I.ids).1 hpx
    have hxm : c'.id ∈ s.main := by rw [← H.main, List.mem_reverse]; exact hx
    refine ⟨c', Store.mem_landed.2 ⟨hc', hxm⟩, fun h => hxL ((hLm _).2 h), ?_, p, hp, hw⟩
    intro he; exact hn (he ▸ hxm)
  · rintro ⟨c', hc', hnp, -, p, hp, hw⟩
    obtain ⟨hc's, hc'm⟩ := Store.mem_landed.1 hc'
    refine ⟨p, hp, (cnt_ne_iff H.cur.nodup hacc.nodup hsub p).2 ⟨c'.id, ?_, ?_, ?_⟩⟩
    · rw [← List.mem_reverse, H.main]; exact hc'm
    · rw [hLm]; exact hnp
    · exact (idWrites_landed I.ids).2 ⟨c', hc's, rfl, hw⟩

end PastOf

/-! ## Proofs: simulation lemmas -/


theorem getElem?_insert_nat {β : Type} (t : TreeMap Nat β compare) (k a : Nat) (v : β) :
    (t.insert k v)[a]? = if k = a then some v else t[a]? := by
  simp only [TreeMap.getElem?_insert, Nat.compare_eq_eq]

theorem getElem?_insert_id {β : Type} (t : TreeMap ChangeId β compare) (k a : ChangeId) (v : β) :
    (t.insert k v)[a]? = if k = a then some v else t[a]? := by
  simp only [TreeMap.getElem?_insert, Nat.compare_eq_eq]

theorem entryOK_land {S : List (Change R)} (hids : (S.map (·.id)).Nodup) {mainRev : List ChangeId}
    {mainSet : IdSet} {content : B.σ} {W : Counts} {o : LogOp}
    (E : EntryOK S (⟨o, mainRev, mainSet, content, W⟩ : IEntry B)) {c : Change R} (hc : c ∈ S)
    (hn : c.id ∉ mainRev) (hdeps : ∀ d ∈ c.deps, d ∈ mainRev) (o' : LogOp) (content' : B.σ) :
    EntryOK S (⟨o', c.id :: mainRev, mainSet.insert c.id, content', (IState.bump W c.writes).val⟩ :
      IEntry B) where
  set i := by rw [mem_insert_id, E.set, List.mem_cons]
  writers p := by
    show (IState.bump W c.writes).val.getD p 0 = cnt S (c.id :: mainRev) p
    rw [bump_val, E.writers, cnt_cons, idWrites_of_mem hids hc]; simp only; omega
  nodup := List.nodup_cons.2 ⟨hn, E.nodup⟩
  closed x hx y hy := by
    show y ∈ c.id :: mainRev
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨d, hd, rfl | hy⟩ := (inPast_decomp hids hc y).1 hy
      · exact List.mem_cons_of_mem _ (hdeps _ hd)
      · exact List.mem_cons_of_mem _ (E.closed d (hdeps d hd) y hy)
    · exact List.mem_cons_of_mem _ (E.closed x hx y hy)

theorem inPast_append_iff {S : List (Change R)} {c : Change R} {x : ChangeId}
    (hx : x ∈ S.map (·.id)) (hcl : ∀ y, InPast S x y → y ∈ S.map (·.id))
    (fresh : c.id ∉ S.map (·.id)) (y : ChangeId) : InPast (S ++ [c]) x y ↔ InPast S x y :=
  ⟨State.InPast.of_append hx hcl fresh, State.InPast.mono fun _ h => List.mem_append_left _ h⟩

theorem EntryOK.mk' {S : List (Change R)} {e : IEntry B} (E : EntryOK S e) (e' : IEntry B)
    (h1 : e'.mainRev = e.mainRev) (h2 : e'.mainSet = e.mainSet) (h3 : e'.writers = e.writers) :
    EntryOK S e' where
  set := h1 ▸ h2 ▸ E.set
  writers := h1 ▸ h3 ▸ E.writers
  nodup := h1 ▸ E.nodup
  closed := h1 ▸ E.closed

theorem entryOK_submit {S : List (Change R)} {e : IEntry B} (E : EntryOK S e)
    (hsub : ∀ x ∈ e.mainRev, x ∈ S.map (·.id)) {c : Change R} (fresh : c.id ∉ S.map (·.id)) :
    EntryOK (S ++ [c]) e where
  set := E.set
  writers p := by rw [E.writers, cnt_store_append hsub]
  nodup := E.nodup
  closed x hx y hy := by
    have hcl : ∀ z, InPast S x z → z ∈ S.map (·.id) := fun z hz => hsub z (E.closed x hx z hz)
    exact E.closed x hx y ((inPast_append_iff (hsub x hx) hcl fresh y).1 hy)

/-! ## Statements -/

theorem rel_init : Rel (IState.init : IState B) State.init := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, fun i => ?_, ?_, ?_⟩
  · intro k hk
    have : k = 0 := by simp [State.init] at hk; omega
    subst this
    refine ⟨⟨.init, [], ∅, B.empty, ∅⟩, by simp [IState.init], rfl, rfl, rfl, ?_⟩
    exact ⟨fun i => by simp [TreeSet.not_mem_emptyc], fun p => by simp [TreeMap.getD_emptyc],
      List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩
  · intro k hk
    simp only [IState.init, getElem?_insert_nat]
    rw [if_neg (by simp [State.init] at hk; omega)]
    exact TreeMap.getElem?_emptyc
  · exact ⟨fun i => by simp [IState.init, TreeSet.not_mem_emptyc], fun p => by
      simp [IState.init, TreeMap.getD_emptyc], List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩
  · simp [IState.init, State.init, TreeMap.getElem?_emptyc]
  · intro x inf hx
    simp [IState.init, TreeMap.getElem?_emptyc] at hx
  · intro k hk i hi
    have : k = 0 := by simp [State.init] at hk; omega
    subst this
    simp [State.init] at hi

theorem submit_sim {is : IState B} {s : State B} (H : Rel is s) (I : Inv s) (c : Change R) :
    Match (is.submit c) (s.submit c) := by
  unfold IState.submit IState.submitC State.submit
  have hdup : is.changes.contains c.id = s.store.any (·.id == c.id) := by
    rw [TreeMap.contains_eq_isSome_getElem?, H.changes]
    apply Bool.eq_iff_iff.2
    rw [List.find?_isSome, List.any_eq_true]
  simp only [val_bind, val_op, hdup]
  by_cases hd : s.store.any (·.id == c.id) = true
  · simp only [hd, if_true, val_pure]; exact Match.error _
  have fresh : c.id ∉ s.store.map (·.id) := by simpa using hd
  simp only [hd, Bool.false_eq_true, if_false, val_pure, val_bind, val_op]
  apply Match.ok
  have hids := I.ids
  have hsubk : ∀ k (h : k < s.log.length), ∀ x ∈ s.log[k].main, x ∈ s.store.map (·.id) :=
    fun k h x hx => I.sub _ (List.getElem_mem h) x hx
  have hsubR : ∀ x ∈ is.mainRev, x ∈ s.store.map (·.id) := fun x hx =>
    I.main_sub x (by rw [← H.main, List.mem_reverse]; exact hx)
  have hlen : is.version = s.log.length := H.version
  refine ⟨by simp [H.store], H.main, H.content, by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [List.length_append, List.length_singleton] at hk
    rw [getElem?_insert_nat]
    by_cases hkl : k < s.log.length
    · rw [if_neg (by omega), List.getElem_append_left hkl]
      obtain ⟨e, he, h1, h2, h3, h4⟩ := H.log k hkl
      refine ⟨e, he, h1, h2, h3, entryOK_submit h4 (fun x hx => hsubk k hkl x ?_) fresh⟩
      rw [← h2, List.mem_reverse]; exact hx
    · have hk' : k = s.log.length := by omega
      subst hk'
      rw [if_pos hlen, List.getElem_append_right (Nat.le_refl _)]
      exact ⟨_, rfl, by simp, by simp [H.main], by simp [H.content],
        (entryOK_submit H.cur hsubR fresh).mk' _ rfl rfl rfl⟩
  · intro k hk
    rw [getElem?_insert_nat, if_neg (by simp at hk; omega)]
    exact H.log_none k (by simp at hk; omega)
  · exact entryOK_submit H.cur hsubR fresh
  · intro j
    show (is.changes.insert c.id c)[j]? = (s.store ++ [c]).find? (·.id == j)
    rw [getElem?_insert_id, List.find?_append, H.changes]
    by_cases hj : c.id = j
    · subst hj
      rw [if_pos rfl]
      have : s.store.find? (·.id == c.id) = none := by
        apply List.find?_eq_none.2
        intro x hx hxe
        exact fresh (by simp only [beq_iff_eq] at hxe; exact hxe ▸ List.mem_map_of_mem hx)
      simp [this]
    · rw [if_neg hj]
      have : [c].find? (·.id == j) = none := by simp [hj]
      rw [this, Option.or_none]
  · intro x inf hx
    obtain ⟨⟨hpast, L, hL, hLm, hLc⟩, hlt, cx, hcx, hid, hdx⟩ := H.info x inf hx
    have hxS : x ∈ s.store.map (·.id) := hid ▸ List.mem_map_of_mem hcx
    have hcl := fun y (hy : InPast s.store x y) => inPast_cached hids H.ranked hx hy
    refine ⟨⟨fun y => ?_, L, hL, hLm, fun p => ?_⟩, show inf.rank < is.version + 1 by omega,
      cx, List.mem_append_left _ hcx, hid, hdx⟩
    · show y ∈ inf.past ↔ y = x ∨ InPast (s.store ++ [c]) x y
      rw [inPast_append_iff hxS hcl fresh, hpast]
    · show inf.counts.getD p 0 = cnt (s.store ++ [c]) L p
      rw [hLc, cnt_store_append]
      intro y hy
      rw [hLm, hpast] at hy
      rcases hy with rfl | hy
      · exact hxS
      · exact hcl y hy
  · intro k hk i hi
    rw [List.length_append, List.length_singleton] at hk
    by_cases hkl : k < s.log.length
    · rw [List.getElem_append_left hkl] at hi
      exact H.info_main k hkl i hi
    · have hk' : k = s.log.length := by omega
      subst hk'
      rw [List.getElem_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi
      exact H.cached I i hi

theorem land_sim {g : Gate R} (G : CGate B g) {is : IState B} {s : State B} (H : Rel is s)
    (I : Inv s) (i : ChangeId) (e : Option Nat) :
    Match (is.land G i e) (s.land G.toExec i e) := by
  have hcas := H.casOk e
  unfold IState.land IState.landC State.land
  by_cases hc1 : s.casOk e = false
  · simp [hcas, hc1]; exact Match.error _
  have hc0 : s.casOk e = true := by simpa using hc1
  simp only [hcas, hc0, Bool.not_true, Bool.false_eq_true, if_false, val_bind, val_op, H.changes]
  cases hf : s.store.find? (·.id == i) with
  | none => simp; exact Match.error _
  | some c =>
  obtain ⟨hc, rfl⟩ := find_some hf
  simp only [H.contains_main]
  by_cases hn : c.id ∈ s.main
  · simp [hn]; exact Match.error _
  simp only [hn, decide_false, Bool.false_eq_true, if_false, val_bind, val_op]
  rw [firstMissing_val]
  simp only [H.contains_main]
  cases hm : c.deps.find? (fun d => !decide (d ∈ s.main)) with
  | some d => simp; exact Match.error _
  | none =>
  have hdeps : ∀ d ∈ c.deps, d ∈ s.main := by
    intro d hd
    have := List.find?_eq_none.1 hm d hd
    simpa using this
  have hids := I.ids
  simp only [val_bind, val_op, val_pure, conflictC_val, stale_eq H I hc hdeps hn, H.content]
  have hgc : G.toExec.check s.store s.main s.content (s.main ++ [c.id]) (B.add s.content c) =
      G.check s.content (B.add s.content c) := rfl
  rw [hgc]
  by_cases hg1 : G.check s.content (B.add s.content c) = false
  · simp only [hg1, Bool.not_false, if_true, val_pure]; exact Match.error _
  have hg : G.check s.content (B.add s.content c) = true := by simpa using hg1
  simp only [hg, Bool.not_true, Bool.false_eq_true, if_false, val_bind, val_op, val_pure]
  obtain ⟨L, hacc, hLm, -⟩ := pastOf_spec H I hc hdeps
  generalize hacc' : (is.pastOf c.deps).val = acc at hacc
  have hnR : c.id ∉ is.mainRev := by rw [← List.mem_reverse, H.main]; exact hn
  have hdR : ∀ d ∈ c.deps, d ∈ is.mainRev := fun d hd => by
    rw [← List.mem_reverse, H.main]; exact hdeps d hd
  have hE := entryOK_land (B := B) hids H.cur hc hnR hdR
  have hLsub : ∀ y ∈ L, y ∈ s.main := by
    intro y hy
    rw [hLm, inPast_decomp hids hc] at hy
    obtain ⟨d, hd, rfl | hy⟩ := hy
    · exact hdeps _ hd
    · exact H.main_closed d (hdeps d hd) y hy
  have hconf : (c.writes.any fun p => !B.clean (B.add s.content c) p) =
      State.conflictedB (B.add s.content c) c := rfl
  rw [hconf]
  generalize hfs : State.flags (s.staleB c) (State.conflictedB (B.add s.content c) c) = fs
  generalize hrank : ((is.info[c.id]?).map (·.rank)).getD is.version = rk
  have hrk : rk < is.version + 1 := by
    rw [← hrank]
    cases ho : is.info[c.id]? with
    | none => simp
    | some inf => simp only [Option.map_some, Option.getD_some]; have := (H.info _ _ ho).2.1; omega
  apply Match.ok
  have hlen : is.version = s.log.length := H.version
  refine ⟨H.store, by simp [H.main], rfl, by simp [hlen], ?_, ?_, ?_, H.changes, ?_, ?_⟩
  · -- log
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    rw [getElem?_insert_nat]
    by_cases hkl : k < s.log.length
    · rw [if_neg (by omega), List.getElem_append_left hkl]
      exact H.log k hkl
    · have hk' : k = s.log.length := by omega
      subst hk'
      rw [if_pos hlen, List.getElem_append_right (Nat.le_refl _)]
      refine ⟨_, rfl, by simp, by simp [H.main], by simp, hE _ _⟩
  · intro k hk
    rw [getElem?_insert_nat, if_neg (by simp at hk; omega)]
    exact H.log_none k (by simp at hk; omega)
  · exact hE _ _
  · -- info
    intro x inf hx
    rw [getElem?_insert_id] at hx
    by_cases hxc : c.id = x
    · subst hxc
      rw [if_pos rfl] at hx
      cases hx
      refine ⟨⟨fun y => ?_, ⟨c.id :: L, List.nodup_cons.2 ⟨fun h => hn (hLsub _ h), hacc.nodup⟩,
        fun y => ?_, fun p => ?_⟩⟩, hrk, c, hc, rfl, fun d hd => ?_⟩
      · rw [mem_insert_id, ← hacc.mem, hLm]
      · rw [List.mem_cons, mem_insert_id, hacc.mem]
      · show (IState.bump acc.2 c.writes).val.getD p 0 = cnt s.store (c.id :: L) p
        rw [bump_val, hacc.counts, cnt_cons, idWrites_of_mem hids hc]; omega
      · obtain ⟨infd, hinfd⟩ := H.cached I d (hdeps d hd)
        have hne : c.id ≠ d := fun h => hn (h ▸ hdeps d hd)
        refine ⟨infd, by rw [getElem?_insert_id, if_neg hne]; exact hinfd, ?_⟩
        rw [← hrank]
        cases ho : is.info[c.id]? with
        | none => simp only [Option.map_none, Option.getD_none]; exact (H.info _ _ hinfd).2.1
        | some infc =>
          simp only [Option.map_some, Option.getD_some]
          obtain ⟨cx, hcx, hid, hdx⟩ := (H.info _ _ ho).2.2
          have : cx = c := Store.eq_of_key_eq hids hcx hc hid
          subst this
          obtain ⟨inf', h', hlt⟩ := hdx d hd
          rw [hinfd] at h'; cases h'; exact hlt
    · rw [if_neg hxc] at hx
      obtain ⟨hok, hlt, cx, hcx, hid, hdx⟩ := H.info x inf hx
      refine ⟨hok, show inf.rank < is.version + 1 by omega, cx, hcx, hid, fun d hd => ?_⟩
      obtain ⟨inf', h', hlt'⟩ := hdx d hd
      rw [getElem?_insert_id]
      by_cases hdc : c.id = d
      · subst hdc
        rw [if_pos rfl]
        refine ⟨_, rfl, ?_⟩
        rw [← hrank, h']; simpa using hlt'
      · rw [if_neg hdc]; exact ⟨inf', h', hlt'⟩
  · -- info_main
    intro k hk i hi
    rw [getElem?_insert_id]
    by_cases hic : c.id = i
    · rw [if_pos hic]; exact ⟨_, rfl⟩
    · rw [if_neg hic]
      rw [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < s.log.length
      · rw [List.getElem_append_left hkl] at hi
        exact H.info_main k hkl i hi
      · have hk' : k = s.log.length := by omega
        subst hk'
        rw [List.getElem_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem_cons_zero, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | hi
        · exact H.cached I i hi
        · exact absurd hi.symm hic

theorem restore_sim {g : Gate R} (G : CGate B g) {is : IState B} {s : State B} (H : Rel is s)
    (I : Inv s) (k : Nat) (e : Option Nat) :
    Match (is.restore G k e) (s.restore G.toExec k e) := by
  have hcas := H.casOk e
  unfold IState.restore IState.restoreC State.restore
  by_cases hc1 : s.casOk e = false
  · simp [hcas, hc1]; exact Match.error _
  have hc0 : s.casOk e = true := by simpa using hc1
  simp only [hcas, hc0, Bool.not_true, Bool.false_eq_true, if_false, val_bind, val_op]
  by_cases hk1 : s.log.length ≤ k
  · rw [H.log_none k hk1, List.getElem?_eq_none hk1]
    simp; exact Match.error _
  have hk : k < s.log.length := by omega
  obtain ⟨ie, hie, h1, h2, h3, h4⟩ := H.log k hk
  rw [hie, List.getElem?_eq_getElem hk]
  simp only [val_bind, val_op]
  have hgc : G.toExec.check s.store s.main s.content s.log[k].main s.log[k].content =
      G.check is.content ie.content := by rw [H.content, h3]; rfl
  rw [hgc]
  by_cases hg1 : G.check is.content ie.content = false
  · simp only [hg1, Bool.not_false, if_true, val_pure]; exact Match.error _
  have hg : G.check is.content ie.content = true := by simpa using hg1
  simp only [hg, Bool.not_true, Bool.false_eq_true, if_false, val_bind, val_op, val_pure]
  apply Match.ok
  have hlen : is.version = s.log.length := H.version
  refine ⟨H.store, h2, h3, by simp [hlen], ?_, ?_, h4.mk' _ rfl rfl rfl, H.changes, ?_, ?_⟩
  · intro k' hk'
    rw [List.length_append, List.length_singleton] at hk'
    rw [getElem?_insert_nat]
    by_cases hkl : k' < s.log.length
    · rw [if_neg (by omega), List.getElem_append_left hkl]
      exact H.log k' hkl
    · have : k' = s.log.length := by omega
      subst this
      rw [if_pos hlen, List.getElem_append_right (Nat.le_refl _)]
      exact ⟨_, rfl, by simp, by simp [h2], by simp [h3], h4.mk' _ rfl rfl rfl⟩
  · intro k' hk'
    rw [getElem?_insert_nat, if_neg (by simp at hk'; omega)]
    exact H.log_none k' (by simp at hk'; omega)
  · intro x inf hx
    obtain ⟨h₁, h₂, h₃⟩ := H.info x inf hx
    exact ⟨h₁, show inf.rank < is.version + 1 by omega, h₃⟩
  · intro k' hk' i hi
    rw [List.length_append, List.length_singleton] at hk'
    by_cases hkl : k' < s.log.length
    · rw [List.getElem_append_left hkl] at hi
      exact H.info_main k' hkl i hi
    · have : k' = s.log.length := by omega
      subst this
      rw [List.getElem_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi
      exact H.info_main k hk i hi

theorem undo_sim {g : Gate R} (G : CGate B g) {is : IState B} {s : State B} (H : Rel is s)
    (I : Inv s) (e : Option Nat) :
    Match (is.undo G e) (s.undo G.toExec e) := by
  unfold IState.undo IState.undoC State.undo
  rw [H.version]
  by_cases h : s.log.length < 2
  · simp only [h, if_true, val_pure]; exact Match.error _
  · simp only [h, if_false]
    exact restore_sim G H I _ e

inductive IStep {g : Gate R} (G : CGate B g) : IState B → IState B → Prop
  | submit {s s'} (c : Change R) : s.submit c = .ok s' → IStep G s s'
  | land {s s'} (i : ChangeId) (e : Option Nat) : s.land G i e = .ok s' → IStep G s s'
  | restore {s s'} (k : Nat) (e : Option Nat) : s.restore G k e = .ok s' → IStep G s s'
  | undo {s s'} (e : Option Nat) : s.undo G e = .ok s' → IStep G s s'

inductive IExec {g : Gate R} (G : CGate B g) : IState B → IState B → Prop
  | refl (s) : IExec G s s
  | step {a b c} : IStep G a b → IExec G b c → IExec G a c

/-- Every indexed run is a run of the list engine, and so of the spec. -/
theorem iexec_refines {g : Gate R} (G : CGate B g) {is is' : IState B} {s : State B}
    (H : Rel is s) (I : Inv s) (run : IExec G is is') :
    ∃ s', Exec G.toExec s s' ∧ Rel is' s' ∧ Inv s' ∧ LRun g s.abs s'.abs := by
  induction run generalizing s with
  | refl => exact ⟨s, .refl _, H, I, .refl _⟩
  | @step a b c st _ ih =>
    have key : ∃ s₁, EStep G.toExec s s₁ ∧ Rel b s₁ := by
      cases st with
      | submit c h =>
        have m := submit_sim H I c
        rw [h] at m
        cases hs : s.submit c with
        | error er => rw [hs] at m; cases m
        | ok s₁ => rw [hs] at m; cases m with | ok hr => exact ⟨s₁, .submit c hs, hr⟩
      | land i e h =>
        have m := land_sim G H I i e
        rw [h] at m
        cases hs : s.land G.toExec i e with
        | error er => rw [hs] at m; cases m
        | ok s₁ => rw [hs] at m; cases m with | ok hr => exact ⟨s₁, .land i e hs, hr⟩
      | restore k e h =>
        have m := restore_sim G H I k e
        rw [h] at m
        cases hs : s.restore G.toExec k e with
        | error er => rw [hs] at m; cases m
        | ok s₁ => rw [hs] at m; cases m with | ok hr => exact ⟨s₁, .restore k e hs, hr⟩
      | undo e h =>
        have m := undo_sim G H I e
        rw [h] at m
        cases hs : s.undo G.toExec e with
        | error er => rw [hs] at m; cases m
        | ok s₁ => rw [hs] at m; cases m with | ok hr => exact ⟨s₁, .undo e hs, hr⟩
    obtain ⟨s₁, st₁, H₁⟩ := key
    have ⟨l₁, I₁⟩ := st₁.refines I
    obtain ⟨s', ex, H', I', l'⟩ := ih H₁ I₁
    exact ⟨s', .step st₁ ex, H', I', .step l₁ l'⟩

/-- G2: a landing costs the change plus the merge, never the history. -/
theorem land_cost {g : Gate R} (G : CGate B g) {is : IState B} {s : State B} (H : Rel is s)
    (I : Inv s) {c : Change R} (hc : c ∈ s.store) (e : Option Nat)
    (M : List ChangeId) (hM : M.Nodup)
    (hMm : ∀ x, x ∈ M ↔ InPast s.store c.id x ∧ ∀ d ∈ c.deps.head?, x ≠ d ∧ ¬ InPast s.store d x) :
    (is.landC G c.id e).ops ≤
      9 * (1 + c.deps.length + c.reads.length + c.writes.length + absorbSize s.store M) := by
  unfold IState.landC
  by_cases hc1 : IState.casOk is.version e = false
  · simp [hc1]
  have hc0 : IState.casOk is.version e = true := by simpa using hc1
  have hfind : is.changes[c.id]? = some c := by rw [H.changes]; exact State.find_id I.ids hc
  simp only [hc0, Bool.not_true, Bool.false_eq_true, if_false, ops_bind, ops_op, val_bind, val_op,
    hfind]
  by_cases hn : is.mainSet.contains c.id = true
  · simp only [hn, if_true, ops_pure]; omega
  simp only [hn, Bool.false_eq_true, if_false, ops_bind, val_bind]
  have hfm := firstMissing_ops is.mainSet c.deps
  cases hm : (IState.firstMissing is.mainSet c.deps).val with
  | some d => simp only [ops_pure]; omega
  | none =>
  have hdeps : ∀ d ∈ c.deps, d ∈ s.main := by
    intro d hd
    rw [firstMissing_val] at hm
    have := List.find?_eq_none.1 hm d hd
    rw [H.contains_main] at this
    simpa using this
  obtain ⟨L, -, -, A, hA, hAm, hops⟩ := pastOf_spec H I hc hdeps
  have hperm : A.Perm M := (List.perm_ext_iff_of_nodup hA hM).2 fun y => by rw [hAm, hMm]
  have hw := wsum_le_absorbSize (S := s.store) hperm
  have hst := staleC_ops is.writers (is.pastOf c.deps).val.2 c.reads
  have hkf := conflictC_ops (B.add is.content c) c.writes
  simp only [ops_bind, ops_op, val_bind, val_op]
  by_cases hg : G.check is.content (B.add is.content c) = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, if_false, ops_bind, ops_op, val_bind, val_op,
      ops_pure, bump_ops]
    omega
  · simp only [hg, Bool.not_false, if_true, ops_pure]
    omega

/-- G2 for a change with at most one dependency (a stack): no history term. -/
theorem land_cost_single {g : Gate R} (G : CGate B g) {is : IState B} {s : State B}
    (H : Rel is s) (I : Inv s) {c : Change R} (hc : c ∈ s.store) (e : Option Nat)
    (h1 : c.deps.length ≤ 1) :
    (is.landC G c.id e).ops ≤ 9 * (1 + c.deps.length + c.reads.length + c.writes.length) := by
  have hM : ∀ x, x ∈ ([] : List ChangeId) ↔ InPast s.store c.id x ∧
      ∀ d ∈ c.deps.head?, x ≠ d ∧ ¬ InPast s.store d x := by
    intro x
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hx
    rw [inPast_decomp I.ids hc] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    cases hds : c.deps with
    | nil => rw [hds] at hd; cases hd
    | cons d₀ ds =>
      have : ds = [] := by
        rw [hds, List.length_cons] at h1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rw [hds, List.mem_singleton] at hd
      subst hd
      intro h
      have h' := h d (by simp)
      rcases hxd with rfl | hxd
      · exact h'.1 rfl
      · exact h'.2 hxd
  have key := land_cost G H I hc e [] List.nodup_nil hM
  simpa [absorbSize] using key

/-- A landing of an unknown id costs one lookup. -/
theorem land_cost_missing {g : Gate R} (G : CGate B g) {is : IState B} {s : State B}
    (H : Rel is s) {i : ChangeId} (hi : i ∉ s.store.map (·.id)) (e : Option Nat) :
    (is.landC G i e).ops ≤ 1 := by
  unfold IState.landC
  by_cases hc1 : IState.casOk is.version e = false
  · simp [hc1]
  have hc0 : IState.casOk is.version e = true := by simpa using hc1
  have hnone : is.changes[i]? = none := by
    rw [H.changes]
    apply List.find?_eq_none.2
    intro x hx hxe
    simp only [beq_iff_eq] at hxe
    exact hi (hxe ▸ List.mem_map_of_mem hx)
  simp [hc0, hnone]

theorem submit_cost (is : IState B) (c : Change R) : (is.submitC c).ops ≤ 3 := by
  unfold IState.submitC
  by_cases h : is.changes.contains c.id = true
  · simp [h]
  · simp [h]

theorem restore_cost {g : Gate R} (G : CGate B g) (is : IState B) (k : Nat) (e : Option Nat) :
    (is.restoreC G k e).ops ≤ 3 := by
  unfold IState.restoreC
  by_cases hc1 : IState.casOk is.version e = false
  · simp [hc1]
  have hc0 : IState.casOk is.version e = true := by simpa using hc1
  simp only [hc0, Bool.not_true, Bool.false_eq_true, if_false, ops_bind, ops_op, val_bind, val_op]
  cases hk : is.log[k]? with
  | none => simp
  | some en =>
    by_cases hg : G.check is.content en.content = true
    · simp [hg]
    · simp [hg]

theorem undo_cost {g : Gate R} (G : CGate B g) (is : IState B) (e : Option Nat) :
    (is.undoC G e).ops ≤ 3 := by
  unfold IState.undoC
  by_cases h : is.version < 2
  · simp [h]
  · simp only [h, if_false]; exact restore_cost G is _ e

end Mochi.Impl.Indexed
