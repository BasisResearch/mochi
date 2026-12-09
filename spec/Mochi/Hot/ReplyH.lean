import Mochi.Hot.PastCk
import Mochi.Hot.Dedup
import Mochi.Impl.Agent.Cli

/-!
# C27 E4b: the reply's reach-based pieces without the quadratic scans

`spanTab` and `declWitnesses` ask `reachB (depPairs S) c.id d.id` once per
change `d`, each recomputing `c`'s past, and `declWitnesses` tests `d.id ∈ M`
against the list `M`. `spanTabH`/`declWitnessesH` take `c`'s past as a function
`P` (from the set computed once: `pastQ`, `inPastQ`) and membership in `M` as `inM` (a hash set), and
are equal to the originals when those agree (`spanTabH_eq`, `declWitnessesH_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

def spanTabH (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    let past := (S.filter fun d => d.id == c.id || P d.id).map fun d => groupEdits d.edits
    (liveFiles tops t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (past.flatMap fun g => lopsIn g (fileKey f)))

theorem spanTabH_eq (st : FState) (S : List (Change R)) (c : Change R) :
    spanTabH st S c (reachB (depPairs S) c.id) = spanTab st S c := rfl

def declWitnessesH (S : List (Change R)) (inM : ChangeId → Bool) (c : Change R) (P : ChangeId → Bool)
    (rs : List (Nat × String)) : List (ChangeId × List String) :=
  (S.filter fun c' => inM c'.id && c'.id != c.id && !P c'.id).filterMap fun c' =>
    let t := touched c'
    match (rs.filter fun (x, _) => x ∈ t).map (·.2) |>.eraseDups with
    | [] => none
    | ds => some (c'.id, ds)

theorem declWitnessesH_eq (S : List (Change R)) (M : List ChangeId) (inM : ChangeId → Bool)
    (hM : ∀ i, inM i = decide (i ∈ M)) (c : Change R) (rs : List (Nat × String)) :
    declWitnessesH S inM c (reachB (depPairs S) c.id) rs = declWitnesses S M c rs := by
  have : inM = fun i => decide (i ∈ M) := funext hM
  subst this; rfl

/-- Membership in `main` without `c`, from the hash set. -/
def inMainBut (st : FState) (c : ChangeId) (i : ChangeId) : Bool := st.mainSet.contains i && i != c

theorem inMainBut_eq {st : FState} (I : st.Inv) (c i : ChangeId) :
    inMainBut st c i = decide (i ∈ (mainOf st).filter (· != c)) := by
  unfold inMainBut
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, List.mem_filter, decide_eq_true_eq]
  rw [I.mainSet]; rfl

end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- **The declaration-level witnesses are nonempty exactly when the landing is
declaration-stale**, so `!dwit.isEmpty` is `declFlags`' stale bit (`declFlags_ok`)
with no replay of the footprint store. -/
theorem declWitnesses_ne_nil_iff (S : List (Change R)) (M : List ChangeId) (c : Change R)
    (rs : List (Nat × String)) :
    declWitnesses S M c rs ≠ [] ↔ DeclStale S M c (rs.map (·.1)) := by
  unfold declWitnesses DeclStale
  rw [Ne, List.filterMap_eq_nil_iff]
  simp only [Classical.not_forall, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨c', ⟨hcS, ⟨hM, hne⟩, hr⟩, hsome⟩
    refine ⟨c', ?_, ?_, hne, ?_⟩
    · simp [Repo.landed, hcS, hM]
    · intro hp
      have := (reachB_iff _ _ _).2 ((inPast_iff_path S c.id c'.id).1 hp)
      rw [hr] at this; cases this
    · apply Classical.byContradiction
      intro hno
      apply hsome
      have : (rs.filter fun (x, _) => x ∈ touched c') = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp hx
        exact hno ⟨p.1, List.mem_map_of_mem hp, by simpa using hx⟩
      simp [this]
  · rintro ⟨c', hl, hnp, hne, x, hx, ht⟩
    have hl' : c' ∈ S ∧ c'.id ∈ M := by simpa [Repo.landed] using hl
    refine ⟨c', ⟨hl'.1, ⟨hl'.2, hne⟩, ?_⟩, ?_⟩
    · cases h : reachB (depPairs S) c.id c'.id
      · rfl
      · exact absurd ((inPast_iff_path S c.id c'.id).2 ((reachB_iff _ _ _).1 h)) hnp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hne' : ((rs.filter fun (x, _) => x ∈ touched c').map (·.2)) ≠ [] := by
        simp only [ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro hall
        exact hall p hp (by simpa using ht)
      intro hnone
      split at hnone
      · next heq =>
        apply hne'
        generalize ((rs.filter fun (x, _) => x ∈ touched c').map (·.2)) = l at heq
        cases l with
        | nil => rfl
        | cons a l => rw [List.eraseDups_cons] at heq; cases heq
      · cases hnone

end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- `settles` with the cheap test first: `reachB` only for changes that remove
or resolve `f`. -/
def settlesH (src : Mochi.Forge.Repo.Src) (f : Nat) (c r : Change R) : Bool :=
  (removesB r f || (resolvedIds r).contains s!"F{f}") && reachB (depPairs src.store) r.id c.id

def droppedByH (src : Mochi.Forge.Repo.Src) (f : Nat) : List ChangeId :=
  (src.landed.filter fun c => decide (fileKey f ∈ c.writes) && !src.landed.any (settlesH src f c)).map (·.id)

def droppedH (src : Mochi.Forge.Repo.Src) : List (Nat × List ChangeId) :=
  (writtenInodes src).filterMap fun f =>
    if gone src f then match droppedByH src f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem settlesH_eq (src : Mochi.Forge.Repo.Src) (f : Nat) : settlesH src f = settles src f := by
  funext c r; unfold settlesH settles; exact Bool.and_comm _ _

theorem droppedH_eq (src : Mochi.Forge.Repo.Src) : droppedH src = Mochi.Impl.Agent.dropped src := by
  unfold droppedH droppedByH
  simp only [settlesH_eq]
  rfl

end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-- A landing's own inodes: those it writes or removes. -/
def ownInode (c : Change R) (f : Nat) : Bool := decide (fileKey f ∈ c.writes) || removesB c f

/-- `droppedH` on the written inodes that pass `q` only (listed once each by a hash
set, `writtenInodesH_eq`). -/
def droppedOn (src : Mochi.Forge.Repo.Src) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  ((writtenInodesH src).filter q).filterMap fun f =>
    if gone src f then match droppedByH src f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem filter_filterMap_restrict {α β : Type} (g : α → Option β) (P : β → Bool) (q : α → Bool) :
    ∀ L : List α, (∀ a ∈ L, ∀ b, g a = some b → P b = true → q a = true) →
      ((L.filter q).filterMap g).filter P = (L.filterMap g).filter P
  | [], _ => rfl
  | a :: L, h => by
    have ih := filter_filterMap_restrict g P q L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hq : q a = true
    · simp only [List.filter_cons, hq, ↓reduceIte, List.filterMap_cons]
      cases g a <;> simp [List.filter_cons, ih]
    · have hqf : q a = false := by simpa using hq
      simp only [List.filter_cons, hqf, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
      cases hg : g a with
      | none => simpa using ih
      | some b =>
        have hP : P b = false := by
          cases hb : P b
          · rfl
          · exact absurd (h a (List.mem_cons_self) b hg hb) (by simp [hqf])
        simp [List.filter_cons, hP, ih]

/-- **The dropped edits a landing reports depend only on its own inodes**,
provided every change listed as dropping `f` under `c`'s id writes `f` as `c`
does (true when ids are unique: `lost_on_twin`). -/
theorem lost_on (src : Mochi.Forge.Repo.Src) (c : Change R)
    (hw : ∀ f, (droppedByH src f).contains c.id = true → fileKey f ∈ c.writes) :
    (droppedOn src (ownInode c)).filter (fun (f, cs) => removesB c f || cs.contains c.id) =
      (droppedH src).filter (fun (f, cs) => removesB c f || cs.contains c.id) := by
  unfold droppedOn droppedH
  rw [writtenInodesH_eq]
  apply filter_filterMap_restrict
  intro f _ b hg hP
  unfold ownInode
  split at hg
  · split at hg
    · cases hg
    · next cs hcs =>
      cases hg
      simp only [Bool.or_eq_true] at hP
      rcases hP with h | h
      · simp [h]
      · simp [hw f h]
  · cases hg

end Mochi.Impl.Agent
