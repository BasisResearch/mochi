import Mochi.Hot.ReplyH
import Mochi.Hot.Dedup

/-!
# C27-S4: the landing reply's two store-wide passes, without them

On Cove (16,895 changes) two pieces of the landing reply cost 3 s and +260 MB
in a land that needs a handful of changes:

* `droppedOn src q` lists the written inodes (`writtenInodesH`) over
  `src.landed`, which tests `c.id ∈ src.main` by list membership for every
  change (quadratic: 2 s, +143 MB), and only then keeps the landing's own
  files (`q`). `droppedOnF` tests membership in a hash set built once
  (`landedF_eq`) and keeps the own files before removing repeats
  (`eraseDups_filter`): **`droppedOn_eq_F`**.
* `spanTabH` groups the edits of every change in the landing's past before any
  file's span is asked for (1 s, +119 MB). `spanTabF` reads, for a file, only
  the past changes that write it, when its span is asked for: a change's ops at
  a key it does not write are none (`lopsIn_not_writes`): **`spanTabH_eq_F`**.

Both are `@[csimp]`: code compiled with this file in scope runs the fast ones.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

/-! ## The landed changes through a hash set -/

/-- `Src.landed`, membership in `main` tested in a hash set built once. -/
def landedF (src : Mochi.Forge.Repo.Src) : List (Change R) :=
  let ms : Std.HashSet ChangeId := Std.HashSet.ofList src.main
  src.store.filter fun c => ms.contains c.id

theorem landedF_eq (src : Mochi.Forge.Repo.Src) : landedF src = src.landed := by
  unfold landedF Mochi.Forge.Repo.Src.landed
  apply List.filter_congr
  intro c _
  simp [Std.HashSet.contains_ofList]

/-! ## Removing repeats commutes with a filter -/

theorem eraseDups_filter {α} [BEq α] [LawfulBEq α] (q : α → Bool) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.filter q = (l.filter q).eraseDups
  | _, [], _ => by simp [List.eraseDups]
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    have hl : (l.filter (fun b => !b == a)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) (by simpa using h)
    rw [List.eraseDups_cons]
    by_cases hq : q a = true
    · rw [List.filter_cons, if_pos hq, List.filter_cons, if_pos hq, List.eraseDups_cons,
        eraseDups_filter q n _ hl, List.filter_filter, List.filter_filter]
      congr 2
      apply List.filter_congr
      intro x _
      exact Bool.and_comm _ _
    · simp only [Bool.not_eq_true] at hq
      rw [List.filter_cons, hq, List.filter_cons, hq]
      simp only [Bool.false_eq_true, if_false]
      rw [eraseDups_filter q n _ hl, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro x _
      cases hx : q x
      · rfl
      · have : (!x == a) = true := by
          cases e : (x == a)
          · simp
          · rw [eq_of_beq e] at hx; rw [hx] at hq; cases hq
        simp [this]

/-! ## The dropped-file check -/

/-- The written inodes the landing owns (`q`), over `landedF`, kept before
repeats are removed: the list stays the landing's few files (+8 MB on Cove,
against +145 MB for removing repeats from every write first). -/
def writtenInodesF (src : Mochi.Forge.Repo.Src) (q : Nat → Bool) : List Nat :=
  dedupH ((landedF src).flatMap fun c => (c.writes.filterMap keyInode).filter q)

theorem writtenInodesF_eq (src : Mochi.Forge.Repo.Src) (q : Nat → Bool) :
    (writtenInodesH src).filter q = writtenInodesF src q := by
  unfold writtenInodesH writtenInodesF
  rw [dedupH_eq, dedupH_eq, eraseDups_filter q _ _ (Nat.le_refl _), landedF_eq, List.filter_flatMap]

/-- `droppedByH` over `landedF`. -/
def droppedByF (src : Mochi.Forge.Repo.Src) (f : Nat) : List ChangeId :=
  let L := landedF src
  (L.filter fun c => decide (fileKey f ∈ c.writes) && !L.any (settlesH src f c)).map (·.id)

theorem droppedByF_eq (src : Mochi.Forge.Repo.Src) (f : Nat) : droppedByF src f = droppedByH src f := by
  unfold droppedByF droppedByH
  rw [landedF_eq]

/-- `droppedOn` with the hash-set membership and the own files kept first. -/
def droppedOnF (src : Mochi.Forge.Repo.Src) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  (writtenInodesF src q).filterMap fun f =>
    if gone src f then match droppedByF src f with
      | [] => none
      | cs => some (f, cs)
    else none

@[csimp] theorem droppedOn_eq_F : @droppedOn = @droppedOnF := by
  funext src q
  unfold droppedOn droppedOnF
  rw [← writtenInodesF_eq]
  congr 1
  funext f
  rw [droppedByF_eq]
  split
  · generalize droppedByH src f = L
    cases L <;> rfl
  · rfl

/-! ## The spans: each file's from the past changes that write it -/

theorem lopsIn_not_writes (d : Change R) (k : Path) (h : k ∉ d.writes) :
    lopsIn (groupEdits d.edits) k = [] := by
  rw [lopsIn_group]
  unfold lopsAt
  split
  · rfl
  · apply List.eq_nil_iff_forall_not_mem.2
    intro o ho
    exact h (Change.writes_of_opsAt ho)

theorem flatMap_filter_nil {α β} (p : α → Bool) (g : α → List β) :
    ∀ (L : List α), (∀ x ∈ L, p x = false → g x = []) → (L.filter p).flatMap g = L.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_nil p g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, if_true, List.flatMap_cons, ih]
    · simp only [Bool.not_eq_true] at hp
      rw [List.filter_cons, hp]
      simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, h a List.mem_cons_self hp,
        List.nil_append, ih]

/-- `spanTabH` with each file's span read from the past changes that write it,
when it is asked for. -/
def spanTabF (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  let v := st.changeView c.id
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t =>
    (liveFiles tops t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep ((S.filter fun d =>
        (d.id == c.id || P d.id) && decide (fileKey f ∈ d.writes)).flatMap
          fun d => lopsIn (groupEdits d.edits) (fileKey f)))

theorem span_past (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) (k : Path) :
    ((S.filter fun d => d.id == c.id || P d.id).map fun d => groupEdits d.edits).flatMap
        (fun g => lopsIn g k) =
      (S.filter fun d => (d.id == c.id || P d.id) && decide (k ∈ d.writes)).flatMap
        fun d => lopsIn (groupEdits d.edits) k := by
  rw [List.flatMap_map]
  have e : (S.filter fun d => (d.id == c.id || P d.id) && decide (k ∈ d.writes)) =
      (S.filter fun d => d.id == c.id || P d.id).filter fun d => decide (k ∈ d.writes) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  rw [e]
  symm
  apply flatMap_filter_nil
  intro d _ hd
  apply lopsIn_not_writes
  simpa using hd

@[csimp] theorem spanTabH_eq_F : @spanTabH = @spanTabF := by
  funext st S c P
  simp only [spanTabH, spanTabF]
  generalize TreeK.flatten { ops := ((st.changeView c.id).get treePath).treeOps.toList } = o
  cases o
  · rfl
  · simp only [span_past]

end Mochi.Impl.Agent
