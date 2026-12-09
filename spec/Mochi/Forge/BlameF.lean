import Mochi.Forge.LogF

/-!
# Blame from the file's own writers (C27-R)

`Repo.blame` names, for each line of a file, the first landed change that inserted it
(`owner`). The fast path so far (`Fast.ownerIx`) indexed every line every landed change ever
inserted, in every file, on every request: on the Cove import 5 s a blame.

Only a change that wrote the file's key can have inserted a line there (`writes_of_lopsAt`).
`blameF st f` indexes just those changes: the landed compact objects with an edit at the
key, expanded thin. `owner_writers`: the first of them inserting a line is the first landed
change inserting it, so `blameF_eq`: `blameF st f = blame (Thin.srcOfT st) f`.

`conflictsF` answers the conflicts without the store or the range of inodes (`conflictsF_eq`).

`serveB` is `LogF.serveR` with this blame and these conflicts (`serveB_eq`: it prints what `Fast.serveSt` prints).
-/

namespace Mochi.Forge.BlameF

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Repo Mochi.Forge.Wire
  Mochi.Forge.Api Mochi.Forge.Fast Mochi.Forge.LogF

/-- The landed changes that wrote key `p`, in store order, expanded thin. -/
def landedWriters (st : FState) (p : Path) : List (Change R) :=
  let mainS := Std.HashSet.ofList st.main.toList
  ((objsOf st).filter fun o => mainS.contains o.id && o.edits.any fun e => cpath e == p).map
    Thin.expandT

/-- `Repo.blame` of file inode `f` from its writers' owner index. -/
def blameF (st : FState) (f : Nat) : Option (List Hunk) :=
  blameIx (srcH st) ((landedWriters st (fileKey f)).foldl addOwner ∅) f

/-! ## Proofs -/

theorem find?_filter_of_imp {α : Type} (q r : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, q a = true → r a = true) → (l.filter r).find? q = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ih := find?_filter_of_imp q r l fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hq : q a = true
    · have hr := h a (List.mem_cons_self ..) hq
      simp [hr, hq]
    · by_cases hr : r a = true
      · simp [hr, hq, ih]
      · simp [hr, hq, ih]

theorem writes_of_insertsB {c : Change R} {p : Path} {x : Nat} (h : insertsB c p x = true) :
    p ∈ c.writes := by
  unfold insertsB at h
  obtain ⟨o, ho, -⟩ := List.any_eq_true.1 h
  exact writes_of_lopsAt ho

theorem writes_expandT (o : CObj) : (Thin.expandT o).writes = o.edits.map cpath := by
  simp only [Change.writes, Thin.expandT, List.map_map]
  congr 1; funext e; exact thinEdit_path e

theorem landedWriters_eq (st : FState) (p : Path) :
    landedWriters st p = (Thin.srcOfT st).landed.filter fun c => c.writes.contains p := by
  unfold landedWriters Src.landed
  rw [show (Thin.srcOfT st).store = (objsOf st).map Thin.expandT from storeOfT_objs st,
    show (Thin.srcOfT st).main = st.main.toList from rfl, List.filter_filter, List.filter_map]
  simp only []
  congr 1
  apply List.filter_congr
  intro o _
  simp only [Function.comp, contains_ofList_iff, writes_expandT, List.contains_map]
  simp only [Thin.expandT, Bool.and_comm, List.any_eq, beq_iff_eq]
  have he : (∃ x, x ∈ o.edits ∧ cpath x = p) ↔ (∃ x, x ∈ o.edits ∧ p = cpath x) :=
    ⟨fun ⟨x, h1, h2⟩ => ⟨x, h1, h2.symm⟩, fun ⟨x, h1, h2⟩ => ⟨x, h1, h2.symm⟩⟩
  simp [he]

/-- **The first writer inserting a line is its owner.** -/
theorem owner_writers (st : FState) (p : Path) (x : Nat) :
    ((landedWriters st p).foldl addOwner ∅)[(p, x)]? = owner (Thin.srcOfT st) p x := by
  rw [fold_get, landedWriters_eq]
  unfold owner
  have hk : (fun c => decide ((p, x) ∈ insKeys c)) = fun c => insertsB c p x := by
    funext c; rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_insKeys]
  rw [hk]
  apply find?_filter_of_imp
  intro c _ h
  exact List.contains_iff_mem.2 (writes_of_insertsB h)

theorem blameF_eq (st : FState) (f : Nat) : blameF st f = blame (Thin.srcOfT st) f := by
  unfold blameF blameIx blame
  simp only [owner_writers]
  rfl

/-! ## Conflicts without the store -/

/-- The largest id an edit uses, folded into `m` (`BuiltBase.editIds`). -/
def editMax (m : Nat) (e : CEdit) : Nat := (BuiltBase.editIds (Thin.thinEdit e)).foldl max m

/-- `BuiltBase.nidOf` of the store from the compact objects, with no list of every id. -/
def nidC (st : FState) : Nat := (objsOf st).foldl (fun m o => o.edits.foldl editMax m) 0 + 1

theorem nidC_eq (st : FState) : nidC st = BuiltBase.nidOf (Thin.srcOfT st).store := by
  rw [show (Thin.srcOfT st).store = (objsOf st).map Thin.expandT from storeOfT_objs st]
  unfold nidC BuiltBase.nidOf editMax
  rw [List.flatMap_map, List.foldl_flatMap]
  congr 1
  congr 1; funext m o
  simp only [Thin.expandT, List.flatMap_map, List.foldl_flatMap]

/-- `(List.range n).filter p ++ acc`, without the range (`rangeFilter_eq`). -/
def rangeFilter (p : Nat → Bool) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => rangeFilter p k (if p k then k :: acc else acc)

theorem rangeFilter_eq (p : Nat → Bool) : ∀ (n : Nat) (acc : List Nat),
    rangeFilter p n acc = (List.range n).filter p ++ acc
  | 0, acc => rfl
  | k + 1, acc => by
    rw [rangeFilter, rangeFilter_eq p k, List.range_succ, List.filter_append]
    by_cases h : p k = true <;> simp [h]

/-- `Repo.conflicts` of the thin source: a live inode is tested before its lines are flattened,
and neither the store nor the range of inodes is built (`conflictsF_eq`). -/
def conflictsF (st : FState) : List Nat :=
  let src := srcH st
  match files src with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    rangeFilter (fun f => live.contains f && (src.doc f).isNone) (nidC st) []
  | none => rangeFilter (fun f => (src.doc f).isNone) (nidC st) []

theorem conflictsF_eq (st : FState) : conflictsF st = conflicts (Thin.srcOfT st) := by
  unfold conflictsF conflicts conflictedInodes
  change (match files (Thin.srcOfT st) with
    | some fs => rangeFilter (fun f => (Std.HashSet.ofList (fs.map fun x : Tree.Inode × List String => x.1)).contains f &&
        ((Thin.srcOfT st).doc f).isNone) (nidC st) []
    | none => rangeFilter (fun f => ((Thin.srcOfT st).doc f).isNone) (nidC st) []) = _
  rw [nidC_eq]
  cases files (Thin.srcOfT st) with
  | none => simp only [rangeFilter_eq, List.append_nil]
  | some fs =>
    simp only [rangeFilter_eq, List.append_nil, List.filter_filter]
    apply List.filter_congr
    intro f _
    rw [contains_ofList_iff]
    have : (fs.any fun x => x.1 == f) = decide (f ∈ fs.map (·.1)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true, List.mem_map]
      simp only [beq_iff_eq]
    rw [this, Bool.and_comm]

/-! ## Serving -/

/-- `LogF.serveR` with blame from the file's writers. -/
def serveB (q : Query) (st : FState) : List Cli.Action :=
  match q with
  | .conflicts =>
    let src := srcH st
    let a : Answer := .conflicts ((conflictsF st).map fun f => (f, pathOf src f))
    [say (encode a ++ "\n")]
  | .blame q =>
    let src := srcH st
    [say (encode (match resolve src q with
      | none => .noFile q
      | some f => .blame q f ((blameF st f).map (·.map (hunkOut src.text)))) ++ "\n")]
  | q => serveR q st

/-- **`serveB` prints what `Fast.serveSt` prints.** -/
theorem serveB_eq (q : Query) (st : FState) : serveB q st = Fast.serveSt q st := by
  cases q
  case conflicts =>
    rw [Fast.serveSt_eq, ← Thin.answer_srcOfT]
    simp only [serveB, answer, conflictsF_eq]
    rfl
  case blame q =>
    rw [Fast.serveSt_eq, ← Thin.answer_srcOfT]
    simp only [serveB, answer, blameF_eq]
    rfl
  all_goals (simp only [serveB]; exact serveR_eq _ st)

end Mochi.Forge.BlameF
