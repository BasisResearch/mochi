import Mochi.Impl.Cli
import Mochi.Impl.Proof.BuiltSnap
import Mochi.Impl.Proof.HistMerge

/-!
# Facts about stores used by the `Built` invariant

`nidOf`: `State.nextId` as a function of the store, with the bounds it gives
on every op of every stored change. Membership of ops in merged, landed and
head snapshots at a line key, and the ops of a merge of op lists with
distinct ids.
-/

namespace Mochi.Impl.BuiltBase

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-! ## `nextId` -/

def editIds (e : Edit repoRegistry) : List Nat :=
  match e with
  | ⟨[], o⟩ => [o.id, Tree.Op.inode o] ++ (match Tree.Op.effect o with
      | some (.inode d, _) => [d]
      | _ => [])
  | ⟨_ :: _, o⟩ => [Lines.Op.id o]

def nidOf (S : List (Change repoRegistry)) : Nat :=
  (S.flatMap fun c => c.edits.flatMap editIds).foldl max 0 + 1

theorem nextId_eq (st : State) : st.nextId = nidOf st.store.repo.store := rfl

theorem lt_nidOf {S : List (Change repoRegistry)} {c : Change repoRegistry} (hc : c ∈ S)
    {e : Edit repoRegistry} (he : e ∈ c.edits) {x : Nat} (hx : x ∈ editIds e) : x < nidOf S := by
  have := (foldl_max_le (S.flatMap fun c => c.edits.flatMap editIds) 0).2 x
    (List.mem_flatMap.2 ⟨c, hc, List.mem_flatMap.2 ⟨e, he, hx⟩⟩)
  unfold nidOf; omega

theorem nidOf_mono (S : List (Change repoRegistry)) (c : Change repoRegistry) :
    nidOf S ≤ nidOf (S ++ [c]) := by
  unfold nidOf
  rw [List.flatMap_append, List.foldl_append]
  have := (foldl_max_le ((([c] : List (Change repoRegistry)).flatMap fun c => c.edits.flatMap editIds))
    ((S.flatMap fun c => c.edits.flatMap editIds).foldl max 0)).1
  omega

theorem mem_opsAt_edit {c : Change repoRegistry} {p : Path} {o : (repoRegistry.kindOf p).Op}
    (h : o ∈ c.opsAt p) : ∃ op, (⟨p, op⟩ : Edit repoRegistry) ∈ c.edits ∧ o = op := by
  simp only [Change.opsAt, List.mem_filterMap] at h
  obtain ⟨e, he, hx⟩ := h
  obtain ⟨q, op⟩ := e
  by_cases hp : q = p
  · subst hp
    simp only [dite_true, Option.some.injEq] at hx
    exact ⟨op, he, hx.symm⟩
  · simp [hp] at hx

theorem lines_lt {S : List (Change repoRegistry)} {c : Change repoRegistry} (hc : c ∈ S) {p : Path}
    {o : Lines.Op} (ho : o ∈ lopsAt c p) : o.id < nidOf S := by
  cases p with
  | nil => exact absurd ho List.not_mem_nil
  | cons k ks =>
    obtain ⟨op, he, rfl⟩ := mem_opsAt_edit (p := k :: ks) ho
    exact lt_nidOf hc he (by simp [editIds])

theorem tree_lt {S : List (Change repoRegistry)} {c : Change repoRegistry} (hc : c ∈ S)
    {o : Tree.Op} (ho : o ∈ topsAt c) :
    o.id < nidOf S ∧ o.inode < nidOf S ∧ ∀ d n, o.effect = some (.inode d, n) → d < nidOf S := by
  obtain ⟨op, he, rfl⟩ := mem_opsAt_edit (p := []) ho
  refine ⟨lt_nidOf hc he (by simp [editIds]), lt_nidOf hc he (by simp [editIds]), fun d n hd => ?_⟩
  exact lt_nidOf hc he (by simp [editIds, hd])

/-! ## Lists of ops -/

theorem lapply_ops_filter : ∀ (l : List Lines.Op) (s : LSnap), l.Nodup →
    (LSnap.apply l s).ops = s.ops ++ l.filter (· ∉ s.ops)
  | [], s, _ => by simp [LSnap.apply]
  | o :: l, s, hn => by
    rw [List.nodup_cons] at hn
    show (LSnap.apply l (if s.ops.contains o then s else LSnap.step o s)).ops = _
    by_cases ho : o ∈ s.ops
    · rw [ite_eq_left (List.contains_iff_mem.2 ho), lapply_ops_filter l s hn.2,
        List.filter_cons, ite_eq_right (by simpa using ho)]
    · rw [ite_eq_right (by rw [List.contains_iff_mem]; exact ho), lapply_ops_filter l _ hn.2,
        EStore.step_ops, List.filter_cons, ite_eq_left (by simpa using ho)]
      have hf : l.filter (· ∉ s.ops ++ [o]) = l.filter (· ∉ s.ops) := List.filter_congr fun x hx => by
        have : x ≠ o := fun e => hn.1 (e ▸ hx)
        simp [this]
      rw [hf]; simp

theorem nodup_of_ids {l : List Lines.Op} (h : (l.map (·.id)).Nodup) : l.Nodup :=
  SnapList.nodup_of_map h

theorem filter_fresh {l A : List Lines.Op} (h : ∀ o ∈ l, o.id ∉ A.map (·.id)) :
    l.filter (· ∉ A) = l :=
  List.filter_eq_self.2 fun o ho => by
    have : o ∉ A := fun hm => h o ho (List.mem_map_of_mem hm)
    simpa using this

theorem filter_sub {l A : List Lines.Op} (h : ∀ o ∈ l, o ∈ A) : l.filter (· ∉ A) = [] :=
  List.filter_eq_nil_iff.2 fun o ho => by simpa using h o ho

/-! ## Snapshots at a line key -/

open EStore

theorem mem_mergeSnaps {s : EStore} {k : String} {ks : List String} {o : Lines.Op} :
    ∀ {ds : List ChangeId}, o ∈ (s.mergeSnaps (k :: ks) ds).asLines.ops ↔
      ∃ d ∈ ds, o ∈ (s.snapAt d (k :: ks)).asLines.ops
  | [] => by simp [EStore.mergeSnaps, RC.empty, RC.asLines, LSnap.empty]
  | d :: ds => by
    show o ∈ (LSnap.join (s.snapAt d (k :: ks)).asLines (s.mergeSnaps (k :: ks) ds).asLines).ops ↔ _
    rw [LSnap.join, LSnap.mem_apply_ops, mem_mergeSnaps]
    simp

theorem inv_mergeSnaps {s : EStore} (hi : ∀ i p, (s.snapAt i p).asLines.Inv) (p : Path) :
    ∀ ds : List ChangeId, (s.mergeSnaps p ds).asLines.Inv
  | [] => by cases p <;> exact LSnap.inv_empty
  | d :: ds => by
    cases p with
    | nil => exact LSnap.inv_empty
    | cons k ks => exact LSnap.inv_join _ (hi d _)

/-- The merge of the dependencies' snapshots is a well-formed history. -/
theorem hist_mergeSnaps {s : EStore} {k : String} {ks : List String} :
    ∀ (ds : List ChangeId), (∀ d ∈ ds, Lines.Hist (s.snapAt d (k :: ks)).asLines.ops) →
      (∀ a b : Lines.Op, (∃ d ∈ ds, a ∈ (s.snapAt d (k :: ks)).asLines.ops) →
        (∃ d ∈ ds, b ∈ (s.snapAt d (k :: ks)).asLines.ops) → a.id = b.id → a = b) →
      Lines.Hist (s.mergeSnaps (k :: ks) ds).asLines.ops
  | [], _, _ => Lines.Hist.nil
  | d :: ds, hh, hc => by
    have ih := hist_mergeSnaps ds (fun d' hd' => hh d' (.tail _ hd'))
      (fun a b ha hb => hc a b (by obtain ⟨x, hx, h⟩ := ha; exact ⟨x, .tail _ hx, h⟩)
        (by obtain ⟨x, hx, h⟩ := hb; exact ⟨x, .tail _ hx, h⟩))
    show Lines.Hist (LSnap.join (s.snapAt d (k :: ks)).asLines (s.mergeSnaps (k :: ks) ds).asLines).ops
    rw [LSnap.join, lapply_ops_filter _ _ (nodup_of_ids (Proof.ids_nodup_of_hist ih))]
    refine Proof.hist_union (hh d (.head _)) ih fun a ha b hb e => hc a b ⟨d, .head _, ha⟩ ?_ e
    obtain ⟨x, hx, h⟩ := mem_mergeSnaps.1 hb
    exact ⟨x, .tail _ hx, h⟩

theorem newSnap_lines (s : EStore) (c : Change R) (k : String) (ks : List String) :
    ((s.newSnap c).get (k :: ks)).asLines =
      LSnap.apply (lopsAt c (k :: ks)) (s.mergeSnaps (k :: ks) c.deps).asLines := by
  rw [newSnap_get]
  split
  · rfl
  · next hk =>
    have hw : (k :: ks) ∉ c.writes := fun h' => hk (mem_keys.2 (.inr h'))
    have hl : lopsAt c (k :: ks) = [] := opsAt_nil hw
    rw [hl]
    have : ∀ ds : List ChangeId, (∀ d ∈ ds, d ∈ c.deps) →
        (s.mergeSnaps (k :: ks) ds).asLines = LSnap.empty := by
      intro ds hds
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        show LSnap.join (s.snapAt d (k :: ks)).asLines (s.mergeSnaps (k :: ks) ds).asLines = _
        have : s.snapAt d (k :: ks) = RC.empty (k :: ks) :=
          get_of_not_mem fun h => hk (mem_keys.2 (.inl ⟨d, hds d (.head _), h⟩))
        rw [this, ih fun d' h' => hds d' (.tail _ h')]
        rfl
    rw [this c.deps fun _ h => h]
    rfl

theorem mem_newSnap {s : EStore} {c : Change R} {k : String} {ks : List String} {o : Lines.Op} :
    o ∈ ((s.newSnap c).get (k :: ks)).asLines.ops ↔
      o ∈ (s.mergeSnaps (k :: ks) c.deps).asLines.ops ∨ o ∈ lopsAt c (k :: ks) := by
  rw [newSnap_lines, LSnap.mem_apply_ops]

theorem mem_landC_head {s : EStore} {c : Change R} {k : String} {ks : List String} {o : Lines.Op} :
    o ∈ ((s.landC c).head.get (k :: ks)).asLines.ops ↔
      o ∈ (s.head.get (k :: ks)).asLines.ops ∨ o ∈ ((s.newSnap c).get (k :: ks)).asLines.ops := by
  rw [landC_head_get]
  split
  · show o ∈ (LSnap.join _ _).ops ↔ _
    rw [LSnap.join, LSnap.mem_apply_ops]
  · next h =>
    have h1 : s.head.get (k :: ks) = RC.empty (k :: ks) := get_of_not_mem fun h' => h (.inl h')
    have h2 : (s.newSnap c).get (k :: ks) = RC.empty (k :: ks) := by
      rw [newSnap_get, ite_eq_right fun h' => h (.inr h')]
    rw [h1, h2]
    simp [RC.empty, RC.asLines, LSnap.empty]

theorem landC_head_ops {s : EStore} {c : Change R} {k : String} {ks : List String}
    (hn : ((s.newSnap c).get (k :: ks)).asLines.ops.Nodup) :
    ((s.landC c).head.get (k :: ks)).asLines.ops = (s.head.get (k :: ks)).asLines.ops ++
      ((s.newSnap c).get (k :: ks)).asLines.ops.filter (· ∉ (s.head.get (k :: ks)).asLines.ops) ∨
    ((s.landC c).head.get (k :: ks)).asLines.ops = [] := by
  rw [landC_head_get]
  split
  · left
    show (LSnap.join _ _).ops = _
    rw [LSnap.join, lapply_ops_filter _ _ hn]
  · right; rfl

theorem mem_landC_headT {s : EStore} {c : Change R} {o : Tree.Op}
    (h : o ∈ ((s.landC c).head.get []).asTree.ops) :
    o ∈ (s.head.get []).asTree.ops ∨ o ∈ (s.mergeSnaps [] c.deps).asTree.ops ∨ o ∈ topsAt c := by
  rw [landC_head_get] at h
  split at h
  · rcases (mem_join_inv [] _ _).1 o h with h | h
    · exact .inl h
    · rw [newSnap_get] at h
      split at h
      · rcases TSnap.mem_apply_ops.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · exact absurd h List.not_mem_nil
  · exact absurd h List.not_mem_nil

end Mochi.Impl.BuiltBase
