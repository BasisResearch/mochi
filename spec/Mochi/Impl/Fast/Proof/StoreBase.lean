import Mochi.Impl.Fast.Proof.StoreDefs

/-!
# Helpers for the fast store's refinement

* expansion: the reference change of a compact change, key by key
  (`editsAt_expand_lines`, `editsAt_expand_tree`);
* `FL.apply`/`FL.join` keep op ids unique and the `has` index faithful;
* `FRC.applyTree` is `TSnap.apply` when ids determine ops;
* sorting permutations of each other gives the same list.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapBuild

/-! ## Lists -/

theorem sortIds_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : sortIds l₁ = sortIds l₂ := by
  unfold sortIds
  apply List.Perm.eq_of_pairwise (le := fun a b => decide (a ≤ b) = true)
  · intro a b _ _ h1 h2; simp at h1 h2; omega
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) _
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
      (fun a b => by simp; omega) _
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

theorem mem_sortIds {l : List Nat} {x : Nat} : x ∈ sortIds l ↔ x ∈ l := List.mem_mergeSort

theorem sortIds_nil : sortIds [] = [] := by simp [sortIds]

/-! ## Expansion, key by key -/

def CEdit.lraw : CEdit → Lines.Raw
  | .line _ _ _ r => r
  | .tree .. => .del 0

def CEdit.traw : CEdit → Tree.Raw
  | .tree _ r => r
  | .line .. => .rm 0

@[simp] theorem CEdit.key_tree (i : Nat) (r : Tree.Raw) : (CEdit.tree i r).key = [] := rfl
@[simp] theorem CEdit.key_line (k : String) (ks : List String) (i : Nat) (r : Lines.Raw) :
    (CEdit.line k ks i r).key = k :: ks := rfl
@[simp] theorem CEdit.id_tree (i : Nat) (r : Tree.Raw) : (CEdit.tree i r).id = i := rfl
@[simp] theorem CEdit.id_line (k : String) (ks : List String) (i : Nat) (r : Lines.Raw) :
    (CEdit.line k ks i r).id = i := rfl
@[simp] theorem CEdit.lraw_line (k : String) (ks : List String) (i : Nat) (r : Lines.Raw) :
    (CEdit.line k ks i r).lraw = r := rfl
@[simp] theorem CEdit.traw_tree (i : Nat) (r : Tree.Raw) : (CEdit.tree i r).traw = r := rfl

/-- The line ops of a run of compact edits at one key, the first with past `pre`.

Still oldest first, unlike `treeExp` below. The same copying is here -- `pre` is the key's
own line ids, so a change touching k lines of a file of L lines holds k copies of L ids --
but a line op's past is also rebuilt from the `Env` registry (`exLine`, `Inv.exId_lineIds`)
rather than only from the change, so turning it round is a wider change than the tree's and
wants its own measurement first. The tree record is what was measured at 2.8 GB. -/
def lineExp : List Nat → List CEdit → List Lines.Op
  | _, [] => []
  | pre, e :: es => ⟨e.id, e.lraw, pre⟩ :: lineExp (pre ++ [e.id]) es

/-- The tree ops of a run of compact edits, the first with past `pre`.

NEWEST FIRST, and that is the whole of why a daemon fits in memory. `past` is reached
only through `Tree.hb a b := b.past.contains a.id` and `ops.filter (o.past.contains ·)`,
so its ORDER carries no meaning -- but it decides whether the ops of one change can share
one list or must each hold a copy. With `pre ++ [e.id]` the common part was the PREFIX,
and lists share suffixes, not prefixes: every one of a store's tree ops held its own copy
of every tree op id in its causal past. Measured on a clone of production (2,118 changes,
13,429 tree ops): reading the head tree record cost 2,188 ms and took a daemon from 556 MB
to 3,315 MB resident, about 90 million cons cells, which is why production's mochid sat at
3.4 GB after one read that needed a head source. Consing instead puts `pre` in the TAIL:
op 0 is `pre` itself, op k is `e_{k-1}.id :: ... :: pre`, so a change of k ops allocates k
cells and shares the rest. -/
def treeExp : List Nat → List CEdit → List Tree.Op
  | _, [] => []
  | pre, e :: es => ⟨e.id, e.traw, pre⟩ :: treeExp (e.id :: pre) es

/-- The compact edits at key `p`. -/
def atKey (es : List CEdit) (p : Path) : List CEdit := es.filter (·.key == p)

theorem atKey_append (a b : List CEdit) (p : Path) : atKey (a ++ b) p = atKey a p ++ atKey b p :=
  List.filter_append _ _

theorem atKey_cons_ne {e : CEdit} {es : List CEdit} {p : Path} (h : e.key ≠ p) :
    atKey (e :: es) p = atKey es p := by
  simp [atKey, h]

theorem atKey_cons_eq {e : CEdit} {es : List CEdit} {p : Path} (h : e.key = p) :
    atKey (e :: es) p = e :: atKey es p := by
  simp [atKey, h]

theorem editsAt_cons_eq (p : Path) (op : (repoRegistry.kindOf p).Op) (es : List (Edit repoRegistry)) :
    editsAt ((⟨p, op⟩ : Edit repoRegistry) :: es) p = op :: editsAt es p := by
  unfold editsAt
  rw [List.filterMap_cons]
  simp

theorem editsAt_cons_line (k : String) (ks : List String) (op : Lines.Op) (es : List (Edit repoRegistry)) :
    (editsAt ((⟨k :: ks, op⟩ : Edit repoRegistry) :: es) (k :: ks) : List Lines.Op) =
      op :: editsAt es (k :: ks) :=
  editsAt_cons_eq (k :: ks) op es

theorem editsAt_cons_tree (op : Tree.Op) (es : List (Edit repoRegistry)) :
    (editsAt ((⟨[], op⟩ : Edit repoRegistry) :: es) [] : List Tree.Op) = op :: editsAt es [] :=
  editsAt_cons_eq [] op es

theorem lineExp_length : ∀ (pre : List Nat) (es : List CEdit), (lineExp pre es).length = es.length
  | _, [] => rfl
  | pre, _ :: es => by simp [lineExp, lineExp_length _ es]

theorem treeExp_length : ∀ (pre : List Nat) (es : List CEdit), (treeExp pre es).length = es.length
  | _, [] => rfl
  | pre, _ :: es => by simp [treeExp, treeExp_length _ es]

theorem lineExp_ids : ∀ (pre : List Nat) (es : List CEdit), (lineExp pre es).map (·.id) = es.map (·.id)
  | _, [] => rfl
  | pre, _ :: es => by simp [lineExp, lineExp_ids _ es]

theorem treeExp_ids : ∀ (pre : List Nat) (es : List CEdit), (treeExp pre es).map (·.id) = es.map (·.id)
  | _, [] => rfl
  | pre, _ :: es => by simp [treeExp, treeExp_ids _ es]

theorem lineExp_get : ∀ (pre : List Nat) (es : List CEdit) (k : Nat) (h : k < es.length),
    (lineExp pre es)[k]'(by rw [lineExp_length]; exact h) =
      ⟨es[k].id, es[k].lraw, pre ++ (es.take k).map (·.id)⟩
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | pre, e :: es, 0, _ => by simp [lineExp]
  | pre, e :: es, k + 1, h => by
    simp only [lineExp, List.getElem_cons_succ, List.take_succ_cons, List.map_cons]
    rw [lineExp_get _ es k (by simpa using h)]
    simp

/-- The k-th op's past: the ids before it, newest first, on the front of `pre`. -/
theorem treeExp_get : ∀ (pre : List Nat) (es : List CEdit) (k : Nat) (h : k < es.length),
    (treeExp pre es)[k]'(by rw [treeExp_length]; exact h) =
      ⟨es[k].id, es[k].traw, ((es.take k).map (·.id)).reverse ++ pre⟩
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | pre, e :: es, 0, _ => by simp [treeExp]
  | pre, e :: es, k + 1, h => by
    simp only [treeExp, List.getElem_cons_succ, List.take_succ_cons, List.map_cons]
    rw [treeExp_get _ es k (by simpa using h)]
    simp

/-- What every reader of `past` actually asks, and it is the same as before: the k-th op's
past holds exactly `pre` and the ids of the edits before it. Order-free, so a proof about
membership need never mention which way round the list is built. -/
theorem treeExp_get_past_mem : ∀ (pre : List Nat) (es : List CEdit) (k : Nat) (h : k < es.length)
    (i : Nat), i ∈ ((treeExp pre es)[k]'(by rw [treeExp_length]; exact h)).past ↔
      i ∈ pre ∨ i ∈ (es.take k).map (·.id) := by
  intro pre es k h i
  rw [treeExp_get pre es k h]
  simp [or_comm]

theorem atKey_nil (p : Path) : atKey [] p = [] := rfl

theorem editsAt_expand_lines (o : CObj) (base : Path → List Nat) (k : String) (ks : List String) :
    ∀ (done es : List CEdit), (editsAt (o.expandEdits base done es) (k :: ks) : List Lines.Op) =
      lineExp (base (k :: ks) ++ (atKey done (k :: ks)).map (·.id)) (atKey es (k :: ks))
  | _, [] => rfl
  | done, e :: es => by
    have ih := editsAt_expand_lines o base k ks (done ++ [e]) es
    cases e with
    | tree i r =>
      have hne : (CEdit.tree i r).key ≠ k :: ks := by simp
      simp only [CObj.expandEdits]
      rw [editsAt_cons_ne _ _ _ (by simp), ih, atKey_append, atKey_cons_ne hne, atKey_cons_ne hne,
        atKey_nil, List.append_nil]
    | line k' ks' i r =>
      simp only [CObj.expandEdits]
      by_cases hk : k' :: ks' = k :: ks
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hk
        have he : (CEdit.line k' ks' i r).key = k' :: ks' := rfl
        rw [editsAt_cons_line, ih, atKey_append, atKey_cons_eq he, atKey_cons_eq he, atKey_nil]
        simp only [lineExp, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        rfl
      · have hne : (CEdit.line k' ks' i r).key ≠ k :: ks := hk
        rw [editsAt_cons_ne _ _ _ hk, ih, atKey_append, atKey_cons_ne hne, atKey_cons_ne hne,
          atKey_nil, List.append_nil]

/-- As `treeExp` now builds a past newest first, the ids already done come in reversed,
in front of the base -- the same ids as before, in the order that lets them be shared. -/
theorem editsAt_expand_tree (o : CObj) (base : Path → List Nat) :
    ∀ (done es : List CEdit), (editsAt (o.expandEdits base done es) [] : List Tree.Op) =
      treeExp (((atKey done []).map (·.id)).reverse ++ base []) (atKey es [])
  | _, [] => rfl
  | done, e :: es => by
    have ih := editsAt_expand_tree o base (done ++ [e]) es
    cases e with
    | tree i r =>
      have he : (CEdit.tree i r).key = [] := rfl
      simp only [CObj.expandEdits]
      rw [editsAt_cons_tree, ih, atKey_append, atKey_cons_eq he, atKey_cons_eq he, atKey_nil]
      simp only [treeExp, List.map_append, List.map_cons, List.map_nil, List.append_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.append_assoc]
      rfl
    | line k' ks' i r =>
      have hne : (CEdit.line k' ks' i r).key ≠ [] := by simp
      simp only [CObj.expandEdits]
      rw [editsAt_cons_ne _ _ _ (by simp), ih, atKey_append, atKey_cons_ne hne, atKey_cons_ne hne,
        atKey_nil, List.append_nil]

theorem expandEdits_paths (o : CObj) (base : Path → List Nat) :
    ∀ (done es : List CEdit), (o.expandEdits base done es).map (·.path) = es.map (·.key)
  | _, [] => rfl
  | done, e :: es => by
    cases e <;> simp [CObj.expandEdits, expandEdits_paths o base _ es]

theorem expandEdits_length (o : CObj) (base : Path → List Nat) (done es : List CEdit) :
    (o.expandEdits base done es).length = es.length := by
  have := congrArg List.length (expandEdits_paths o base done es)
  simpa using this

/-! ## Fast line snapshots: ops and the `has` index -/

namespace FL

/-- The `has` index is the set of ops. -/
def HasOK (s : FL) : Prop := ∀ i, s.has.contains i = true ↔ i ∈ s.ops

theorem has_ite (c : Prop) [Decidable c] (a b : FL) :
    (if c then a else b).has = if c then a.has else b.has := by split <;> rfl

theorem opsRev_ite (c : Prop) [Decidable c] (a b : FL) :
    (if c then a else b).opsRev = if c then a.opsRev else b.opsRev := by split <;> rfl

theorem step_fields (E : Env) (o : COp) (s : FL) :
    (step E o s).opsRev = o.id :: s.opsRev ∧ (step E o s).has = s.has.insert o.id := by
  unfold step
  split
  · next u v _ =>
    simp only [addEdge, killIns]
    cases v <;> simp [has_ite, opsRev_ite]
  · exact ⟨rfl, rfl⟩

theorem step_ops (E : Env) (o : COp) (s : FL) : (step E o s).ops = s.ops ++ [o.id] := by
  simp [ops, (step_fields E o s).1]

theorem hasOK_empty : HasOK FL.empty := by
  intro i; simp [FL.empty, ops]

/-- Applying ops: the result has the old ops and the registered new ones, once each. -/
theorem apply_ops (E : Env) (hreg : ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i) :
    ∀ (l : List Nat) (s : FL), HasOK s → s.ops.Nodup →
      HasOK (apply E l s) ∧ (apply E l s).ops.Nodup ∧
      ∀ x, x ∈ (apply E l s).ops ↔ x ∈ s.ops ∨ (x ∈ l ∧ ∃ o, E.ops[x]? = some o)
  | [], s, h1, h2 => ⟨h1, h2, fun x => by simp [apply]⟩
  | i :: l, s, h1, h2 => by
    rw [show apply E (i :: l) s = apply E l (if s.has.contains i then s else match E.ops[i]? with
      | some o => step E o s | none => s) from rfl]
    by_cases hc : s.has.contains i = true
    · rw [ite_eq_left hc]
      obtain ⟨a, b, c⟩ := apply_ops E hreg l s h1 h2
      refine ⟨a, b, fun x => ?_⟩
      rw [c]
      have hi := (h1 i).1 hc
      constructor
      · rintro (h | ⟨h, ho⟩)
        · exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ h, ho⟩
      · rintro (h | ⟨h, ho⟩)
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl hi
          · exact .inr ⟨h, ho⟩
    · rw [ite_eq_right hc]
      have hni : i ∉ s.ops := fun h => hc ((h1 i).2 h)
      cases ho : E.ops[i]? with
      | none =>
        simp only
        obtain ⟨a, b, c⟩ := apply_ops E hreg l s h1 h2
        refine ⟨a, b, fun x => ?_⟩
        rw [c]
        constructor
        · rintro (h | ⟨h, ho'⟩)
          · exact .inl h
          · exact .inr ⟨List.mem_cons_of_mem _ h, ho'⟩
        · rintro (h | ⟨h, ho'⟩)
          · exact .inl h
          · rcases List.mem_cons.1 h with rfl | h
            · rw [ho] at ho'; obtain ⟨_, h⟩ := ho'; cases h
            · exact .inr ⟨h, ho'⟩
      | some o =>
        simp only
        have hid := hreg i o ho
        have h1' : HasOK (step E o s) := by
          intro x
          rw [step_ops, (step_fields E o s).2, Std.TreeSet.contains_insert]
          simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq, List.mem_append,
            List.mem_singleton]
          rw [h1 x, hid]
          constructor
          · rintro (h | h)
            · exact .inr h.symm
            · exact .inl h
          · rintro (h | h)
            · exact .inr h
            · exact .inl h.symm
        have h2' : (step E o s).ops.Nodup := by
          rw [step_ops, hid]
          exact List.nodup_append.2 ⟨h2, by simp, fun a ha b hb => by
            simp at hb; subst hb; exact fun e => hni (e ▸ ha)⟩
        obtain ⟨a, b, c⟩ := apply_ops E hreg l _ h1' h2'
        refine ⟨a, b, fun x => ?_⟩
        rw [c, step_ops, hid]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((h | h) | ⟨h, ho'⟩)
          · exact .inl h
          · subst h; exact .inr ⟨.inl rfl, o, ho⟩
          · exact .inr ⟨.inr h, ho'⟩
        · rintro (h | ⟨h | h, ho'⟩)
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr ⟨h, ho'⟩

theorem join_ops (E : Env) (hreg : ∀ (i : Nat) (o : COp), E.ops[i]? = some o → o.id = i) (a b : FL)
    (ha : HasOK a) (hn : a.ops.Nodup) :
    HasOK (join E a b) ∧ (join E a b).ops.Nodup ∧
      ∀ x, x ∈ (join E a b).ops ↔ x ∈ a.ops ∨ (x ∈ b.ops ∧ ∃ o, E.ops[x]? = some o) := by
  unfold join
  split
  · next h =>
    have : b.ops = [] := by simp [ops, List.isEmpty_iff.1 h]
    refine ⟨ha, hn, fun x => ?_⟩
    rw [this]; simp
  · exact apply_ops E hreg _ a ha hn

end FL

/-! ## Fast tree snapshots -/

namespace FRC

/-- The index of a tree snapshot is the set of its op ids. -/
def TOK : FRC → Prop
  | .tree ops has => ∀ i, has.contains i = true ↔ i ∈ ops.toList.map (·.id)
  | .lines _ => True

theorem tapply_cons (x : Tree.Op) (l : List Tree.Op) (s : TSnap) :
    TSnap.apply (x :: l) s = TSnap.apply l (if s.ops.contains x then s else ⟨s.ops ++ [x]⟩) := rfl

theorem applyTree_fold : ∀ (l : List Tree.Op) (ops : Array Tree.Op) (has : Std.HashSet Nat),
    (∀ i, has.contains i = true ↔ i ∈ ops.toList.map (·.id)) →
    (∀ x ∈ ops.toList ++ l, ∀ y ∈ ops.toList ++ l, x.id = y.id → x = y) →
    let r := l.foldl (fun ((o, h) : Array Tree.Op × Std.HashSet Nat) (x : Tree.Op) =>
      if h.contains x.id then (o, h) else (o.push x, h.insert x.id)) (ops, has)
    (∀ i, r.2.contains i = true ↔ i ∈ r.1.toList.map (·.id)) ∧
      r.1.toList = (TSnap.apply l ⟨ops.toList⟩).ops
  | [], ops, has, h1, _ => ⟨h1, rfl⟩
  | x :: l, ops, has, h1, hu => by
    simp only [List.foldl_cons]
    rw [tapply_cons]
    by_cases hc : has.contains x.id = true
    · rw [if_pos hc]
      have hm : x ∈ ops.toList := by
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 ((h1 x.id).1 hc)
        have := hu y (List.mem_append_left _ hy) x (List.mem_append_right _ (.head _)) hye
        exact this ▸ hy
      rw [if_pos (List.contains_iff_mem.2 hm)]
      exact applyTree_fold l ops has h1 fun a ha b hb => hu a (by
        rcases List.mem_append.1 ha with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (.tail _ h)) b (by
        rcases List.mem_append.1 hb with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (.tail _ h))
    · rw [if_neg hc]
      have hm : ¬ (ops.toList.contains x = true) := by
        rw [List.contains_iff_mem]
        intro hm; exact hc ((h1 x.id).2 (List.mem_map_of_mem hm))
      rw [if_neg hm]
      have := applyTree_fold l (ops.push x) (has.insert x.id) (by
        intro i
        rw [Std.HashSet.contains_insert, Array.toList_push, List.map_append, List.mem_append,
          Bool.or_eq_true, h1 i]
        simp only [beq_iff_eq, List.map_cons, List.map_nil, List.mem_singleton]
        constructor
        · rintro (h | h)
          · exact .inr h.symm
          · exact .inl h
        · rintro (h | h)
          · exact .inr h
          · exact .inl h.symm) (by
        intro a ha b hb
        rw [Array.toList_push, List.append_assoc] at ha hb
        exact hu a (by simpa using ha) b (by simpa using hb) )
      rw [Array.toList_push] at this
      exact this

/-- `applyTree` is `TSnap.apply` when ids determine ops. -/
theorem applyTree_eq (l : Array Tree.Op) (r : FRC) (hr : r.TOK)
    (hu : ∀ x ∈ r.treeOps.toList ++ l.toList, ∀ y ∈ r.treeOps.toList ++ l.toList, x.id = y.id → x = y) :
    (applyTree l r).TOK ∧
      (applyTree l r).treeOps.toList = (TSnap.apply l.toList ⟨r.treeOps.toList⟩).ops := by
  have key : ∀ (ops : Array Tree.Op) (has : Std.HashSet Nat),
      (∀ i, has.contains i = true ↔ i ∈ ops.toList.map (·.id)) →
      (∀ x ∈ ops.toList ++ l.toList, ∀ y ∈ ops.toList ++ l.toList, x.id = y.id → x = y) →
      (match l.foldl (fun ((o, h) : Array Tree.Op × Std.HashSet Nat) (x : Tree.Op) =>
          if h.contains x.id then (o, h) else (o.push x, h.insert x.id)) (ops, has) with
        | (o, h) => FRC.tree o h).TOK ∧
      (match l.foldl (fun ((o, h) : Array Tree.Op × Std.HashSet Nat) (x : Tree.Op) =>
          if h.contains x.id then (o, h) else (o.push x, h.insert x.id)) (ops, has) with
        | (o, h) => FRC.tree o h).treeOps.toList = (TSnap.apply l.toList ⟨ops.toList⟩).ops := by
    intro ops has h1 h2
    rw [← Array.foldl_toList]
    have := applyTree_fold l.toList ops has h1 h2
    revert this
    generalize List.foldl _ (ops, has) l.toList = r
    obtain ⟨o, h⟩ := r
    exact id
  cases r with
  | tree ops has => exact key ops has hr hu
  | lines s => exact key #[] {} (fun i => by simp) hu

end FRC

/-! ## Hash maps -/

theorem toList_lookup {β : Type} (m : Std.HashMap Nat β) (x : Nat) : m.toList.lookup x = m[x]? := by
  have hn : (m.toList.map (·.1)).Nodup := by
    rw [Std.HashMap.map_fst_toList_eq_keys]; exact Std.HashMap.nodup_keys
  cases h : m[x]? with
  | some b =>
    exact SnapList.lookup_of_mem hn (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 h)
  | none =>
    exact SnapList.lookup_none fun p hp hpx => by
      have := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp
      rw [hpx, h] at this; cases this

theorem lookup_map_entL (l : List (Nat × ByteArray)) (x : Nat) :
    (l.map BA.entL).lookup x = (l.lookup x).map (·.toList) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i, b⟩ := p
    by_cases h : x = i
    · subst h; simp [BA.entL, List.lookup]
    · have h' : (x == i) = false := by simp [h]
      simp [BA.entL, List.lookup, h', ih]

/-- A text map, as the reference's list of texts. -/
theorem toList_lookupL (m : Std.HashMap Nat ByteArray) (x : Nat) :
    (m.toList.map BA.entL).lookup x = m[x]?.map (·.toList) := by
  rw [lookup_map_entL, toList_lookup]

end Mochi.Impl.Fast
