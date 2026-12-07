import Mochi.Impl.Fast.Proof.StoreAbs

/-!
# Fast snapshot operations abstract to the reference ones

On snapshots that are well formed and hold only ops of the store
(`FOK`), `applyOwn` is `RC.apply` of the change's reference ops, `FRC.join`
is `RC.join`, and both keep `FOK`; their op ids are the union.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

namespace FState

/-- The ops of a fast snapshot at `p` are ops of the store at `p`. -/
def RegF (st : FState) : Path → FRC → Prop
  | [], r => ∀ x ∈ r.treeOps.toList, ∃ c, st.changes.contains c = true ∧ x ∈ (st.treeOps.getD c #[]).toList
  | k :: ks, r => ∀ x ∈ r.asLines.ops, ∃ c o, st.changes[c]? = some o ∧ x ∈ st.lineIds c (k :: ks)

def FOK (st : FState) (p : Path) (r : FRC) : Prop := SnapOK st.env p r ∧ st.RegF p r

theorem fok_empty (st : FState) (p : Path) : st.FOK p (FRC.empty p) := by
  cases p with
  | nil => exact ⟨⟨fun i => by simp [FRC.empty], by simp [FRC.empty, FRC.treeOps]⟩,
      fun x hx => by simp [FRC.empty, FRC.treeOps] at hx⟩
  | cons k ks => exact ⟨⟨canon_empty _, by simp [FRC.empty, FRC.asLines, FL.empty, FL.ops]⟩,
      fun x hx => by simp [FRC.empty, FRC.asLines, FL.empty, FL.ops] at hx⟩

theorem absRC_empty' (st : FState) (p : Path) : st.absRC p (FRC.empty p) = RC.empty p := by
  cases p <;> rfl

theorem applyOwn_lines_eq (st : FState) (c : ChangeId) (k : String) (ks : List String) (X : FRC) :
    st.applyOwn c (k :: ks) X = .lines (FL.apply st.env (st.lineIds c (k :: ks)) X.asLines) := rfl

theorem applyOwn_tree_eq (st : FState) (c : ChangeId) (X : FRC) :
    st.applyOwn c [] X = FRC.applyTree (st.treeOps.getD c #[]) X := rfl

variable {st : FState} (I : st.Inv)
include I

theorem Inv.canon_facts {k : String} {ks : List String} {s : FL} (hs : FL.Canon st.env s) :
    FL.HasOK s ∧ s.ops.Nodup := by
  have := FL.apply_ops st.env I.envWF s.ops FL.empty FL.hasOK_empty List.nodup_nil
  rw [← hs] at this
  exact ⟨this.1, this.2.1⟩

theorem Inv.lineReg {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) (k : String)
    (ks : List String) : ∀ x ∈ st.lineIds c (k :: ks), ∃ co, st.env.ops[x]? = some co := by
  intro x hx
  obtain ⟨j, hj, _, ho⟩ := I.op_of_lineIds hc hx
  exact ⟨_, ho⟩

/-- `applyOwn` at a line key. -/
theorem Inv.applyOwn_lines {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) (k : String)
    (ks : List String) {X : FRC} (hX : st.FOK (k :: ks) X) :
    st.absRC (k :: ks) (st.applyOwn c (k :: ks) X) =
      RC.apply (k :: ks) ((st.expandChange o).opsAt (k :: ks)) (st.absRC (k :: ks) X) ∧
    st.FOK (k :: ks) (st.applyOwn c (k :: ks) X) ∧
    ∀ x, x ∈ frcIds (k :: ks) (st.applyOwn c (k :: ks) X) ↔
      x ∈ frcIds (k :: ks) X ∨ x ∈ st.lineIds c (k :: ks) := by
  obtain ⟨⟨hcan, hnd⟩, hreg⟩ := hX
  have hex : ExOK st.env (st.exLine (k :: ks)) (X.asLines.ops ++ st.lineIds c (k :: ks)) :=
    I.exOK fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact hreg x h
      · exact ⟨c, o, hc, h⟩
  have hab := abs_apply hcan hex
  have hops := FL.apply_ops st.env I.envWF (st.lineIds c (k :: ks)) X.asLines
    (I.canon_facts (k := k) (ks := ks) hcan).1 hnd
  refine ⟨?_, ⟨⟨canon_apply I.envWF hcan _, hops.2.1⟩, fun x hx => ?_⟩, fun x => ?_⟩
  · rw [FState.applyOwn_lines_eq]
    exact congrArg RC.lines (hab.trans (by rw [I.exId_lineIds hc]; rfl))
  · rw [FState.applyOwn_lines_eq] at hx
    rcases (hops.2.2 x).1 hx with h | ⟨h, _⟩
    · exact hreg x h
    · exact ⟨c, o, hc, h⟩
  · rw [FState.applyOwn_lines_eq]
    show x ∈ (FL.apply _ _ _).ops ↔ x ∈ X.asLines.ops ∨ _
    rw [hops.2.2 x]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨h, I.lineReg hc k ks x h⟩

/-- `applyOwn` at the tree key. -/
theorem Inv.applyOwn_tree {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) {X : FRC}
    (hX : st.FOK [] X) :
    st.absRC [] (st.applyOwn c [] X) = RC.apply [] ((st.expandChange o).opsAt []) (st.absRC [] X) ∧
    st.FOK [] (st.applyOwn c [] X) ∧
    ∀ x, x ∈ frcIds [] (st.applyOwn c [] X) ↔ x ∈ frcIds [] X ∨ x ∈ st.idsAt c [] := by
  obtain ⟨⟨htok, hnd⟩, hreg⟩ := hX
  have hcc := I.contains_of hc
  have hu : ∀ x ∈ X.treeOps.toList ++ (st.treeOps.getD c #[]).toList,
      ∀ y ∈ X.treeOps.toList ++ (st.treeOps.getD c #[]).toList, x.id = y.id → x = y := by
    intro x hx y hy hxy
    refine I.treeOp_uniq ?_ ?_ hxy
    · rcases List.mem_append.1 hx with h | h
      · exact hreg x h
      · exact ⟨c, hcc, h⟩
    · rcases List.mem_append.1 hy with h | h
      · exact hreg y h
      · exact ⟨c, hcc, h⟩
  obtain ⟨h1, h2⟩ := FRC.applyTree_eq _ X htok hu
  have hmem : ∀ x, x ∈ (st.applyOwn c [] X).treeOps.toList ↔
      x ∈ X.treeOps.toList ∨ x ∈ (st.treeOps.getD c #[]).toList := by
    intro x; rw [FState.applyOwn_tree_eq, h2, TSnap.mem_apply_ops]
  refine ⟨?_, ⟨⟨h1, ?_⟩, fun x hx => ?_⟩, fun x => ?_⟩
  · rw [FState.applyOwn_tree_eq]
    show RC.tree ⟨_⟩ = RC.tree (TSnap.apply _ ⟨_⟩)
    rw [h2, ← I.treeOps_eq hc]
  · rw [FState.applyOwn_tree_eq, h2]
    exact tapply_ids_nodup _ _ hnd hu
  · rcases (hmem x).1 hx with h | h
    · exact hreg x h
    · exact ⟨c, hcc, h⟩
  · show x ∈ (st.applyOwn c [] X).treeOps.toList.map (·.id) ↔
      x ∈ X.treeOps.toList.map (·.id) ∨ x ∈ (st.treeOps.getD c #[]).toList.map (·.id)
    simp only [List.mem_map, hmem]
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · exact .inl ⟨y, hy, rfl⟩
      · exact .inr ⟨y, hy, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨y, .inl hy, rfl⟩
      · exact ⟨y, .inr hy, rfl⟩

/-- `FRC.join`, at any key. -/
theorem Inv.join {p : Path} {a b : FRC} (ha : st.FOK p a) (hb : st.FOK p b) :
    st.absRC p (FRC.join st.env p a b) = RC.join p (st.absRC p a) (st.absRC p b) ∧
    st.FOK p (FRC.join st.env p a b) ∧
    ∀ x, x ∈ frcIds p (FRC.join st.env p a b) ↔ x ∈ frcIds p a ∨ x ∈ frcIds p b := by
  cases p with
  | nil =>
    obtain ⟨⟨htok, hnd⟩, hreg⟩ := ha
    obtain ⟨_, hregb⟩ := hb
    have hu : ∀ x ∈ a.treeOps.toList ++ b.treeOps.toList,
        ∀ y ∈ a.treeOps.toList ++ b.treeOps.toList, x.id = y.id → x = y := by
      intro x hx y hy hxy
      refine I.treeOp_uniq ?_ ?_ hxy
      · rcases List.mem_append.1 hx with h | h
        · exact hreg x h
        · exact hregb x h
      · rcases List.mem_append.1 hy with h | h
        · exact hreg y h
        · exact hregb y h
    obtain ⟨h1, h2⟩ := FRC.applyTree_eq _ a htok hu
    have hmem : ∀ x, x ∈ (FRC.join st.env [] a b).treeOps.toList ↔
        x ∈ a.treeOps.toList ∨ x ∈ b.treeOps.toList := by
      intro x; show x ∈ (FRC.applyTree _ _).treeOps.toList ↔ _
      rw [h2, TSnap.mem_apply_ops]
    refine ⟨?_, ⟨⟨h1, ?_⟩, fun x hx => ?_⟩, fun x => ?_⟩
    · show RC.tree ⟨(FRC.applyTree _ _).treeOps.toList⟩ = RC.tree (TSnap.apply _ ⟨_⟩)
      rw [h2]; rfl
    · show ((FRC.applyTree _ _).treeOps.toList.map _).Nodup
      rw [h2]
      exact tapply_ids_nodup _ _ hnd hu
    · rcases (hmem x).1 hx with h | h
      · exact hreg x h
      · exact hregb x h
    · show x ∈ (FRC.join st.env [] a b).treeOps.toList.map (·.id) ↔
        x ∈ a.treeOps.toList.map (·.id) ∨ x ∈ b.treeOps.toList.map (·.id)
      simp only [List.mem_map, hmem]
      constructor
      · rintro ⟨y, hy | hy, rfl⟩
        · exact .inl ⟨y, hy, rfl⟩
        · exact .inr ⟨y, hy, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨y, .inl hy, rfl⟩
        · exact ⟨y, .inr hy, rfl⟩
  | cons k ks =>
    obtain ⟨⟨hcan, hnd⟩, hreg⟩ := ha
    obtain ⟨_, hregb⟩ := hb
    have hex : ExOK st.env (st.exLine (k :: ks)) (a.asLines.ops ++ b.asLines.ops) :=
      I.exOK fun x hx => by
        rcases List.mem_append.1 hx with h | h
        · exact hreg x h
        · exact hregb x h
    have hab := abs_join hcan hex
    have hops := FL.join_ops st.env I.envWF a.asLines b.asLines
      (I.canon_facts (k := k) (ks := ks) hcan).1 hnd
    refine ⟨?_, ⟨⟨canon_join I.envWF hcan, hops.2.1⟩, fun x hx => ?_⟩, fun x => ?_⟩
    · exact congrArg RC.lines hab
    · rcases (hops.2.2 x).1 hx with h | ⟨h, _⟩
      · exact hreg x h
      · exact hregb x h
    · show x ∈ (FL.join _ _ _).ops ↔ x ∈ a.asLines.ops ∨ x ∈ b.asLines.ops
      rw [hops.2.2 x]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact .inl h
        · exact .inr h
      · rintro (h | h)
        · exact .inl h
        · refine .inr ⟨h, ?_⟩
          obtain ⟨c, o, hc, hx⟩ := hregb x h
          exact I.lineReg hc k ks x hx

end FState

end Mochi.Impl.Fast
