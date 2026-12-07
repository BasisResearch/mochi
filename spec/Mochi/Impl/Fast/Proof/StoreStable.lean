import Mochi.Impl.Fast.Proof.StoreRC

/-!
# Facts the simulation steps share

The frontier by membership (`mem_frontier`), the bounds `nextId` gives, the
merged snapshot of a landing (`Inv.mergeSnaps`), and the well-formedness of the
store's own snapshots (`Inv.head_fok`, `Inv.snap_fok`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

theorem hs_foldl_insert (D : List Nat) : ∀ (S : Std.HashSet Nat) (f : Nat),
    (D.foldl (fun s d => s.insert d) S).contains f = true ↔ S.contains f = true ∨ f ∈ D := by
  induction D with
  | nil => intro S f; simp
  | cons d D ih =>
    intro S f
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h

theorem hs_depd (D : Nat → List Nat) : ∀ (L : List Nat) (S : Std.HashSet Nat) (f : Nat),
    (L.foldl (fun s i => (D i).foldl (fun s d => s.insert d) s) S).contains f = true ↔
      S.contains f = true ∨ ∃ i ∈ L, f ∈ D i := by
  intro L
  induction L with
  | nil => intro S f; simp
  | cons i L ih =>
    intro S f
    rw [List.foldl_cons, ih, hs_foldl_insert]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨j, hj, h⟩)
      · exact .inl h
      · exact .inr ⟨i, .inl rfl, h⟩
      · exact .inr ⟨j, .inr hj, h⟩
    · rintro (h | ⟨j, rfl | hj, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr ⟨j, hj, h⟩

namespace FState

theorem mem_frontier (st : FState) (f : ChangeId) :
    f ∈ st.frontier ↔ f ∈ st.main.toList ∧
      ∀ i ∈ st.main.toList, ∀ o, st.changes[i]? = some o → f ∉ o.deps := by
  unfold frontier
  simp only [List.mem_filter, Bool.not_eq_true', ← Array.foldl_toList]
  rw [Bool.eq_false_iff, Ne, hs_depd]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi o ho hf => h2 i hi ?_⟩
    simp [ho, hf]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi hf => ?_⟩
    cases ho : st.changes[i]? with
    | none => simp [ho] at hf
    | some o => simp [ho] at hf; exact h2 i hi o ho hf

theorem idsOf_mem (o : CObj) {e : CEdit} (he : e ∈ o.edits) : e.id ∈ FState.idsOf o := by
  unfold FState.idsOf
  refine List.mem_flatMap.2 ⟨e, he, ?_⟩
  cases e <;> simp

theorem snapAt_none {st : FState} {i : ChangeId} (h : st.snaps.contains i = false) (p : Path) :
    st.snapAt i p = FRC.empty p := by
  unfold snapAt
  rw [Std.HashMap.getD_eq_fallback (by rw [Std.HashMap.mem_iff_contains]; simp [h])]
  simp [PMapF.get]

theorem rc_join_empty (st : FState) (p : Path) (X : FRC) :
    RC.join p (st.absRC p X) (RC.empty p) = st.absRC p X := by
  cases p <;> rfl

variable {st : FState} (I : st.Inv)
include I

theorem Inv.id_lt {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) {e : CEdit}
    (he : e ∈ o.edits) : e.id < st.nextId := by
  rw [I.nextId]
  have hm : e.id ∈ st.allUsed := List.mem_flatMap.2 ⟨c, (I.ordMem c).2 (I.contains_of hc), by
    simp only [hc, Option.map_some, Option.getD_some]; exact idsOf_mem o he⟩
  have := (Cli.foldl_max_le st.allUsed 0).2 _ hm
  omega

theorem Inv.lineIds_lt {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) {k : String}
    {ks : List String} {x : Nat} (hx : x ∈ st.lineIds c (k :: ks)) : x < st.nextId := by
  rw [I.lineIds c o hc] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact I.id_lt hc (atKey_sub he).1

theorem Inv.mem_storeOrder {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) :
    c ∈ st.storeOrder.toList := (I.ordMem c).2 (I.contains_of hc)

theorem Inv.chg_lt {c : ChangeId} (hc : st.changes.contains c = true) : c < st.nextChange := by
  rw [I.nextChange]
  exact Nat.lt_succ_of_le ((Cli.foldl_max_le st.storeOrder.toList 0).2 c ((I.ordMem c).2 hc))

theorem Inv.head_fok (p : Path) : st.FOK p (st.head.get p) := by
  refine ⟨I.headOK p, ?_⟩
  cases p with
  | nil => exact I.headTree
  | cons k ks =>
    intro x hx
    obtain ⟨c, hc, hx⟩ := (I.headIds (k :: ks) x).1 hx
    obtain ⟨o, ho⟩ := get_of_contains (I.mainReg c hc)
    exact ⟨c, o, ho, hx⟩

theorem Inv.snap_fok (i : ChangeId) (p : Path) : st.FOK p (st.snapAt i p) := by
  refine ⟨I.snapOK i p, ?_⟩
  cases p with
  | nil => exact I.snapTree i
  | cons k ks =>
    intro x hx
    by_cases hs : st.snaps.contains i = true
    · obtain ⟨c, hc, hx⟩ := (I.snapIds i (I.snapKeys i hs) (k :: ks) x).1 hx
      have hreg : st.changes.contains c = true := by
        rcases hc with rfl | hc
        · exact I.mainReg _ (I.snapKeys _ hs)
        · exact I.ancReg _ _ hc
      obtain ⟨o, ho⟩ := get_of_contains hreg
      exact ⟨c, o, ho, hx⟩
    · rw [snapAt_none (by simpa using hs)] at hx
      simp [FRC.empty, FRC.asLines, FL.empty, FL.ops] at hx

/-- The merged snapshot of a landing's dependencies. -/
theorem Inv.mergeSnaps {s : EStore} (hr : st.SRel s) (p : Path) : ∀ ds : List ChangeId,
    st.absRC p (st.mergeSnaps p ds) = s.mergeSnaps p ds ∧ st.FOK p (st.mergeSnaps p ds) ∧
    ∀ x, x ∈ frcIds p (st.mergeSnaps p ds) ↔ ∃ d ∈ ds, x ∈ frcIds p (st.snapAt d p)
  | [] => ⟨absRC_empty' st p, fok_empty st p, fun x => by
      cases p <;> simp [FState.mergeSnaps, frcIds, FRC.empty, FRC.treeOps, FRC.asLines, FL.empty, FL.ops]⟩
  | [d] => by
    refine ⟨?_, I.snap_fok d p, fun x => by simp [FState.mergeSnaps]⟩
    show st.absRC p (st.snapAt d p) = RC.join p (s.snapAt d p) (RC.empty p)
    rw [hr.snap, rc_join_empty]
  | d :: d' :: ds => by
    obtain ⟨h1, h2, h3⟩ := FState.Inv.mergeSnaps hr p (d' :: ds)
    obtain ⟨j1, j2, j3⟩ := I.join (I.snap_fok d p) h2
    refine ⟨?_, j2, fun x => ?_⟩
    · show st.absRC p (FRC.join st.env p (st.snapAt d p) (st.mergeSnaps p (d' :: ds))) =
        RC.join p (s.snapAt d p) (s.mergeSnaps p (d' :: ds))
      rw [j1, h1, hr.snap]
    · show x ∈ frcIds p (FRC.join st.env p (st.snapAt d p) (st.mergeSnaps p (d' :: ds))) ↔ _
      rw [j3, h3]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨e, he, h⟩)
        · exact ⟨d, .inl rfl, h⟩
        · exact ⟨e, .inr he, h⟩
      · rintro ⟨e, rfl | he, h⟩
        · exact .inl h
        · exact .inr ⟨e, he, h⟩

end FState

end Mochi.Impl.Fast
