import Mochi.Foot.TreeHeadMemo
import Mochi.Foot.SnapshotPrefix
import Mochi.Impl.Fast.Proof.LinesApply

/-! Line snapshots constructed here carry the original has-index invariant.
Equal operation sequences therefore join idempotently. Standard withPtrEq
checks shared snapshots before its exact sequence comparison. -/
set_option maxHeartbeats 2000000
namespace Mochi.Foot.SnapshotJoinMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

theorem kill_ops (op anc o s e) : (killFunctional op anc o s e).opsRev = s.opsRev := by
  unfold killFunctional
  split
  · split <;> rfl
  · rfl

theorem kill_has (op anc o s e) : (killFunctional op anc o s e).has = s.has := by
  unfold killFunctional
  split
  · split <;> rfl
  · rfl

theorem step_ops (op anc o s) : (stepFunctional op anc o s).ops = s.ops ++ [o.id] := by
  unfold stepFunctional
  split
  · simp only [kill_ops,LP.addEdge_opsRev,FL.ops,List.reverse_cons]
  · simp [FL.ops,List.reverse_cons]

theorem step_has (op anc o s) : (stepFunctional op anc o s).has = s.has.insert o.id := by
  unfold stepFunctional
  split
  · simp only [kill_has,LP.addEdge_has]
  · rfl

theorem step_ok (op anc o s) (h : LP.HasOK s) : LP.HasOK (stepFunctional op anc o s) := by
  intro i
  rw [step_has,step_ops,LP.nat_set_contains_insert,Bool.or_eq_true,h i,List.mem_append,
    List.mem_singleton,beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact .inr h.symm
    · exact .inl h
  · rintro (h | h)
    · exact .inr h
    · exact .inl h.symm

theorem apply_ok (op anc ids s) (h : LP.HasOK s) : LP.HasOK (applyFunctional op anc ids s) := by
  induction ids generalizing s with
  | nil => exact h
  | cons i ids ih =>
    unfold applyFunctional
    rw [List.foldl_cons]
    split
    · exact ih s h
    · cases ho : op i with
      | none => exact ih s h
      | some o => exact ih _ (step_ok op anc o s h)

theorem apply_seen (op anc ids s) (h : ∀ i ∈ ids, s.has.contains i = true) :
    applyFunctional op anc ids s = s := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [applyFunctional,List.foldl_cons,h i List.mem_cons_self,ite_true]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj))

structure G where
  value : FL
  ok : LP.HasOK value

def empty : G := ⟨FL.empty,LP.hasOK_empty⟩

def same (a b : G) : Bool :=
  withPtrEq a.value b.value (fun _ => a.value.opsRev == b.value.opsRev)
    (fun h => by rw [h]; exact beq_self_eq_true _)

theorem same_eq (a b : G) : same a b = (a.value.opsRev == b.value.opsRev) := rfl

def join (op : Nat → Option COp) (anc : Nat → Option NSet) (a b : G) : G :=
  let v := if same a b then a.value else
    if b.value.opsRev.isEmpty then a.value else applyFunctional op anc b.value.ops a.value
  ⟨v,by
    dsimp only [v]
    split
    · exact a.ok
    · split
      · exact a.ok
      · exact apply_ok _ _ _ _ a.ok⟩

theorem join_eq (op anc) (a b : G) :
    (join op anc a b).value =
      (if b.value.opsRev.isEmpty then a.value else applyFunctional op anc b.value.ops a.value) := by
  unfold join
  dsimp only
  split
  · next hs =>
    have he : a.value.opsRev = b.value.opsRev := eq_of_beq hs
    have hb : b.value.ops = a.value.ops := by simp only [FL.ops,he]
    have ha := apply_seen op anc a.value.ops a.value (fun i hi => (a.ok i).2 hi)
    rw [hb,ha]
    split <;> rfl
  · rfl

def own (cache : KeyCache) (R : Rd) (i : Nat) (p : Path) (x : G) : G :=
  ⟨applyFunctional R.op R.anc (keyLineIds (readKeysCache R.obj cache) i p) x.value,
    apply_ok _ _ _ _ x.ok⟩

def merge (R : Rd) (get : Nat → G) : List Nat → G
  | [] => empty
  | [d] => get d
  | d::e::ds => join R.op R.anc (get d) (merge R get (e::ds))

theorem merge_eq (R : Rd) (k : String) (ks : List String) (get : Nat → G) : ∀ ds,
    FRC.lines (merge R get ds).value =
      snapshotMerge R (k::ks) (fun i => FRC.lines (get i).value) ds
  | [] => rfl
  | [_] => rfl
  | d::e::ds => by
    rw [merge,snapshotMerge,← merge_eq R k ks get (e::ds)]
    simp only [snapshotJoin,FRC.asLines,join_eq]
    rfl

def step (cache : KeyCache) (R : Rd) (p : Path) (writers : Std.HashSet Nat)
    (m : Std.HashMap Nat G) (i : Nat) : Std.HashMap Nat G :=
  let x := merge R (fun d => m.getD d empty) (cachedDeps cache R i)
  m.insert i (if writers.contains i then own cache R i p x else x)

theorem step_rel (cache : KeyCache) (R : Rd) (k : String) (ks : List String)
    (writers : Std.HashSet Nat) (m : Std.HashMap Nat G) (old : Std.HashMap Nat FRC)
    (h : ∀ j, FRC.lines (m.getD j empty).value = old.getD j (FRC.empty (k::ks))) (i : Nat) :
    ∀ j, FRC.lines ((step cache R (k::ks) writers m i).getD j empty).value =
      (snapshotStepKeys cache R (k::ks) writers old i).getD j (FRC.empty (k::ks)) := by
  intro j
  unfold step snapshotStepKeys
  simp only [Std.HashMap.getD_insert]
  by_cases hij : i = j
  · subst j
    simp only [beq_self_eq_true,ite_true]
    have hx := merge_eq R k ks (fun d => m.getD d empty) (cachedDeps cache R i)
    have he : (fun d => FRC.lines (m.getD d empty).value) = fun d => old.getD d (FRC.empty (k::ks)) := funext h
    rw [he] at hx
    cases hw : writers.contains i with
    | false => simpa only [hw,Bool.false_eq_true,ite_false] using hx
    | true =>
      simp only [hw,ite_true,own,snapshotOwnKeys]
      rw [← hx]
      rfl
  · simpa [hij,Ne.symm hij] using h j

def table (cache : KeyCache) (R : Rd) (p : Path) : Std.HashMap Nat G :=
  R.main.toList.foldl (step cache R p (Std.HashSet.ofList (R.writers p))) {}

theorem table_get (cache : KeyCache) (R : Rd) (k : String) (ks : List String) (j : Nat) :
    FRC.lines ((table cache R (k::ks)).getD j empty).value =
      (snapshotMapKeys cache R (k::ks)).getD j (FRC.empty (k::ks)) := by
  have aux : ∀ (xs : List Nat) (m : Std.HashMap Nat G) (old : Std.HashMap Nat FRC),
      (∀ j, FRC.lines (m.getD j empty).value = old.getD j (FRC.empty (k::ks))) →
      ∀ j, FRC.lines ((xs.foldl (step cache R (k::ks) (Std.HashSet.ofList (R.writers (k::ks)))) m).getD j empty).value =
        (xs.foldl (snapshotStepKeys cache R (k::ks) (Std.HashSet.ofList (R.writers (k::ks)))) old).getD j (FRC.empty (k::ks)) := by
    intro xs
    induction xs with
    | nil => intro m old h; exact h
    | cons i xs ih =>
      intro m old h
      simp only [List.foldl_cons]
      exact ih _ _ (step_rel cache R k ks _ m old h i)
  exact aux R.main.toList {} {} (by intro i; simp [Std.HashMap.getD_empty,empty,FRC.empty]) j

def tableAt (cache : KeyCache) (R : Rd) (p : Path) (i : Nat) : Std.HashMap Nat G :=
  (SnapshotPrefix.through R.main.toList i).foldl
    (step cache R p (Std.HashSet.ofList (R.writers p))) {}

theorem tableAt_get (cache : KeyCache) (R : Rd) (p : Path) (i : Nat) :
    (tableAt cache R p i).getD i empty = (table cache R p).getD i empty := by
  apply SnapshotPrefix.fold_get
  intro m j hji
  simp only [step,Std.HashMap.getD_insert,beq_eq_false_iff_ne.mpr hji,
    Bool.false_eq_true,ite_false]

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let T := TreeHeadMemo.reader cache R
  {R with snap := fun i p => if R.main.contains i then match p with
    | [] => T.snap i []
    | k::ks => FRC.lines ((tableAt cache R (k::ks) i).getD i empty).value
    else R.snap i p}

theorem reader_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (hc : cache.Valid R) : reader cache R = R := by
  have hs : (fun i p => if R.main.contains i then match p with
      | [] => (TreeHeadMemo.reader cache R).snap i []
      | k::ks => FRC.lines ((tableAt cache R (k::ks) i).getD i empty).value
      else R.snap i p) = R.snap := by
    funext i p
    cases p with
    | nil => simp only [TreeHeadMemo.reader_eq hl I hR cache hc,ite_self]
    | cons k ks =>
      simp only [tableAt_get,table_get]
      exact congrArg (fun Q : Rd => Q.snap i (k::ks)) (snapshotKeysReader_eq hl I hR cache hc)
  unfold reader
  dsimp only
  rw [hs]

#print axioms merge_eq
#print axioms step_rel
#print axioms table_get
#print axioms reader_eq
#print axioms tableAt_get

#print axioms kill_ops
#print axioms kill_has
#print axioms step_ops
#print axioms step_has
#print axioms step_ok
#print axioms apply_ok
#print axioms apply_seen
#print axioms same_eq
#print axioms join_eq
end Mochi.Foot.SnapshotJoinMemo
