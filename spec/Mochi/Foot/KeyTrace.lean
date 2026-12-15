import Mochi.Foot.PrefixClean

namespace Mochi.Foot.PrefixClean
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
open Mochi.Impl.Fast.FState

def next (cache : KeyCache) (R : Rd) (p : Path) (ws : Std.HashSet ChangeId)
    (i : ChangeId) (X : FRC) (old : Bool) : Option (FRC × Bool) :=
  if ws.contains i then
    let Y := snapshotOwnKeys cache R i p X
    (check R p Y).map fun b => (Y,b)
  else some (X,old)

/-- Logical scan used only to state the tail scan's value. -/
def trace (cache : KeyCache) (R : Rd) (p : Path) (ws : Std.HashSet ChangeId) :
    List ChangeId → FRC → Bool → Option (List Bool)
  | [],_,_ => some []
  | i::is,X,old => do
    let (Y,b) ← next cache R p ws i X old
    let bs ← trace cache R p ws is Y b
    pure (b::bs)

/-- The graph has one owning tail call. Only Boolean results survive it. -/
def traceGo (cache : KeyCache) (R : Rd) (p : Path) (ws : Std.HashSet ChangeId) :
    List ChangeId → FRC → Bool → Array Bool → Option (Array Bool)
  | [],_,_,out => some out
  | i::is,X,old,out => do
    let (Y,b) ← next cache R p ws i X old
    traceGo cache R p ws is Y b (out.push b)

theorem traceGo_eq (cache : KeyCache) (R : Rd) (p : Path) (ws : Std.HashSet ChangeId) :
    ∀ (xs : List ChangeId) (X : FRC) (old : Bool) (out : Array Bool),
      (traceGo cache R p ws xs X old out).map Array.toList =
        (trace cache R p ws xs X old).map (out.toList ++ ·) := by
  intro xs
  induction xs with
  | nil => intros; simp [traceGo,trace]
  | cons i xs ih =>
    intro X old out
    simp only [traceGo,trace]
    cases hn : next cache R p ws i X old with
    | none => rfl
    | some q =>
      obtain ⟨Y,b⟩ := q
      simp only [bind,Option.bind]
      rw [ih]
      cases trace cache R p ws xs Y b <;> simp [List.append_assoc]

def keyTrace (cache : KeyCache) (R : Rd) (p : Path) : Option (Array Bool) :=
  traceGo cache R p (Std.HashSet.ofList (R.writers p)) R.main.toList (FRC.empty p) true #[]

theorem keyTrace_eq (cache : KeyCache) (R : Rd) (p : Path) :
    (keyTrace cache R p).map Array.toList =
      trace cache R p (Std.HashSet.ofList (R.writers p)) R.main.toList (FRC.empty p) true := by
  rw [keyTrace,traceGo_eq]
  simp

theorem next_state {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (p : Path) (i : ChangeId) (hi : st.changes.contains i = true) (X : FRC) (hX : st.FOK p X)
    (hshape : ShapeOK p X)
    (old : Bool) (Y : FRC) (b : Bool)
    (hn : next cache R p (Std.HashSet.ofList (R.writers p)) i X old = some (Y,b)) :
    Y = st.applyOwn i p X ∧
      (i ∈ R.writers p → (b = true ↔ (repoRegistry.kindOf p).Clean (RC.absAt p (st.absRC p Y)))) ∧
      (i ∉ R.writers p → b = old) := by
  unfold next at hn
  by_cases hw : i ∈ R.writers p
  · have hw' : (Std.HashSet.ofList (R.writers p)).contains i = true := by simpa using hw
    simp only [hw',Bool.true_eq,ite_true] at hn
    cases hb : check R p (snapshotOwnKeys cache R i p X) with
    | none => simp [hb] at hn
    | some v =>
      simp only [hb,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hn
      obtain ⟨rfl,rfl⟩ := hn
      have hs := snapshotOwnKeys_state hl I hR cache hc i hi p X
      refine ⟨hs,fun _ => ?_,fun h => (h hw).elim⟩
      apply check_clean I hR p _ _ v hb
      rw [hs]
      obtain ⟨o,ho⟩ := get_of_contains hi
      exact (I.applyOwn_any ho p hX).2.1
  · have hw' : (Std.HashSet.ofList (R.writers p)).contains i = false := by simpa using hw
    simp only [hw',Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at hn
    obtain ⟨rfl,rfl⟩ := hn
    have hnwrite : p ∉ st.writesOf i := by
      intro hp
      obtain ⟨o,ho⟩ := get_of_contains hi
      exact hw (by rw [hR.writers]; exact writer_of_write I ho hp)
    refine ⟨(applyOwn_no_write st i p X hshape hnwrite).symm,?_,fun _ => rfl⟩
    intro h
    exact (hw h).elim

theorem next_clean {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (p : Path) (i : ChangeId) (hi : st.changes.contains i = true) (X : FRC) (hX : st.FOK p X)
    (hshape : ShapeOK p X) (old : Bool)
    (hold : old = true ↔ (repoRegistry.kindOf p).Clean (RC.absAt p (st.absRC p X)))
    (Y : FRC) (b : Bool)
    (hn : next cache R p (Std.HashSet.ofList (R.writers p)) i X old = some (Y,b)) :
    b = true ↔ (repoRegistry.kindOf p).Clean (RC.absAt p (st.absRC p Y)) := by
  have hh := next_state hl I hR cache hc p i hi X hX hshape old Y b hn
  by_cases hw : i ∈ R.writers p
  · exact hh.2.1 hw
  · have hws : (Std.HashSet.ofList (R.writers p)).contains i = false := by simpa using hw
    simp only [next,hws,Bool.false_eq_true,ite_false,Option.some.injEq,Prod.mk.injEq] at hn
    obtain ⟨rfl,rfl⟩ := hn
    exact hold

theorem trace_spec {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R) (p : Path) :
    ∀ (xs P : List ChangeId), (∀ i ∈ P ++ xs, st.changes.contains i = true) →
    ∀ (X : FRC) (old : Bool) (bs : List Bool), st.FOK p X → ShapeOK p X →
      X = headAll st p P.toArray →
      (old = true ↔ (repoRegistry.kindOf p).Clean (RC.absAt p (st.absRC p X))) →
      trace cache R p (Std.HashSet.ofList (R.writers p)) xs X old = some bs →
      bs.length = xs.length ∧
      ∀ k (hk : k < xs.length), bs[k]?.getD false = true ↔
        (repoRegistry.kindOf p).Clean
          ((⟨storeOf st,P ++ xs.take (k+1)⟩ : Mochi.Repo Mochi.Impl.R).content p) := by
  intro xs
  induction xs with
  | nil =>
    intro P hi X old bs hX hs he hb ht
    simp only [trace,Option.some.injEq] at ht
    subst bs
    exact ⟨rfl,fun k hk => by simp at hk⟩
  | cons i xs ih =>
    intro P hi X old bs hX hs he hb ht
    simp only [trace] at ht
    cases hn : next cache R p (Std.HashSet.ofList (R.writers p)) i X old with
    | none => simp [hn] at ht
    | some q =>
      obtain ⟨Y,b⟩ := q
      simp only [hn,bind,Option.bind] at ht
      cases hr : trace cache R p (Std.HashSet.ofList (R.writers p)) xs Y b with
      | none => simp [hr] at ht
      | some tail =>
        simp only [hr,pure,Option.some.injEq] at ht
        subst bs
        have hir : st.changes.contains i = true := hi i (List.mem_append_right _ List.mem_cons_self)
        have hnY := (next_state hl I hR cache hc p i hir X hX hs old Y b hn).1
        have hnB := next_clean hl I hR cache hc p i hir X hX hs old hb Y b hn
        obtain ⟨o,ho⟩ := get_of_contains hir
        have hfY : st.FOK p Y := by rw [hnY]; exact (I.applyOwn_any ho p hX).2.1
        have hsY : ShapeOK p Y := by rw [hnY]; exact shapeOK_applyOwn st i p X
        have heY : Y = headAll st p (P ++ [i]).toArray := by
          rw [hnY,he]
          simp only [headAll,←Array.foldl_toList,List.toList_toArray,List.foldl_append,
            List.foldl_cons,List.foldl_nil]
        have hreg : ∀ j ∈ (P ++ [i]) ++ xs, st.changes.contains j = true := by
          intro j hj
          exact hi j (by simpa only [List.append_assoc,List.singleton_append] using hj)
        obtain ⟨hlen,hrows⟩ := ih (P ++ [i]) hreg Y b tail hfY hsY heY hnB hr
        refine ⟨by simp [hlen],?_⟩
        intro k hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.getD_some,List.take_succ_cons,List.take_zero]
          rw [hnB]
          have hh := (head_prefix I p (P ++ [i]) (fun j hj => hreg j (List.mem_append_left _ hj))).2
          rw [←heY] at hh
          rw [hh]
        | succ k =>
          have hlt : k < xs.length := by simpa using hk
          simpa only [List.getElem?_cons_succ,List.take_succ_cons,List.append_assoc,List.singleton_append]
            using hrows k hlt

theorem empty_check (R : Rd) (p : Path) : check R p (FRC.empty p) = some true := by
  cases p with
  | nil => rfl
  | cons k ks =>
    have ho : FL.orderRead R.op FL.empty = some #[] := by
      simp [FL.orderRead,FL.ops,FL.empty,FL.walk,aKey]
    change lineCheck R FL.empty = some true
    unfold lineCheck
    rw [ho]
    simp [FL.rankedOK,FL.rankList,
      FL.empty,FL.zombie,FL.chainF,FL.liveOf,FL.withRank]

theorem keyTrace_sound {st : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st)
    (I : st.Inv) {R : Rd} (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (p : Path) (out : Array Bool) (hb : keyTrace cache R p = some out) :
    out.size = R.main.size ∧
      ∀ k (hk : k < R.main.size), out[k]?.getD false = true ↔
        (repoRegistry.kindOf p).Clean
          ((⟨storeOf st,R.main.toList.take (k+1)⟩ : Mochi.Repo Mochi.Impl.R).content p) := by
  have ht := keyTrace_eq cache R p
  rw [hb] at ht
  have hm : trace cache R p (Std.HashSet.ofList (R.writers p)) R.main.toList (FRC.empty p) true =
      some out.toList := ht.symm
  have he : (true = true ↔ (repoRegistry.kindOf p).Clean (RC.absAt p (st.absRC p (FRC.empty p)))) :=
    check_clean I hR p _ (fok_empty st p) true (empty_check R p)
  have hh := trace_spec hl I hR cache hc p R.main.toList []
    (fun i hi => I.mainReg i (by simpa [hR.main] using hi))
    (FRC.empty p) true out.toList (fok_empty st p) (shapeOK_empty p) rfl he hm
  simpa only [List.nil_append,Array.length_toList,Array.getElem?_toList] using hh

#print axioms traceGo_eq
#print axioms next_state
#print axioms trace_spec
#print axioms keyTrace_sound
end Mochi.Foot.PrefixClean
