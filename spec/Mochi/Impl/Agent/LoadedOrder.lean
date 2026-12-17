import Mochi.Impl.Agent.FramesBridge
import Mochi.Hot.ReplayOk

/-! Metadata facts derived from loading THIS store. No state invariant, store
reachability, collision hypothesis, or report-success premise is assumed. -/
namespace Mochi.Impl.Agent.LoadedOrder
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

structure Meta (st : FState) : Prop where
  ordNodup : st.storeOrder.toList.Nodup
  ordMem : ∀ c, c ∈ st.storeOrder.toList ↔ st.changes.contains c = true
  chgId : ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → o.id = c
  mainNodup : st.main.toList.Nodup
  mainSet : ∀ c, st.mainSet.contains c = true ↔ c ∈ st.main.toList
  mainReg : ∀ c ∈ st.main.toList, st.changes.contains c = true
  before : ∀ k (hk : k < st.main.toList.length) (o : CObj),
    st.changes[st.main.toList[k]]? = some o → ∀ d ∈ o.deps, d ∈ st.main.toList.take k
  bound : ∀ c, st.changes.contains c = true → c < st.nextChange

theorem empty (os : FObjs) : Meta { (default : FState) with objs := os } := by
  refine ⟨List.nodup_nil, ?_, ?_, List.nodup_nil, ?_, ?_, ?_, ?_⟩
  · intro c
    change c ∈ ([] : List Nat) ↔ ({} : Std.HashMap Nat CObj).contains c = true
    simp
  · intro c o hc
    change ({} : Std.HashMap Nat CObj)[c]? = some o at hc
    simp at hc
  · intro c
    change ({} : Std.HashSet Nat).contains c = true ↔ c ∈ ([] : List Nat)
    simp
  · intro c hc
    change c ∈ ([] : List Nat) at hc
    cases hc
  · intro k hk
    change k < 0 at hk
    omega
  · intro c hc
    change ({} : Std.HashMap Nat CObj).contains c = true at hc
    simp at hc

theorem submit {st s : FState} {o : CObj} (I : Meta st)
    (h : st.submit o = some s) : Meta s := by
  have F := submit_facts h
  have hNo : o.id ∉ st.storeOrder.toList := fun hc => by
    have hf := F.fresh
    rw [(I.ordMem _).1 hc] at hf
    cases hf
  have hord : s.storeOrder.toList = st.storeOrder.toList ++ [o.id] := by
    rw [F.storeOrder, Array.toList_push]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hord]
    exact List.nodup_append.2 ⟨I.ordNodup, by simp, fun a ha b hb => by
      simp at hb; subst hb; exact fun e => hNo (e ▸ ha)⟩
  · intro c
    rw [hord, F.contains', List.mem_append, List.mem_singleton, I.ordMem]
    exact or_comm
  · intro c oc hc
    by_cases he : c = o.id
    · subst c; rw [F.chg_new] at hc; cases hc; rfl
    · rw [F.chg_old he] at hc
      exact I.chgId c oc hc
  · rw [F.main]; exact I.mainNodup
  · intro c; rw [F.main, F.mainSet]; exact I.mainSet c
  · intro c hc
    rw [F.main] at hc
    rw [F.contains']
    exact .inr (I.mainReg c hc)
  · intro k hk oc hc d hd
    have hk' : k < st.main.toList.length := by simpa only [F.main] using hk
    have hne : st.main.toList[k] ≠ o.id :=
      F.ne (I.mainReg _ (List.getElem_mem hk'))
    simp only [F.main] at hc ⊢
    rw [F.chg_old hne] at hc
    exact I.before k hk' oc hc d hd
  · intro c hc
    rw [F.contains'] at hc
    rw [F.nextChange]
    rcases hc with rfl | hc
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (I.bound c hc) (Nat.le_max_left _ _)

theorem land {st s : FState} {i : ChangeId} (I : Meta st)
    (h : st.land i = some s) : Meta s := by
  obtain ⟨o, ho, hn, hd, rfl⟩ := FState.land_facts h
  have hni : i ∉ st.main.toList := fun hm => by
    rw [(I.mainSet i).2 hm] at hn
    cases hn
  have hdm : ∀ d ∈ o.deps, d ∈ st.main.toList :=
    fun d hm => (I.mainSet d).1 (hd d hm)
  refine ⟨I.ordNodup, I.ordMem, I.chgId, ?_, ?_, ?_, ?_, I.bound⟩
  · show (st.main.push i).toList.Nodup
    rw [Array.toList_push]
    exact List.nodup_append.2 ⟨I.mainNodup, by simp, fun a ha b hb => by
      simp at hb; subst hb; exact fun e => hni (e ▸ ha)⟩
  · intro c
    show (st.mainSet.insert i).contains c = true ↔ c ∈ (st.main.push i).toList
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
      Array.toList_push, List.mem_append, List.mem_singleton, I.mainSet]
    exact ⟨fun h => h.elim (fun he => .inr he.symm) .inl,
      fun h => h.elim .inr (fun he => .inl he.symm)⟩
  · intro c hc
    change c ∈ (st.main.push i).toList at hc
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact I.mainReg c hc
    · rw [Std.HashMap.contains_eq_isSome_getElem?, ho]
      rfl
  · intro k hk oc hc d hdep
    change k < (st.main.push i).toList.length at hk
    change st.changes[(st.main.push i).toList[k]]? = some oc at hc
    change d ∈ (st.main.push i).toList.take k
    simp only [Array.toList_push] at hk hc ⊢
    by_cases hkold : k < st.main.toList.length
    · rw [List.getElem_append_left hkold] at hc
      rw [List.take_append_of_le_length (Nat.le_of_lt hkold)]
      exact I.before k hkold oc hc d hdep
    · have he : k = st.main.toList.length := by
        simp only [List.length_append, List.length_singleton] at hk
        omega
      subst k
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hc
      rw [ho] at hc
      cases hc
      simpa using hdm d hdep

theorem withLog {st : FState} (I : Meta st) (lg : List (Record Cli.Hash)) :
    Meta {st with log := lg} :=
  ⟨I.ordNodup, I.ordMem, I.chgId, I.mainNodup, I.mainSet, I.mainReg, I.before, I.bound⟩

theorem withObjs {st : FState} (I : Meta st) (os : FObjs) : Meta {st with objs := os} :=
  ⟨I.ordNodup, I.ordMem, I.chgId, I.mainNodup, I.mainSet, I.mainReg, I.before, I.bound⟩

theorem replay {st s : FState} {r : Record Cli.Hash} (I : Meta st)
    (h : st.replay r = .ok s) : Meta s := by
  cases r <;> unfold FState.replay at h
  all_goals
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first
      | (cases h; exact withLog (submit I (by assumption)) _)
      | (cases h; exact withLog (land I (by assumption)) _)
      | contradiction

theorem fold : ∀ (rs : List (Record Cli.Hash)) {st s : FState},
    Meta st → rs.foldlM FState.replay st = .ok s → Meta s
  | [], st, s, I, h => by cases h; exact I
  | r :: rs, st, s, I, h => by
    rw [List.foldlM_cons] at h
    cases hr : st.replay r with
    | error e => rw [hr] at h; cases h
    | ok t => rw [hr] at h; exact fold rs (replay I hr) h

theorem load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) : Meta st := by
  obtain ⟨os, rs, _, _, _, hr⟩ := Mochi.Impl.Fast.load_ok h
  exact fold rs (empty os) hr

theorem stored {st : FState} (I : Meta st) {i : ChangeId} {o : CObj}
    (ho : st.changes[i]? = some o) : expandF st o ∈ storeOf st := by
  have hc : st.changes.contains i = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, ho]; rfl
  apply List.mem_filterMap.mpr
  exact ⟨i, (I.ordMem i).2 hc, by rw [ho]; rfl⟩

theorem store_ids {st : FState} (I : Meta st) :
    (storeOf st).map (·.id) = st.storeOrder.toList := by
  have aux : ∀ (xs : List Nat), (∀ i ∈ xs, st.changes.contains i = true) →
      ((xs.filterMap fun i => st.changes[i]?.map (expandF st)).map (·.id)) = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons i xs ih =>
      intro hc
      obtain ⟨o, ho⟩ := FState.get_of_contains (hc i List.mem_cons_self)
      simp only [List.filterMap_cons, ho, Option.map_some, List.map_cons]
      rw [show (expandF st o).id = i from I.chgId i o ho]
      rw [ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))]
  exact aux _ (fun i hi => (I.ordMem i).1 hi)

theorem main_stored {st : FState} (I : Meta st) {i : ChangeId} (hi : i ∈ mainOf st) :
    ∃ c ∈ storeOf st, c.id = i := by
  obtain ⟨o, ho⟩ := FState.get_of_contains (I.mainReg i hi)
  exact ⟨expandF st o, stored I ho, I.chgId i o ho⟩

theorem of_member {st : FState} (I : Meta st) {c : Change R} (hc : c ∈ storeOf st) :
    ∃ o, st.changes[c.id]? = some o ∧ c.deps = o.deps := by
  obtain ⟨i, _, he⟩ := List.mem_filterMap.mp hc
  cases ho : st.changes[i]? with
  | none => simp [ho] at he
  | some o =>
    simp only [ho, Option.map_some, Option.some.injEq] at he
    subst c
    exact ⟨o, by change st.changes[o.id]? = some o; rw [I.chgId i o ho]; exact ho, rfl⟩

theorem before_split {st : FState} (I : Meta st) {pre post : List ChangeId}
    {i : ChangeId} {o : CObj} (hm : mainOf st = pre ++ i :: post)
    (ho : st.changes[i]? = some o) : ∀ d ∈ o.deps, d ∈ pre := by
  have hk : pre.length < st.main.toList.length := by
    change pre.length < (mainOf st).length
    rw [hm]; simp
  have hi : st.main.toList[pre.length] = i := by
    change (mainOf st)[pre.length] = i
    simp [hm]
  have hb := I.before pre.length hk o (by rw [hi]; exact ho)
  simpa [show st.main.toList = pre ++ i :: post from hm] using hb

/-- A loaded store's last landing always has a report, even if its file/tree
contents are conflicted. This is engine success, not an assumed report premise. -/
theorem report {st : FState} {cid : ChangeId} (I : Meta st)
    (hlast : (mainOf st).getLast? = some cid) :
    ∃ r, reportDataOn st cid = .ok r := by
  obtain ⟨pre, hm⟩ := List.getLast?_eq_some_iff.mp hlast
  have hpre : (mainOf st).dropLast = pre := by rw [hm]; simp
  have hnd : (pre ++ [cid]).Nodup := hm ▸ I.mainNodup
  have hmem : cid ∈ mainOf st := by rw [hm]; simp
  obtain ⟨c0, hc0, hid0⟩ := main_stored I hmem
  cases hf : (storeOf st).find? (·.id == cid) with
  | none =>
    have hh := List.find?_eq_none.mp hf c0 hc0
    simp [hid0] at hh
  | some c =>
    have hid : c.id = cid := by simpa using List.find?_some hf
    have hc : c ∈ storeOf st := List.mem_of_find?_eq_some hf
    obtain ⟨o, ho, hdeps⟩ := of_member I hc
    have hids : ((storeOf st).map (·.id)).Nodup := by rw [store_ids I]; exact I.ordNodup
    have hin : ∀ i ∈ pre, ∃ c ∈ storeOf st, c.id = i := by
      intro i hi
      apply main_stored I
      rw [hm]; exact List.mem_append_left _ hi
    have hord : ∀ k (hk : k < pre.length), ∀ c ∈ storeOf st, c.id = pre[k] →
        ∀ d ∈ c.deps, d ∈ pre.take k := by
      intro k hk c hc he d hd
      obtain ⟨oc, hoc, hdc⟩ := of_member I hc
      have hk' : k < st.main.toList.length := by
        change k < (mainOf st).length
        rw [hm]; simp; omega
      have hei : st.main.toList[k] = c.id := by
        change (mainOf st)[k] = c.id
        simpa only [hm, List.getElem_append_left hk] using he.symm
      have hb := I.before k hk' oc (by rw [hei]; exact hoc) d (hdc ▸ hd)
      change d ∈ (mainOf st).take k at hb
      rw [hm, List.take_append_of_le_length (Nat.le_of_lt hk)] at hb
      exact hb
    have hnot : c.id ∉ pre := by
      rw [hid]
      intro hc
      exact (List.nodup_append.mp hnd).2.2 _ hc _ (by simp) rfl
    have hcd : ∀ d ∈ c.deps, d ∈ pre := by
      rw [hid] at ho
      rw [hdeps]
      exact before_split I hm ho
    obtain ⟨r, hr⟩ := landReport_isOk hids (List.nodup_append.mp hnd).1 hin hord hc hnot hcd
    refine ⟨(st, c, r.2), ?_⟩
    simp only [reportDataOn, hlast, ne_eq, not_true_eq_false, ↓reduceIte, hf, hpre, hr]

#print axioms load
#print axioms report
end Mochi.Impl.Agent.LoadedOrder
