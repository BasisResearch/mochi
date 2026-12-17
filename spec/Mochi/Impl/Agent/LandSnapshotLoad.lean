import Mochi.Impl.Agent.FramesBridge
import Mochi.Impl.Fast.Proof.CliIOF
import Mochi.Impl.Fast.LandMainLast
import Mochi.Impl.Agent.LoadedOrder

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- A successful fast snapshot's actual actions reload to its returned state.
The proof uses the codec round trip and the checked object insertion; no
collision assumption or independently supplied state invariant is needed. -/
theorem snapshot_load {o l : Bytes} {st s : FState} {W : Workspace}
    {on : Option ChangeId} {ag it : String} {rd : List (List String)} {acts : List Action}
    (hl : FState.load o l = .ok st)
    (hs : st.doSnapshot W on ag it rd = .ok (s, acts)) :
    FState.load ((⟨o, l⟩ : Disk).performAll acts).objs
      ((⟨o, l⟩ : Disk).performAll acts).log = .ok s := by
  cases on <;> unfold FState.doSnapshot at hs
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none,
      Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hs
    repeat' split at hs
    all_goals try contradiction
    all_goals
      simp only [Except.ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨hst, hacts⟩ := hs
      rw [← hacts, ← hst]
      simp only [performAll_snap]
      apply FState.load_extend hl (by assumption)
      first
      | (rename_i _ hh os hp _ s1 hsub _ v hsland
         have hg := FObjs.getObj_putObj cobjC hp
         simp_all [FState.replay, FState.land_log, bind, Except.bind, pure, Except.pure]
         all_goals split at hsland <;> simp_all [FState.land_log, bind, Option.bind])
      | (rename_i i hmem _ hh os hp _ s1 hsub
         have hg := FObjs.getObj_putObj cobjC hp
         simp_all [FState.replay, FState.land_log, bind, Except.bind, pure, Except.pure])

theorem snapshot_main_none {st s : FState} {W : Workspace} {ag it : String}
    {rd : List (List String)} {acts : List Action}
    (hs : st.doSnapshot W none ag it rd = .ok (s, acts)) :
    s.main = st.main.push st.nextChange := by
  unfold FState.doSnapshot at hs
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at hs
  repeat' split at hs
  all_goals try contradiction
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨hst, hacts⟩ := hs
    rename_i _ hh os hp _ s1 hsub _ v hland
    have hl : s1.land st.nextChange = some v := by
      split at hland <;> simp_all
    rw [← hst]
    change v.main = st.main.push st.nextChange
    simpa only [(submit_facts hsub).main] using land_main_push hl

/-- A successful snapshot on an existing base is ready to land its fresh id.
The original main and the submit checks supply all the needed facts. -/
theorem snapshot_some_ready {st s : FState} {W : Workspace} {i : ChangeId}
    {ag it : String} {rd : List (List String)} {acts : List Action}
    (I : LoadedOrder.Meta st)
    (hs : st.doSnapshot W (some i) ag it rd = .ok (s, acts)) :
    ∃ t, s.land st.nextChange = some t := by
  have hn : st.mainSet.contains st.nextChange = false := by
    by_cases hh : st.mainSet.contains st.nextChange = true
    · have hb := I.bound _ (I.mainReg _ ((I.mainSet _).1 hh))
      exact False.elim (Nat.lt_irrefl st.nextChange hb)
    · simpa using hh
  unfold FState.doSnapshot at hs
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some,
    Bool.false_eq_true, ↓reduceIte] at hs
  repeat' split at hs
  all_goals try contradiction
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨hst, hacts⟩ := hs
    rename_i hmem _ hh os hp _ s1 hsub
    have F := submit_facts hsub
    rw [← hst]
    refine FState.land_some
      (o := (st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rd) ?_ ?_ ?_
    · exact F.chg_new
    · change s1.mainSet.contains st.nextChange = false
      rw [F.mainSet]
      exact hn
    · intro d hd
      change d ∈ [i] at hd
      simp only [List.mem_singleton] at hd
      subst d
      change s1.mainSet.contains i = true
      rw [F.mainSet]
      exact hmem

theorem merge_load {o l : Bytes} {st s : FState} {cid : ChangeId}
    (hl : FState.load o l = .ok st) (hm : st.land cid = some s) :
    FState.load ((⟨o, l⟩ : Disk).performAll (Fast.run (.merge cid) o l [])).objs
      ((⟨o, l⟩ : Disk).performAll (Fast.run (.merge cid) o l [])).log =
        .ok {s with log := st.log ++ [.land cid]} := by
  simp only [Fast.run, hl, hm, performAll_log]
  apply FState.load_extend_log hl
  simp [FState.replay, hm, pure, Except.pure, bind, Except.bind]

#print axioms snapshot_load
#print axioms snapshot_main_none
#print axioms snapshot_some_ready
#print axioms merge_load
end Mochi.Impl.Agent
