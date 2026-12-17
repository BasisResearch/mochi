import Mochi.Impl.Agent.LandSnapshotLoad
import Mochi.Impl.Agent.LandRefusalAssembly

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

theorem snapshot_run_cases {o l : Bytes} {st : FState}
    (hl : FState.load o l = .ok st) (files : List (List String × Bytes))
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) :
    (∃ e, Fast.run (.snapshot dir on ag it rd) o l files = [.err e]) ∨
    ∃ s acts, st.doSnapshot (mkWorkspace files) on ag it rd = .ok (s, acts) ∧
      Fast.run (.snapshot dir on ag it rd) o l files = acts := by
  cases hw : wfB (mkWorkspace files) with
  | false => exact .inl ⟨"the directory is not a valid workspace\n", by simp [Fast.run, hl, hw]⟩
  | true =>
    cases hs : st.doSnapshot (mkWorkspace files) on ag it rd with
    | error e => exact .inl ⟨e ++ "\n", by simp [Fast.run, hl, hw, hs]⟩
    | ok p =>
      obtain ⟨s, acts⟩ := p
      exact .inr ⟨s, acts, rfl, by simp [Fast.run, hl, hw, hs]⟩

theorem land_performAll_append (d : Disk) (a b : List Action) :
    d.performAll (a ++ b) = (d.performAll a).performAll b := by
  exact List.foldl_append

/-- A successful snapshot guard at the coherent entry has a successful report.
This derives all three report checks, rather than assuming any of them. -/
theorem landStore_report {o l : Bytes} {st : FState}
    (hl : FState.load o l = .ok st) (files : List (List String × Bytes))
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (hg : snapAppends ((landStore o l files dir ag it rd on st.nextChange).take 3) = true) :
    ∃ r, reportData ((⟨o, l⟩ : Disk).performAll
        (landStore o l files dir ag it rd on st.nextChange)).objs
      ((⟨o, l⟩ : Disk).performAll
        (landStore o l files dir ag it rd on st.nextChange)).log st.nextChange = .ok r := by
  rcases snapshot_run_cases hl files dir ag it rd on with herr | hsnap
  · obtain ⟨e, he⟩ := herr
    simp [landStore, he, snapAppends] at hg
  · obtain ⟨s1, a1, hs, he⟩ := hsnap
    have hb := doSnapshot_acts hs
    have hl1 := snapshot_load hl hs
    have hstore : landStore o l files dir ag it rd on st.nextChange = a1 ++
        (if on.isSome then Fast.run (.merge st.nextChange)
          ((⟨o, l⟩ : Disk).performAll a1).objs
          ((⟨o, l⟩ : Disk).performAll a1).log [] else []) := by
      simp only [landStore, he, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases on with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hstore
      have hm : (mainOf s1).getLast? = some st.nextChange := by
        change s1.main.toList.getLast? = _
        rw [snapshot_main_none hs]
        simp [Array.toList_push]
      obtain ⟨r, hr⟩ := LoadedOrder.report (LoadedOrder.load hl1) hm
      refine ⟨r, ?_⟩
      rw [hstore]
      simp only [reportData, hl1]
      exact hr
    | some i =>
      simp only [Option.isSome_some, ↓reduceIte] at hstore
      obtain ⟨s2, hland⟩ := snapshot_some_ready (LoadedOrder.load hl) hs
      have hl2 := merge_load hl1 hland
      have hm : (mainOf {s2 with log := s1.log ++ [.land st.nextChange]}).getLast? =
          some st.nextChange := by
        change s2.main.toList.getLast? = _
        rw [land_main_push hland]
        simp [Array.toList_push]
      obtain ⟨r, hr⟩ := LoadedOrder.report (LoadedOrder.load hl2) hm
      refine ⟨r, ?_⟩
      rw [hstore, land_performAll_append]
      simp only [reportData, hl2]
      exact hr

#print axioms landStore_report
end Mochi.Impl.Agent
