import Mochi.Impl.Fast.LandKeepsKey

/-! # From the command to the submit

C27-R-spec-family, C1 and C2's assembly. `land_keeps_key` needs
`st.submit (v.snapshot W ..) = some st'`; the command produces
`st.doSnapshot W on ag it rd = .ok (s, acts)`, through `landStore`'s
`Fast.run (.snapshot ..)`. This is the extraction between the two, by unfolding
`doSnapshot` alone -- no refinement hypotheses, so it holds of any state.

The `v` and `deps` it produces are exactly `land_keeps_key`'s correspondence cases:
the head view with `st.frontier`, or the change view at a landed `i` with `[i]`. -/
namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Impl.Cli

/-- **What a `doSnapshot` submitted.** The object it put in the store is the snapshot
of the view its `on` selects, and it was submitted to the state whose objects now hold
it. -/
theorem doSnapshot_submits {st s : FState} {W : Workspace} {on : Option ChangeId}
    {ag it : String} {rd : List (List String)} {acts : List Action}
    (h : st.doSnapshot W on ag it rd = .ok (s, acts)) :
    ∃ v deps objs s0,
      ((on = none ∧ v = st.headView ∧ deps = st.frontier) ∨
        (∃ i, on = some i ∧ st.mainSet.contains i = true ∧ v = st.changeView i ∧ deps = [i]))
      ∧ ({ st with objs } : FState).submit
          (v.snapshot W st.nextChange deps ⟨ag, it⟩ st.nextId rd) = some s0 := by
  unfold FState.doSnapshot at h
  cases hon : on with
  | none =>
    simp only [hon] at h
    cases hput : st.objs.putObj cobjC
        (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) with
    | none => simp [hput] at h
    | some hp =>
      obtain ⟨hh, objs⟩ := hp
      cases hsub : ({ st with objs } : FState).submit
          (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd) with
      | none => simp [hput, hsub] at h
      | some s0 => exact ⟨_, _, objs, s0, Or.inl ⟨rfl, rfl, rfl⟩, hsub⟩
  | some i =>
    simp only [hon] at h
    by_cases hm : st.mainSet.contains i = true
    · simp only [hm, if_pos] at h
      cases hput : st.objs.putObj cobjC
          ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rd) with
      | none => simp [hput] at h
      | some hp =>
        obtain ⟨hh, objs⟩ := hp
        cases hsub : ({ st with objs } : FState).submit
            ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rd) with
        | none => simp [hput, hsub] at h
        | some s0 => exact ⟨_, _, objs, s0, Or.inr ⟨i, rfl, hm, rfl, rfl⟩, hsub⟩
    · have hf : st.mainSet.contains i = false := by simpa using hm
      simp [hf, Except.bind, bind, throw, throwThe, MonadExcept.throw] at h

/-- **`submit` does not read `objs`.** Its body projects only `changes`, `env` and
`treeIds` (`Impl/Fast/Store.lean:299`), so putting the object in the store before
submitting -- which is what `doSnapshot` does -- changes nothing but the result's own
`objs`. This is what lets the command's submit meet `land_keeps_key`'s, which is stated
on `st` itself. -/
theorem submit_objs_update (o : CObj) (st : FState) (objs : FObjs) :
    ({ st with objs } : FState).submit o = (st.submit o).map (fun s => { s with objs }) := by
  unfold FState.submit
  by_cases hc : st.changes.contains o.id = true
  · simp [hc]
  · simp [hc]

#print axioms submit_objs_update
#print axioms doSnapshot_submits
end Mochi.Impl.Fast
