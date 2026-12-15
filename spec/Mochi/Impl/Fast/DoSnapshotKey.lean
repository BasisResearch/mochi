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

/-- **C1 and C2's core, composed: a landing command keeps the workspace's bytes at
every path the workspace had.** The command is `doSnapshot`, which is what `landStore`
reaches through `Fast.run (.snapshot ..)`; the conclusion is at the spec layer, where
the workspace's content is proved about.

The bookkeeping this closes: `doSnapshot` reports a landed base as
`st.mainSet.contains i = true` while `land_keeps_key`'s correspondence wants
`i ∈ st.main.toList`, and the two are the same by `FState.Inv`'s own `mainSet` field
(`Impl/Fast/Proof/StoreInv.lean:83`). `submit_objs_update` carries the command's
submit, which happens after `putObj`, back to the plain `st.submit` the refinement is
stated on. -/
theorem doSnapshot_keeps_key {st s : FState} {sp : EStore} (hi : FState.FInv st)
    (hr : FState.SRel st sp) {cs : Cli.State} (hb : Built cs) (hcs : cs.store = sp)
    (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    {W : Workspace} (hW : W.WF) {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {acts : List Action}
    (h : st.doSnapshot W on ag it rd = .ok (s, acts))
    (cv : View) (hcvOK : cv.OK cs.nextId)
    (hhead : on = none → cv = cs.headView) (hchange : ∀ i, on = some i → cv = cs.changeView i)
    (p : List String) (bytes : Bytes) (hp : W.lookup p = some bytes) :
    ∃ deps W', checkout (cv.apply (snapshot cv W cs.nextChange deps ⟨ag, it⟩ cs.nextId rd))
        = some W' ∧ W'.lookup p = some bytes := by
  obtain ⟨v, deps, objs, s0, hcase, hsub⟩ := doSnapshot_submits h
  rw [submit_objs_update] at hsub
  obtain ⟨st', hst', -⟩ := Option.map_eq_some_iff.1 hsub
  refine ⟨deps, ?_⟩
  rcases hcase with ⟨hon, hv, hd⟩ | ⟨i, hon, hm, hv, hd⟩
  · subst hv
    subst hd
    exact (land_keeps_key hi hr hb hcs htexts W hW ⟨ag, it⟩ rd st.headView cv st.frontier
      (Or.inl ⟨rfl, hhead hon, rfl⟩) hcvOK hst' p bytes hp).2
  · subst hv
    subst hd
    exact (land_keeps_key hi hr hb hcs htexts W hW ⟨ag, it⟩ rd (st.changeView i) cv [i]
      (Or.inr ⟨i, (hi.mainSet i).1 hm, rfl, hchange i hon, rfl⟩) hcvOK hst' p bytes hp).2

#print axioms doSnapshot_keeps_key

#print axioms submit_objs_update
#print axioms doSnapshot_submits
end Mochi.Impl.Fast
