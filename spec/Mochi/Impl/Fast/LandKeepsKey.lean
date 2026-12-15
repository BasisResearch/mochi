import Mochi.Impl.Fast.CliRefine
import Mochi.Impl.Proof.SnapshotKey

/-! # Step 6: the fast landing's change, at one key

C27-R-spec-family. C1 (`resolve_keeps_decided`) and C2 (`land_lands_edits`) both need
to get from the command -- which lands on an `FState` -- to what the workspace's bytes
do, which is proved at the spec layer about `View` and `checkout`. That crossing is
`sim_snapshot` (`Impl/Fast/CliRefine.lean:76`): the change the fast landing submits
EXPANDS to the reference `snapshot` on the corresponding spec view. Composed with
`snapshot_keeps_key` (`Impl/Proof/SnapshotKey.lean`), which reads `snapshot_correct` at
one path, that is the whole of what the two C's were waiting on.

Nothing here is new mathematics: both halves were already proved and this is the
composition, stated once so C1 and C2 share it rather than each crossing on its own. -/
namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Impl.Cli

/-- **The fast landing's change is the reference snapshot, and that snapshot's view
holds the workspace's bytes at every path the workspace had.**

The hypotheses are the refinement's own (`FInv`, `SRel`, `Built`, the texts agreement
and `sim_snapshot`'s view correspondence `hv`), plus `cv.OK` -- which `built_ok`
supplies for a head view -- and `W.WF`. -/
theorem land_keeps_key {st st' : FState} {s : EStore} (hi : FState.FInv st) (hr : FState.SRel st s)
    {cs : Cli.State} (hb : Built cs) (hcs : cs.store = s)
    (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (hW : W.WF) (info : Meta) (rd : List (List String))
    (v : FView) (cv : View) (deps : List ChangeId)
    (hv : (v = st.headView ∧ cv = cs.headView ∧ deps = st.frontier) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i ∧ deps = [i]))
    (hcvOK : cv.OK cs.nextId)
    (hsub : st.submit (v.snapshot W st.nextChange deps info st.nextId rd) = some st')
    (p : List String) (bytes : Bytes) (hp : W.lookup p = some bytes) :
    (v.snapshot W st.nextChange deps info st.nextId rd).expand (st'.base st.nextChange)
        = snapshot cv W cs.nextChange deps info cs.nextId rd
  ∧ ∃ W', checkout (cv.apply (snapshot cv W cs.nextChange deps info cs.nextId rd)) = some W'
        ∧ W'.lookup p = some bytes := by
  refine ⟨FState.sim_snapshot hi hr hb hcs htexts W info rd v cv deps hv hsub, ?_⟩
  exact snapshot_keeps_key hcvOK hW cs.nextChange deps info rd p bytes hp

/-- The head-view instance, where `built_ok` discharges `cv.OK` so a caller landing on
the head needs only the refinement's hypotheses. -/
theorem land_keeps_key_head {st st' : FState} {s : EStore} (hi : FState.FInv st) (hr : FState.SRel st s)
    {cs : Cli.State} (hb : Built cs) (hcs : cs.store = s)
    (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (hW : W.WF) (info : Meta) (rd : List (List String))
    (hsub : st.submit (st.headView.snapshot W st.nextChange st.frontier info st.nextId rd)
      = some st')
    (p : List String) (bytes : Bytes) (hp : W.lookup p = some bytes) :
    ∃ W', checkout (cs.headView.apply
        (snapshot cs.headView W cs.nextChange st.frontier info cs.nextId rd)) = some W'
      ∧ W'.lookup p = some bytes :=
  (land_keeps_key hi hr hb hcs htexts W hW info rd st.headView cs.headView st.frontier
    (Or.inl ⟨rfl, rfl, rfl⟩) (built_ok hb) hsub p bytes hp).2

#print axioms land_keeps_key
#print axioms land_keeps_key_head
end Mochi.Impl.Fast
