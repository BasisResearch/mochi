import Mochi.Impl.Fast.Proof.CliTwin

/-!
# The fast `mochi` refines the proved one

**Expansion.** A fast store keeps pasts implicit. `FState.base st c p` is the
past every op of change `c` at key `p` starts from: the sorted ids of the ops
at `p` in `c`'s strict ancestors. `expandChange` rebuilds the reference
change (as `snapshot` builds it, `sortIds`), `exLine` a line op, `absRC` a
snapshot.

**Simulation** (`SRel`): the reference store has the expanded changes, the
same landing log, and at every key the abstraction of the fast head and of
every fast change snapshot. `FInv` is the fast store's own bookkeeping
(canonical snapshots, faithful expansion, unique ids, the `headIs` shortcut),
established from empty and kept by every step.

Theorems:

* `sim_submit`, `sim_land`: each fast step is the reference step on the
  related stores (a submitted change's op ids must be fresh, as `snapshot`
  makes them).
* `sim_snapshot`, `sim_checkout`: on related stores of a store `Built` by
  `mochi`, the fast snapshot change expands to the reference one, and the fast
  checkout is the reference checkout.
* `twin_outputs`: on any sequence of commands, as long as neither side reports
  a hash collision (the two sides store differently encoded objects), the fast
  `mochi` prints exactly what the proved `mochi` prints. With `reach_built`,
  `built_snapshot` and `show_file`, every guarantee of the reference holds for
  the fast executable.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

namespace FState

/-! The definitions (`lineIds`, `base`, `exLine`, `expandChange`, `absRC`, `SRel`,
`absView`) are in `Fast/Proof/StoreDefs.lean`. -/

/-- The fast store's bookkeeping: `FState.Inv` (`Fast/Proof/StoreInv.lean`). -/
def FInv (st : FState) : Prop := st.Inv

theorem finv_empty : FInv default := inv_empty

theorem srel_empty : SRel default EStore.init := srel_init

theorem sim_submit {st st' : FState} {s : EStore} {o : CObj} (hi : FInv st) (hr : SRel st s)
    (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) (hnd : (o.edits.map CEdit.id).Nodup)
    (hdeps : ∀ d ∈ o.deps, st.changes.contains d)
    (h : st.submit o = some st') :
    FInv st' ∧ ∃ s', s.submit (st'.expandChange o) = some s' ∧ SRel st' s' :=
  sim_submit_core hi hr hfresh hnd hdeps h

theorem sim_land {st st' : FState} {s : EStore} {i : ChangeId} (hi : FInv st) (hr : SRel st s)
    (hrun : EStore.Run EStore.init s) (h : st.land i = some st') :
    FInv st' ∧ ∃ s', s.land i = some s' ∧ SRel st' s' :=
  sim_land_core hi hr hrun h

theorem sim_land_none {st : FState} {s : EStore} {i : ChangeId} (hi : FInv st) (hr : SRel st s)
    (h : st.land i = none) : s.land i = none :=
  sim_land_none_core hi hr h

theorem sim_checkout_head {st : FState} {s : EStore} (hi : FInv st) (hr : SRel st s) :
    st.headView.checkout = checkout (st.absView st.headView) :=
  hi.checkout_eq rfl fun f => hi.head_fok (fileKey f)

theorem sim_checkout_change {st : FState} {s : EStore} (hi : FInv st) (hr : SRel st s) (i : ChangeId) :
    (st.changeView i).checkout = checkout (st.absView (st.changeView i)) :=
  hi.checkout_eq rfl fun f => hi.snap_fok i (fileKey f)

/-- On a store built by `mochi`, the fast snapshot change expands to the
reference one (the sorted view ids at each key are `FState.base`, by
coverage). -/
theorem sim_snapshot {st : FState} {s : EStore} (hi : FInv st) (hr : SRel st s)
    {cs : Cli.State} (hb : Built cs) (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (W : Workspace) (info : Meta) (rd : List (List String)) (v : FView) (cv : View) (deps : List ChangeId)
    (hv : (v = st.headView ∧ cv = cs.headView ∧ deps = st.frontier) ∨
      (∃ i ∈ st.main.toList, v = st.changeView i ∧ cv = cs.changeView i ∧ deps = [i]))
    {st' : FState} (hsub : st.submit (v.snapshot W st.nextChange deps info st.nextId rd) = some st') :
    (v.snapshot W st.nextChange deps info st.nextId rd).expand (st'.base st.nextChange) =
      snapshot cv W cs.nextChange deps info cs.nextId rd :=
  sim_snapshot_core hi hr hb hcs htexts W info rd v cv deps hv hsub

end FState

/-- Fast and proved repositories built by the same commands, with no hash
collision reported on either side. -/
inductive Twin : Disk → Disk → Prop
  | init (fd rd : Disk) :
      Twin (fd.performAll (Fast.run .init fd.objs fd.log [])) (rd.performAll (Cli.run .init rd.objs rd.log []))
  | cmd {fd rd : Disk} (c : Cmd) (files : List (List String × Bytes)) : Twin fd rd →
      Action.err "hash collision\n" ∉ Fast.run c fd.objs fd.log files →
      Action.err "hash collision\n" ∉ Cli.run c rd.objs rd.log files →
      Twin (fd.performAll (Fast.run c fd.objs fd.log files)) (rd.performAll (Cli.run c rd.objs rd.log files))

/-- What a command prints. -/
def outputs (acts : List Action) : List Action := acts.filter fun a => match a with
  | .out _ | .err _ => true
  | _ => false

/-- **The fast `mochi` prints exactly what the proved `mochi` prints.** -/
theorem twin_outputs {fd rd : Disk} (h : Twin fd rd) (c : Cmd) (files : List (List String × Bytes))
    (hf : Action.err "hash collision\n" ∉ Fast.run c fd.objs fd.log files)
    (hr : Action.err "hash collision\n" ∉ Cli.run c rd.objs rd.log files) :
    outputs (Fast.run c fd.objs fd.log files) = outputs (Cli.run c rd.objs rd.log files) := by
  have hinv : TwinInv fd rd := by
    clear hf hr
    induction h with
    | init fd rd => exact twinInv_init fd rd
    | cmd c files _ hf hr ih => exact (twinStep ih c files hf hr).2
  exact (twinStep hinv c files hf hr).1

/-- The twin of a fast repository is a repository built by `mochi`. -/
theorem twin_reach {fd rd : Disk} (h : Twin fd rd) : Reach rd := by
  induction h with
  | init fd rd => exact .init rd
  | cmd c files _ _ _ ih => exact .cmd c files ih

end Mochi.Impl.Fast
