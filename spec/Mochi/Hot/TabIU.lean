import Mochi.Hot.TabI
import Mochi.Impl.Agent.LandU

/-!
# The daemon's snapshot, leaving an untouched conflicted file alone

`doSnapshotG` snapshots the base view against the kept table of line ids
(`TabI`, C27-S4), which is right for that view and not for the patched one: the
table says a conflicted file has no lines, and the patched view reads it from
its side. `doSnapshotGU` therefore keeps `snapG` and the table where the patch
is empty -- every landing that leaves nothing alone, so the table's whole point
is untouched -- and otherwise snapshots the patched view with `snapshotBA`,
which reads the view's own lines and needs no table.

* `doSnapshotGU_empty`: empty patch, `doSnapshotG`.
* `doSnapshotGU_eq_U`: the same change object as the client's `doSnapshotU` on
  the same workspace, so the daemon and a local `mochi land` agree.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-- `doSnapshotG` against the view patched at the files the landing leaves alone. -/
def FState.doSnapshotGU (st : FState) (P : SidePatch) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (agent intent : String) (rd : List (List String)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := if P.isEmpty then snapG st tab on v W cid deps ⟨agent, intent⟩ st.nextId rd
    else (v.patchP P).snapshotBA W cid deps ⟨agent, intent⟩ st.nextId rd
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- `doSnapshotGU` for a landing that also sets modes: ONE change carrying both. -/
def FState.doSnapshotGUFolded (st : FState) (P : SidePatch) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (agent intent : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := (if P.isEmpty then snapG st tab on v W cid deps ⟨agent, intent⟩ st.nextId rd
    else (v.patchP P).snapshotBA W cid deps ⟨agent, intent⟩ st.nextId rd).withModeEditsAt st.nextId ms
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- Nothing to fold is `doSnapshotGU` itself. -/
theorem FState.doSnapshotGUFolded_nil (st : FState) (P : SidePatch) (tab : Option TabI) (W : WorkspaceB) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) :
    st.doSnapshotGUFolded P tab W on agent intent rd [] = st.doSnapshotGU P tab W on agent intent rd := by
  unfold FState.doSnapshotGUFolded FState.doSnapshotGU
  simp

/-- **Nothing left alone, the daemon's own snapshot.** -/
theorem doSnapshotGU_empty {P : SidePatch} (h : P.isEmpty = true) (st : FState) (tab : Option TabI)
    (W : WorkspaceB) (on : Option ChangeId) (agent intent : String) (rd : List (List String)) :
    st.doSnapshotGU P tab W on agent intent rd = st.doSnapshotG tab W on agent intent rd := by
  unfold FState.doSnapshotGU FState.doSnapshotG
  simp only [h, ↓reduceIte]
  rfl

/-- **The same change object as the client's**, for any patch. -/
theorem doSnapshotGU_eq_U {st : FState} {tab : Option TabI} (ht : TabIFor st tab) (P : SidePatch)
    (W : WorkspaceB) (on : Option ChangeId) (agent intent : String) (rd : List (List String)) :
    st.doSnapshotGU P tab W on agent intent rd = st.doSnapshotU P W.toW on agent intent rd := by
  unfold FState.doSnapshotGU FState.doSnapshotU
  cases on with
  | none =>
    have ho : (if P.isEmpty then
          snapG st tab none st.headView W st.nextChange st.frontier ⟨agent, intent⟩ st.nextId rd
        else (st.headView.patchP P).snapshotBA W st.nextChange st.frontier ⟨agent, intent⟩ st.nextId rd) =
        (st.headView.patchP P).snapshot W.toW st.nextChange st.frontier ⟨agent, intent⟩ st.nextId rd := by
      rw [← snapshotB_eq, ← snapshotBA_eq]
      split
      · next hE =>
        rw [FView.patchP_empty _ hE]
        exact snapG_none st tab st.headView W st.nextChange st.frontier ⟨agent, intent⟩ st.nextId rd
      · rfl
    simp only [pure_bind, ho]
    rfl
  | some i =>
    by_cases hc : st.mainSet.contains i
    · have ho : (if P.isEmpty then
            snapG st tab (some i) (st.changeView i) W st.nextChange [i] ⟨agent, intent⟩ st.nextId rd
          else ((st.changeView i).patchP P).snapshotBA W st.nextChange [i] ⟨agent, intent⟩ st.nextId rd) =
          ((st.changeView i).patchP P).snapshot W.toW st.nextChange [i] ⟨agent, intent⟩ st.nextId rd := by
        rw [← snapshotB_eq, ← snapshotBA_eq]
        split
        · next hE =>
          rw [FView.patchP_empty _ hE]
          exact snapG_eq ht i W st.nextChange [i] ⟨agent, intent⟩ st.nextId rd
        · rfl
      simp only [hc, ↓reduceIte, pure_bind, ho]
      rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end Mochi.Impl.Fast
