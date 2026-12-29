import Mochi.Impl.Cli
import Mochi.Impl.Proof.BuiltMain

/-!
# Stores built by `mochi` commands

`snapshot_lands` assumes the head view is well formed (`View.OK`): every
line history well formed, every id below `nextId`, no lines at fresh keys.
Here that is proved an invariant of the stores `mochi` itself builds, from an
empty repository, by snapshots (on the head or on a landed change) and
merges. With it, `mochi snapshot` is correct with no hypothesis beyond how the
store was built (`built_snapshot`).

All proved (helpers in `Proof/Built*.lean`).

The step behind `built_ok`: a merged history, in landing order, is still well
formed, because `Hist` only asks each op's own view (the ops in its `past`)
to be clean, and `SpecDenotes` does not depend on the order of the ops.
-/

namespace Mochi.Impl.Cli

/-- Stores reachable by `mochi` commands. -/
inductive Built : State → Prop
  | empty : Built State.empty
  /-- C31-R-modes-fold: ONE numbered change carries the content and the file modes, so the
  invariant has to cover a landing that sets modes. `ms = []` is the plain snapshot
  (`doSnapshotFolded_nil`), recovered as `Built.snapshotPlain` below. -/
  | snapshot {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String} {rd : List (List String)}
      {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
      {acts : List Action} :
      Built st → W.WF → doSnapshotFolded st W on ag it rd ms = .ok (st', acts) → Built st'
  | merge {st : State} {c : ChangeId} {s' : EStore} :
      Built st → st.store.land c = some s' → Built { st with store := s', log := st.log ++ [.land c] }
  | mergeHeads {st st' : State} {ag it : String} {acts : List Action} :
      Built st → doMergeHeads st ag it = .ok (st', acts) → Built st'
  /-- C27-R-modes-land: a change whose only edits are mode changes, the command `mogi import`
  and a landing with modes build. -/
  | chmods {st st' : State} {ag it : String}
      {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action} :
      Built st → doChmods st ops ag it = .ok (st', acts) → Built st'

theorem run_trans {a b c : EStore} (h₁ : EStore.Run a b) (h₂ : EStore.Run b c) : EStore.Run a c := by
  induction h₁ with
  | refl => exact h₂
  | step st _ ih => exact .step st (ih h₂)

theorem doSnapshot_run {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String} {rd : List (List String)}
    {acts : List Action} (h : doSnapshot st W on ag it rd = .ok (st', acts)) :
    EStore.Run st.store st'.store := by
  unfold doSnapshot at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next s hs =>
        split at h
        next => cases h
        next _ v hv =>
          cases h
          have hl : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          exact .step (.submit _ hs) (.step (.land _ hl) (.refl _))
      next => cases h
    next => cases h
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next =>
        split at h
        next s hs =>
          cases h
          exact .step (.submit _ hs) (.refl _)
        next => cases h
      next => cases h
    next => cases h

theorem doSnapshotFolded_run {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String} {rd : List (List String)}
    {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {acts : List Action} (h : doSnapshotFolded st W on ag it rd ms = .ok (st', acts)) :
    EStore.Run st.store st'.store := by
  unfold doSnapshotFolded at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next s hs =>
        split at h
        next => cases h
        next _ v hv =>
          cases h
          have hl : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          exact .step (.submit _ hs) (.step (.land _ hl) (.refl _))
      next => cases h
    next => cases h
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next =>
        split at h
        next s hs =>
          cases h
          exact .step (.submit _ hs) (.refl _)
        next => cases h
      next => cases h
    next => cases h


theorem built_run {st : State} (h : Built st) : EStore.Run EStore.init st.store := by
  induction h with
  | empty => exact .refl _
  | snapshot _ _ hs ih => exact run_trans ih (doSnapshotFolded_run hs)
  | merge _ hl ih => exact run_trans ih (.step (.land _ hl) (.refl _))
  | mergeHeads _ hm ih => exact run_trans ih (BuiltMain.doMergeHeads_run hm)
  | chmods _ hm ih => exact run_trans ih (BuiltMain.doChmods_run hm)

theorem built_ok {st : State} (h : Built st) : st.headView.OK st.nextId := by
  have G : BuiltInv.Good st.store := by
    induction h with
    | empty => exact BuiltInv.good_init
    | snapshot _ hW hs ih => exact BuiltMain.good_snapshotFolded ih hW hs
    | merge _ hl ih => exact BuiltMain.good_merge ih hl
    | mergeHeads _ hm ih => exact BuiltMain.good_mergeHeads ih hm
    | chmods _ hm ih => exact BuiltMain.good_chmods ih hm
  exact BuiltMain.ok_of_good G st.texts

theorem built_change_ok {st : State} (h : Built st) {i : ChangeId} (hi : i ∈ st.store.repo.main) :
    (st.changeView i).OK st.nextId := by
  have G : BuiltInv.Good st.store := by
    clear hi
    induction h with
    | empty => exact BuiltInv.good_init
    | snapshot _ hW hs ih => exact BuiltMain.good_snapshotFolded ih hW hs
    | merge _ hl ih => exact BuiltMain.good_merge ih hl
    | mergeHeads _ hm ih => exact BuiltMain.good_mergeHeads ih hm
    | chmods _ hm ih => exact BuiltMain.good_chmods ih hm
  exact BuiltMain.change_ok_of_good G hi st.texts

/-- **`mochi snapshot`, end to end** : on any store built by
`mochi`, a snapshot of a workspace either reports a hash collision or lands, and the
head then checks out to exactly that workspace. -/
theorem built_snapshot {st : State} (h : Built st) {W : Workspace} (hW : W.WF) (ag it : String)
    (rd : List (List String)) :
    doSnapshot st W none ag it rd = .error "hash collision" ∨
    ∃ st' acts, doSnapshot st W none ag it rd = .ok (st', acts) ∧ Built st' ∧
      ∃ W', checkout st'.headView = some W' ∧ (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup := by
  rcases snapshot_lands (built_run h) (built_ok h) hW ag it rd with hcol | ⟨st', acts, hs, -, hc⟩
  · exact .inl hcol
  · exact .inr ⟨st', acts, hs, .snapshot h hW (by rw [doSnapshotFolded_nil]; exact hs), hc⟩

/-- The workspace check `run` applies before a snapshot. -/
theorem wfB_sound {W : Workspace} (h : wfB W = true) : W.WF := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hn, hne⟩, hp⟩ := h
  refine ⟨hn, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨h1, h2⟩ := hne x hx
    exact ⟨h1, fun n hn' => h2 n hn'⟩
  · rcases hp x hx y hy with h | h
    · have := List.isPrefixOf_iff_prefix.2 hxy
      rw [h] at this; cases this
    · exact h

/-- The plain snapshot as a `Built` step: the folded constructor at `ms = []`
(C31-R-modes-fold). One tower, entered with no modes. -/
theorem Built.snapshotPlain {st st' : State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {acts : List Action} (hb : Built st) (hW : W.WF)
    (hs : doSnapshot st W on ag it rd = .ok (st', acts)) : Built st' :=
  .snapshot hb hW (by rw [doSnapshotFolded_nil]; exact hs)

end Mochi.Impl.Cli
