import Mochi.Hot.Grow
import Mochi.Impl.Fast.CliRefine
import Mochi.Impl.Agent.FastReport

/-!
# C27-P4: the store as it was after each landing is a twin

Every command appends at most one `land` record, as its last record
(`snapshot`, `merge`, `merge-heads`), or resets the store (`init`), or leaves
its records alone (`recover`, and every command that only reads or fails). So
for a store `d` built by `mochi` commands (`Twin d rd`), the records up to any
`land` record are the whole log of an earlier store built by `mochi` commands,
with fewer objects (`twin_cuts`). The flags table built while loading
(`Hot/BootRows.lean`) uses this to apply what is proved of a twin store to the
state after each landing.
-/

namespace Mochi.Impl.Fast

open Mochi Mochi.Impl Mochi.Impl.Cli

/-- Every `land` record of `recs` is its last. -/
def LandLast (recs : List (Record Cli.Hash)) : Prop :=
  ∀ k i, recs[k]? = some (.land i) → k + 1 = recs.length

/-- The records up to each `land` record of the store `d`'s log are the log of a
store built by `mochi` commands, with objects that are among `d`'s. -/
def Cuts (d : Disk) : Prop :=
  ∀ st, FState.load d.objs d.log = .ok st → ∀ n i, st.log[n]? = some (.land i) →
    ∃ d' rd', Twin d' rd' ∧ ∃ st', FState.load d'.objs d'.log = .ok st' ∧
      st'.log = st.log.take (n + 1) ∧ ∀ h v, st'.objs.get h = some v → st.objs.get h = some v

/-- What a successful load holds: its log is the records, its objects the objects. -/
theorem load_log {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    ∃ os rs, putAll (readFrames o).1 {} = some os ∧ readRecords Codec.bytes l = (some rs, true) ∧
      st.log = rs ∧ st.objs = os := by
  obtain ⟨os, rs, -, hp, hr, hf⟩ := load_ok h
  refine ⟨os, rs, hp, hr, ?_, ?_⟩
  · rw [replays_log rs hf]; rfl
  · rw [(replays_withObjs rs hf (os := ({ (default : FState) with objs := os } : FState).objs)
      (fun _ _ h => h)).2]

theorem load_empty_log {st : FState} (h : FState.load [] [] = .ok st) : st.log = [] := by
  obtain ⟨os, rs, -, hr, hl, -⟩ := load_log h
  have := readRecords_write Codec.bytes ([] : List (Record Cli.Hash))
  have e : writeRecords Codec.bytes ([] : List (Record Cli.Hash)) = [] := rfl
  rw [e, hr] at this
  cases this
  exact hl

theorem cuts_empty {d : Disk} (hd : d = { objs := [], log := [] }) : Cuts d := by
  intro st hl n i hn
  subst hd
  rw [load_empty_log hl] at hn
  simp at hn

theorem mapM_decode_enc : ∀ (recs : List (Record Cli.Hash)),
    (recs.map (Record.codec Codec.bytes).enc).mapM (Record.codec Codec.bytes).decode = some recs
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.mapM_cons, Codec.decode_encode, mapM_decode_enc rs]
    rfl

/-- **A batch appended**: the cuts of the longer store are the old store's, and
the longer store itself when the batch ends with its only `land`. -/
theorem cuts_append {fd d2 rd2 : Disk} {fst : FState} (hl : FState.load fd.objs fd.log = .ok fst)
    (ih : Cuts fd) (t2 : Twin d2 rd2) (xs : List Bytes) (recs : List (Record Cli.Hash))
    (hd : d2 = { objs := fd.objs ++ frames xs, log := fd.log ++ writeRecords Codec.bytes recs })
    (hll : LandLast recs) : Cuts d2 := by
  intro st2 hl2 n i hn
  have ha := load_append hl xs (recs.map (Record.codec Codec.bytes).enc)
  have hw : writeRecords Codec.bytes recs = frames (recs.map (Record.codec Codec.bytes).enc) := rfl
  have hl2' := hl2
  rw [hd] at hl2'
  simp only at hl2'
  rw [hw, ha] at hl2'
  unfold FState.extend at hl2'
  simp only [mapM_decode_enc] at hl2'
  cases hos : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) fst.objs with
  | none => simp [hos] at hl2'
  | some os2 =>
  simp only [hos] at hl2'
  have hlog : st2.log = fst.log ++ recs := replays_log recs (s := { fst with objs := os2 }) hl2'
  have hobj : st2.objs = os2 := (replays_withObjs recs hl2' (os := os2) (fun _ _ h => h)).2
  have hsub : ∀ h v, fst.objs.get h = some v → st2.objs.get h = some v := by
    rw [hobj]; exact foldPut_mono xs hos
  by_cases hn1 : n < fst.log.length
  · have hn' : fst.log[n]? = some (.land i) := by
      rw [hlog, List.getElem?_append_left hn1] at hn; exact hn
    obtain ⟨d', rd', t', st', hl', hlg, hob⟩ := ih fst hl n i hn'
    refine ⟨d', rd', t', st', hl', ?_, fun h v hv => hsub h v (hob h v hv)⟩
    rw [hlg, hlog, List.take_append_of_le_length (by omega)]
  · have hk : (recs[n - fst.log.length]?) = some (.land i) := by
      rw [hlog, List.getElem?_append_right (by omega)] at hn; exact hn
    have := hll _ _ hk
    refine ⟨d2, rd2, t2, st2, hl2, ?_, fun _ _ h => h⟩
    rw [List.take_of_length_le (by rw [hlog, List.length_append]; omega)]

end Mochi.Impl.Fast

namespace Mochi.Impl.Fast

open Mochi Mochi.Impl Mochi.Impl.Cli

theorem frames_one (b : Bytes) : frames [b] = frame b := by simp [frames]

theorem doSnapshot_shape {st s : FState} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {acts : List Action} (h : st.doSnapshot W on ag it rd = .ok (s, acts)) :
    ∃ b recs m, acts = [.append objFile (frames [b]), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      LandLast recs := by
  unfold FState.doSnapshot at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         refine ⟨_, _, _, by rw [frames_one], ?_⟩
         intro k i hk
         rcases k with _ | _ | k <;> simp at hk ⊢)
  | some j =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         refine ⟨_, _, _, by rw [frames_one], ?_⟩
         intro k i hk
         rcases k with _ | k <;> simp at hk ⊢)

theorem doSnapshotFolded_shape {st s : FState} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {acts : List Action} (h : st.doSnapshotFolded W on ag it rd ms = .ok (s, acts)) :
    ∃ b recs m, acts = [.append objFile (frames [b]), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      LandLast recs := by
  unfold FState.doSnapshotFolded at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         refine ⟨_, _, _, by rw [frames_one], ?_⟩
         intro k i hk
         rcases k with _ | _ | k <;> simp at hk ⊢)
  | some j =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         refine ⟨_, _, _, by rw [frames_one], ?_⟩
         intro k i hk
         rcases k with _ | k <;> simp at hk ⊢)

theorem doMergeHeads_shape {st s : FState} {ag it : String} {acts : List Action}
    (h : st.doMergeHeads ag it = .ok (s, acts)) :
    ∃ b recs m, acts = [.append objFile (frames [b]), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      LandLast recs := by
  unfold FState.doMergeHeads at h
  simp only [pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl⟩ := h
       refine ⟨_, _, _, by rw [frames_one], ?_⟩
       intro k i hk
       rcases k with _ | _ | k <;> simp at hk ⊢)

/-- The same for a mode change (C27-R-modes-land): two appends and a line of output, the last
record a landing. -/
theorem doChmods_shape {st s : FState} {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {ag it : String} {acts : List Action} (h : st.doChmods ops ag it = .ok (s, acts)) :
    ∃ b recs m, acts = [.append objFile (frames [b]), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      LandLast recs := by
  unfold FState.doChmods at h
  simp only [pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl⟩ := h
       refine ⟨_, _, _, by rw [frames_one], ?_⟩
       intro k i hk
       rcases k with _ | _ | k <;> simp at hk ⊢)

theorem cuts_quiet {fd : Disk} (ih : Cuts fd) {acts : List Action} (h : ∀ a ∈ acts, a.quiet = true) :
    Cuts (fd.performAll acts) := by
  rw [performAll_quiet fd acts h]; exact ih

theorem quiet_err (e : String) : ∀ a ∈ [Action.err e], a.quiet = true := fun a ha => by
  simp at ha; subst ha; rfl

/-- **Every landing's cut of a store built by `mochi` commands is one.** -/
theorem twin_cuts {d rd : Disk} (h : Twin d rd) : Cuts d := by
  induction h with
  | init fd rd => exact cuts_empty (init_disk fd)
  | @cmd fd rd c files ht hf hr ih =>
    have t2 := Twin.cmd c files ht hf hr
    obtain ⟨fst, -, hl, -⟩ := Mochi.Impl.Agent.twin_inv ht
    cases c with
    | init => exact cuts_empty (init_disk' fd files)
    | recover =>
      obtain ⟨ps, rs, h1, -, h3, -⟩ := FState.load_ok hl
      have ht' : (readFrames fd.log).2 = [] := by
        unfold readRecords at h3
        simp only [Prod.mk.injEq] at h3
        exact List.isEmpty_iff.1 h3.2
      have hd : fd.performAll (Fast.run .recover fd.objs fd.log files) =
          { objs := frames ps, log := frames (readFrames fd.log).1 } := by
        simp [Fast.run, h1, Disk.performAll, Disk.perform, say, objFile_ne_logFile]
      have he : FState.load (fd.performAll (Fast.run .recover fd.objs fd.log files)).objs
          (fd.performAll (Fast.run .recover fd.objs fd.log files)).log = FState.load fd.objs fd.log := by
        rw [hd]
        apply FState.load_congr
        · rw [readFrames_frames, h1]
        · rw [readFrames_frames, ← ht']
      intro st hl2
      rw [he] at hl2
      exact ih st hl2
    | snapshot dir on ag it rs =>
      have ef : Fast.run (.snapshot dir on ag it rs) fd.objs fd.log files =
          if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
          match fst.doSnapshot (mkWorkspace files) on ag it rs with
          | .ok (_, acts) => acts
          | .error e => [.err (e ++ "\n")] := by
        simp only [Fast.run, hl]; try rfl
      by_cases hw : wfB (mkWorkspace files) = true
      · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ef
        cases hs : fst.doSnapshot (mkWorkspace files) on ag it rs with
        | error e =>
          rw [hs] at ef; dsimp only at ef
          rw [ef]; exact cuts_quiet ih (quiet_err _)
        | ok p =>
          obtain ⟨s, acts⟩ := p
          rw [hs] at ef; dsimp only at ef
          obtain ⟨b, recs, m, rfl, hll⟩ := doSnapshot_shape hs
          exact cuts_append hl ih t2 [b] recs (by rw [ef, performAll_snap]) hll
      · simp only [hw, Bool.not_false, ↓reduceIte] at ef
        rw [ef]; exact cuts_quiet ih (quiet_err _)
    | mergeHeads ag it =>
      have ef : Fast.run (.mergeHeads ag it) fd.objs fd.log files =
          match fst.doMergeHeads ag it with
          | .ok (_, acts) => acts
          | .error e => [.err (e ++ "\n")] := by
        simp only [Fast.run, hl]; try rfl
      cases hs : fst.doMergeHeads ag it with
      | error e =>
        rw [hs] at ef; dsimp only at ef
        rw [ef]; exact cuts_quiet ih (quiet_err _)
      | ok p =>
        obtain ⟨s, acts⟩ := p
        rw [hs] at ef; dsimp only at ef
        obtain ⟨b, recs, m, rfl, hll⟩ := doMergeHeads_shape hs
        exact cuts_append hl ih t2 [b] recs (by rw [ef, performAll_snap]) hll
    | chmods ag it ops =>
      have ef : Fast.run (.chmods ag it ops) fd.objs fd.log files =
          match fst.doChmods ops ag it with
          | .ok (_, acts) => acts
          | .error e => [.err (e ++ "\n")] := by
        simp only [Fast.run, hl]; try rfl
      cases hs : fst.doChmods ops ag it with
      | error e =>
        rw [hs] at ef; dsimp only at ef
        rw [ef]; exact cuts_quiet ih (quiet_err _)
      | ok p =>
        obtain ⟨s, acts⟩ := p
        rw [hs] at ef; dsimp only at ef
        obtain ⟨b, recs, m, rfl, hll⟩ := doChmods_shape hs
        exact cuts_append hl ih t2 [b] recs (by rw [ef, performAll_snap]) hll
    | log =>
      have ef : Fast.run .log fd.objs fd.log files = fst.showLog := by simp only [Fast.run, hl]
      rw [ef]; exact cuts_quiet ih (fshowLog_quiet fst)
    | «show» at_ p =>
      cases at_ with
      | none =>
        have ef : Fast.run (.show none p) fd.objs fd.log files = FState.showView fst.headView p := by
          simp only [Fast.run, hl]
        rw [ef]; exact cuts_quiet ih (fshowView_quiet _ _)
      | some i =>
        have ef : Fast.run (.show (some i) p) fd.objs fd.log files =
            if fst.mainSet.contains i then FState.showView (fst.changeView i) p
            else [.err s!"change {i} has not landed\n"] := by
          simp only [Fast.run, hl]
        rw [ef]
        split
        · exact cuts_quiet ih (fshowView_quiet _ _)
        · exact cuts_quiet ih (quiet_err _)
    | merge c =>
      have ef : Fast.run (.merge c) fd.objs fd.log files = match fst.land c with
          | some _ => [.append logFile (writeRecords Codec.bytes [.land c]), say s!"change {c} landed\n"]
          | none => [.err s!"cannot land change {c}\n"] := by
        simp only [Fast.run, hl]; try rfl
      cases hland : fst.land c with
      | none =>
        rw [hland] at ef; dsimp only at ef
        rw [ef]; exact cuts_quiet ih (quiet_err _)
      | some st' =>
        rw [hland] at ef; dsimp only at ef
        refine cuts_append hl ih t2 [] [.land c] ?_ ?_
        · rw [ef, performAll_log]; simp [frames]
        · intro k i hk; rcases k with _ | k <;> simp at hk ⊢

end Mochi.Impl.Fast
