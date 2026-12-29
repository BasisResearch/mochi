import Mochi.Impl.CliInv
import Mochi.Impl.Proof.CliIO

/-!
# What `mochi` does to the files on disk

The shell performs `Action`s on two files. `Disk.perform` is that effect, as a
pure function: an append concatenates, a write replaces, everything else
leaves the files alone. This is the shell's contract (`docs/TCB.md`), not an
assumption about the core.

Theorems:

* `load_snapshot`, `load_merge`, `load_init`: after the shell performs the
  actions of a command, loading the files gives exactly the state the command
  computed in memory (the log replays to the same store).
* `reach_built`: every pair of files produced by `mochi` commands from
  `mochi init` loads to a store `Built` by those commands, so `built_snapshot`
  applies to what is on disk.
* `show_file`: `mochi show PATH` prints exactly the bytes checkout gives the
  file at `PATH`.
-/

namespace Mochi.Impl.Cli

structure Disk where
  objs : Bytes
  log : Bytes

/-- The shell's effect on the repository files. -/
def Disk.perform (d : Disk) : Action → Disk
  | .append f b => if f = objFile then { d with objs := d.objs ++ b }
      else if f = logFile then { d with log := d.log ++ b } else d
  | .write f b => if f = objFile then { d with objs := b }
      else if f = logFile then { d with log := b } else d
  | _ => d

def Disk.performAll (d : Disk) (acts : List Action) : Disk := acts.foldl Disk.perform d

def Disk.load (d : Disk) : Except String State := Cli.load d.objs d.log

theorem objFile_ne_logFile : (logFile = objFile) = False := by
  simp [logFile, objFile]

theorem performAll_snap (d : Disk) (x y : Bytes) (s : String) :
    d.performAll [.append objFile x, .append logFile y, say s] =
      { objs := d.objs ++ x, log := d.log ++ y } := by
  simp [Disk.performAll, Disk.perform, say, objFile_ne_logFile]

theorem performAll_log (d : Disk) (y : Bytes) (s : String) :
    d.performAll [.append logFile y, say s] = { d with log := d.log ++ y } := by
  simp [Disk.performAll, Disk.perform, say, objFile_ne_logFile]

theorem load_init (d : Disk) : (d.performAll (run .init d.objs d.log [])).load = .ok State.empty := by
  have : d.performAll (run .init d.objs d.log []) = { objs := [], log := [] } := by
    simp [run, Disk.performAll, Disk.perform, say, objFile_ne_logFile]
  rw [this]
  exact load_of (ps := []) (rs := []) readFrames_nil rfl
    (by have := readRecords_write Codec.bytes ([] : List (Record Hash)); exact this) rfl

theorem load_snapshot {d : Disk} {st st' : State} {W : Workspace} {on : Option ChangeId}
    {ag it : String} {acts : List Action} (hl : d.load = .ok st)
    (hs : doSnapshot st W on ag it rd = .ok (st', acts)) : (d.performAll acts).load = .ok st' := by
  unfold doSnapshot at hs
  have hl' : load d.objs d.log = .ok st := hl
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at hs
    split at hs
    next h objs hput =>
      split at hs
      next s hs1 =>
        split at hs
        next => cases hs
        next _ v hv =>
          have hland : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          cases hs
          simp only [Disk.load, performAll_snap]
          refine load_extend hl' hput ?_
          simp [replay, ObjStore.getObj_putObj objHash changeObjC hput, hs1, hland, bind,
            Except.bind, pure, Except.pure]
      next => cases hs
    next => cases hs
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte] at hs
    split at hs
    next =>
      split at hs
      next h objs hput =>
        split at hs
        next s hs1 =>
          cases hs
          simp only [Disk.load, performAll_snap]
          refine load_extend hl' hput ?_
          simp [replay, ObjStore.getObj_putObj objHash changeObjC hput, hs1, bind,
            Except.bind, pure, Except.pure]
        next => cases hs
      next => cases hs
    next => cases hs

theorem load_snapshotFolded {d : Disk} {st st' : State} {W : Workspace} {on : Option ChangeId}
    {ag it : String} {acts : List Action} (hl : d.load = .ok st)
    {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    (hs : doSnapshotFolded st W on ag it rd ms = .ok (st', acts)) : (d.performAll acts).load = .ok st' := by
  unfold doSnapshotFolded at hs
  have hl' : load d.objs d.log = .ok st := hl
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at hs
    split at hs
    next h objs hput =>
      split at hs
      next s hs1 =>
        split at hs
        next => cases hs
        next _ v hv =>
          have hland : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          cases hs
          simp only [Disk.load, performAll_snap]
          refine load_extend hl' hput ?_
          simp [replay, ObjStore.getObj_putObj objHash changeObjC hput, hs1, hland, bind,
            Except.bind, pure, Except.pure]
      next => cases hs
    next => cases hs
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte] at hs
    split at hs
    next =>
      split at hs
      next h objs hput =>
        split at hs
        next s hs1 =>
          cases hs
          simp only [Disk.load, performAll_snap]
          refine load_extend hl' hput ?_
          simp [replay, ObjStore.getObj_putObj objHash changeObjC hput, hs1, bind,
            Except.bind, pure, Except.pure]
        next => cases hs
      next => cases hs
    next => cases hs

theorem load_merge {d : Disk} {st : State} {c : ChangeId} {s' : EStore} (hl : d.load = .ok st)
    (hc : st.store.land c = some s') :
    (d.performAll (run (.merge c) d.objs d.log [])).load =
      .ok { st with store := s', log := st.log ++ [.land c] } := by
  have hl' : load d.objs d.log = .ok st := hl
  simp only [run, hl', hc, performAll_log]
  apply load_extend_log hl'
  simp [replay, hc, bind, Except.bind, pure, Except.pure]

theorem load_mergeHeads {d : Disk} {st st' : State} {ag it : String} {acts : List Action}
    (hl : d.load = .ok st) (h : doMergeHeads st ag it = .ok (st', acts)) : (d.performAll acts).load = .ok st' := by
  obtain ⟨hh, objs, s1, hput, hs1, hl2, hst, rfl⟩ := BuiltMain.doMergeHeads_eq h
  have hl' : load d.objs d.log = .ok st := hl
  simp only [Disk.load, performAll_snap]
  refine load_extend hl' hput ?_
  rw [hst]
  have hg := ObjStore.getObj_putObj objHash changeObjC hput
  simp only [BuiltMain.mhObj] at hs1 hg
  simp [replay, hg, hs1, hl2, bind, Except.bind, pure, Except.pure, BuiltMain.mhObj]

/-- The same for a mode change (C27-R-modes-land). -/
theorem load_chmods {d : Disk} {st st' : State}
    {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {ag it : String}
    {acts : List Action} (hl : d.load = .ok st) (h : doChmods st ops ag it = .ok (st', acts)) :
    (d.performAll acts).load = .ok st' := by
  obtain ⟨hh, objs, s1, hput, hs1, hl2, hst, rfl⟩ := BuiltMain.doChmods_eq h
  have hl' : load d.objs d.log = .ok st := hl
  simp only [Disk.load, performAll_snap]
  refine load_extend hl' hput ?_
  rw [hst]
  have hg := ObjStore.getObj_putObj objHash changeObjC hput
  simp only [BuiltMain.chObj] at hs1 hg
  simp [replay, hg, hs1, hl2, bind, Except.bind, pure, Except.pure, BuiltMain.chObj]

/-- Files reachable by running `mochi` commands after `mochi init`. -/
inductive Reach : Disk → Prop
  | init (d : Disk) : Reach (d.performAll (run .init d.objs d.log []))
  | cmd {d : Disk} (cmd : Cmd) (files : List (List String × Bytes)) :
      Reach d → Reach (d.performAll (run cmd d.objs d.log files))

/-- Actions that leave the repository files alone. -/
def Action.quiet : Action → Bool
  | .append .. => false
  | .write .. => false
  | _ => true

theorem performAll_quiet : ∀ (d : Disk) (acts : List Action), (∀ a ∈ acts, a.quiet = true) →
    d.performAll acts = d
  | _, [], _ => rfl
  | d, a :: acts, h => by
    have ha := h a (List.mem_cons_self ..)
    have : d.perform a = d := by
      cases a <;> simp_all [Action.quiet, Disk.perform]
    simp only [Disk.performAll, List.foldl_cons, this]
    exact performAll_quiet d acts fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem showView_quiet (v : View) (p : Option String) : ∀ a ∈ showView v p, a.quiet = true := by
  intro a ha
  unfold showView at ha
  simp only at ha
  split at ha
  · simp_all [say, Action.quiet]
  · split at ha
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      split <;> rfl
    · split at ha
      · simp_all [Action.quiet]
      · split at ha <;> simp_all [Action.quiet]

theorem showLog_quiet (st : State) : ∀ a ∈ showLog st, a.quiet = true := by
  intro a ha
  unfold showLog at ha
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 ha
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  rfl

theorem reach_built {d : Disk} (h : Reach d) : ∃ st, d.load = .ok st ∧ Built st := by
  induction h with
  | init d => exact ⟨_, load_init d, .empty⟩
  | @cmd d cmd files _ ih =>
    obtain ⟨st, hl, hb⟩ := ih
    have hl' : load d.objs d.log = .ok st := hl
    have quiet : ∀ acts : List Action, (∀ a ∈ acts, a.quiet = true) →
        ∃ st, (d.performAll acts).load = .ok st ∧ Built st := fun acts hq =>
      ⟨st, by rw [performAll_quiet d acts hq]; exact hl, hb⟩
    have err : ∀ e, ∃ st, (d.performAll [.err e]).load = .ok st ∧ Built st := fun e =>
      quiet _ (by simp [Action.quiet])
    cases cmd with
    | init => exact ⟨_, load_init _, .empty⟩
    | recover =>
      refine ⟨st, ?_, hb⟩
      obtain ⟨ps, rs, h1, -, h3, -⟩ := load_ok hl'
      have ht : (readFrames d.log).2 = [] := by
        unfold readRecords at h3
        simp only [Prod.mk.injEq] at h3
        exact List.isEmpty_iff.1 h3.2
      have hd : d.performAll (run .recover d.objs d.log files) =
          { objs := frames ps, log := frames (readFrames d.log).1 } := by
        simp [run, h1, Disk.performAll, Disk.perform, say, objFile_ne_logFile]
      rw [hd, Disk.load, ← hl']
      apply load_congr
      · rw [readFrames_frames, h1]
      · rw [readFrames_frames, ← ht]
    | snapshot dir on ag it =>
      simp only [run, hl']
      split
      · exact err _
      · next hw =>
        split
        · next st' acts hs =>
          exact ⟨st', load_snapshot hl hs,
            Built.snapshotPlain hb (wfB_sound (by simpa using hw)) hs⟩
        · exact err _
    | log =>
      simp only [run, hl']
      exact quiet _ (showLog_quiet st)
    | «show» at_ p =>
      cases at_ with
      | none =>
        simp only [run, hl']
        exact quiet _ (showView_quiet _ _)
      | some i =>
        simp only [run, hl']
        split
        · exact quiet _ (showView_quiet _ _)
        · exact err _
    | merge c =>
      cases hc : st.store.land c with
      | none =>
        simp only [run, hl', hc]
        exact err _
      | some s' => exact ⟨_, load_merge hl hc, .merge hb hc⟩
    | mergeHeads ag it =>
      simp only [run, hl']
      split
      · next st' acts hm => exact ⟨st', load_mergeHeads hl hm, .mergeHeads hb hm⟩
      · exact err _
    | chmods ag it ops =>
      simp only [run, hl']
      split
      · next st' acts hm => exact ⟨st', load_chmods hl hm, .chmods hb hm⟩
      · exact err _

theorem find_mapM {α : Type} (F : α × List String → Option (List String × Bytes))
    (L : List (α × List String)) (hF : ∀ x y, F x = some y → y.1 = x.2) :
    ∀ {W : Workspace}, L.mapM F = some W → (W.map (pathStr ·.1)).Nodup →
      ∀ {p : List String} {b : Bytes}, (p, b) ∈ W →
        ∃ x, L.find? (fun x => pathStr x.2 == pathStr p) = some x ∧ F x = some (p, b) := by
  induction L with
  | nil =>
    intro W hW _ p b hp
    cases hW
    cases hp
  | cons x L ih =>
    intro W hW hn p b hp
    simp only [List.mapM_cons, bind, Option.bind, pure] at hW
    split at hW
    · cases hW
    · next y hy =>
      simp only at hW
      split at hW
      · cases hW
      · next W' hW' =>
        cases hW
        have hy1 := hF x y hy
        simp only [List.map_cons, List.nodup_cons] at hn
        rw [List.find?_cons]
        by_cases hx : (pathStr x.2 == pathStr p) = true
        · rw [hx]
          refine ⟨x, rfl, ?_⟩
          rcases List.mem_cons.1 hp with he | he
          · rw [hy, he]
          · exfalso
            apply hn.1
            rw [hy1, (beq_iff_eq.1 hx)]
            exact List.mem_map_of_mem (f := (pathStr ·.1)) he
        · simp only [Bool.not_eq_true] at hx
          rw [hx]
          rcases List.mem_cons.1 hp with he | he
          · subst he
            simp only at hy1
            subst hy1
            simp at hx
          · exact ih hW' hn.2 he

/-- `mochi show PATH` prints the file's bytes as checked out. -/
theorem show_file {v : View} {W : Workspace} (hc : checkout v = some W)
    (hn : (W.map (pathStr ·.1)).Nodup) {p : List String} {b : Bytes} (hp : (p, b) ∈ W) :
    showView v (some (pathStr p)) = [.out b] := by
  unfold checkout at hc
  unfold showView
  simp only [bind, Option.bind] at hc ⊢
  split at hc
  · cases hc
  · next t ht =>
    rw [ht]
    simp only at hc ⊢
    obtain ⟨⟨f, q⟩, hfind, hF⟩ := find_mapM _ _ (fun x y hxy => by
      try simp only [bind, Option.bind] at hxy
      split at hxy
      · cases hxy
      · cases hxy; rfl) hc hn hp
    rw [hfind]
    try simp only [bind, Option.bind] at hF
    split at hF
    · cases hF
    · next ls hls =>
      cases hF
      simp only [hls]

end Mochi.Impl.Cli
