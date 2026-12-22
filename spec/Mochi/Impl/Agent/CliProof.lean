import Mochi.Impl.Agent.Cli
import Mochi.Impl.Agent.FastReport
import Mochi.Impl.Agent.ReplyEffect

/-!
# C13: the agent commands, proved against the spec

* `land_store`: on the store files, `mochi land` is nothing, or `mochi
  snapshot` (on the workspace's base, with its read set), or that followed by
  `mochi merge` of the new change. Everything else it does (the report, the
  base marker) leaves the store files alone.
* `land_twin`: so a repository built by agent commands is one built by
  `mochi` commands (`Twin`), and every theorem about those applies, among them
  the forge's (`Forge.Api.serve_twin`) and the fast binary's (`twin_outputs`).
* `checkout_neutral`, `conflicts_neutral`: `mochi checkout` and `mochi
  conflicts` never change the store files.
* `report_spec`: what `mochi land` reports after landing change `c` on a
  repository built by `mochi` commands is the landing engine's report for
  landing `c` on that repository's Level B state just before (the reference
  store `Built` by those commands): flags that are `FlagsOK` (stale iff
  `Stale`, conflicted iff `Conflicted`), every unseen change that wrote a path
  `c` read (`mem_staleBy`), and exactly the paths `c` writes that are
  conflicted after it (`mem_reportConflicts`).
* `conflictFiles_spec`: each file `mochi conflicts` lists is live at that
  path, and its Level A content on `main` is not clean.
  `flagged_sound` (`Agent/Engine.lean`): each flagged landing it lists carried
  exactly the spec's flags when it landed.

Hash collisions are assumed away, as in `Twin` (`hF`, `hR`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

/-! ## Store-neutral actions -/

/-- Performing the action leaves the repository files alone. -/
def Neutral (a : Action) : Prop := ∀ d : Disk, d.perform a = d

/-- A decidable sufficient condition for `Neutral`. -/
def neutralB : Action → Bool
  | .append .. => false
  | .write f _ => !(decide (f = objFile) || decide (f = logFile))
  | _ => true

theorem neutral_of_B {a : Action} (h : neutralB a = true) : Neutral a := by
  intro d
  cases a with
  | append f b => cases h
  | write f b =>
    simp only [neutralB, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp [Disk.perform, h.1, h.2]
  | out b => rfl
  | err m => rfl
  | mkdir m => rfl
  | appendAfter f b => rfl
  | rmtree d => rfl
  | exit n => rfl

@[simp] theorem neutralB_safeWrite (f : String) (b : Bytes) : neutralB (safeWrite f b) = true := by
  unfold safeWrite
  split
  · rfl
  · next h =>
    simp only [not_or] at h
    simp [neutralB, h.1, h.2]

@[simp] theorem neutralB_out (b : Bytes) : neutralB (.out b) = true := rfl
@[simp] theorem neutralB_err (m : String) : neutralB (.err m) = true := rfl
@[simp] theorem neutralB_mkdir (m : String) : neutralB (.mkdir m) = true := rfl
@[simp] theorem neutralB_say (m : String) : neutralB (say m) = true := rfl
@[simp] theorem neutralB_exit (n : Nat) : neutralB (.exit n) = true := rfl
@[simp] theorem neutralB_rmtree (d : String) : neutralB (.rmtree d) = true := rfl
@[simp] theorem neutralB_outJ (j : Json.J) : neutralB (outJ j) = true := rfl
@[simp] theorem neutralB_event (n : Nat) (k : String) (f : List (String × Json.J)) :
    neutralB (event n k f) = true := rfl
@[simp] theorem neutralB_mkParent (d : String) (p : List String) : neutralB (mkParent d p) = true := rfl

theorem failA_all (j : Bool) (m : String) : (failA j m).all neutralB = true := by
  unfold failA; split <;> rfl

theorem all_neutral {acts : List Action} (h : acts.all neutralB = true) : ∀ a ∈ acts, Neutral a :=
  fun a ha => neutral_of_B (List.all_eq_true.1 h a ha)

theorem performAll_neutral : ∀ (d : Disk) (acts : List Action), (∀ a ∈ acts, Neutral a) → d.performAll acts = d
  | _, [], _ => rfl
  | d, a :: acts, h => by
    show Disk.performAll (d.perform a) acts = d
    rw [h a (List.mem_cons_self ..) d]
    exact performAll_neutral d acts fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem performAll_all (d : Disk) {acts : List Action} (h : acts.all neutralB = true) : d.performAll acts = d :=
  performAll_neutral d acts (all_neutral h)

theorem performAll_append (d : Disk) (a b : List Action) :
    d.performAll (a ++ b) = (d.performAll a).performAll b := List.foldl_append

theorem performAll_noOut (j : Bool) : ∀ (d : Disk) (acts : List Action), d.performAll (noOut j acts) = d.performAll acts := by
  intro d acts
  unfold noOut
  split
  · induction acts generalizing d with
    | nil => rfl
    | cons a acts ih =>
      have e : ∀ (x : Action) (d : Disk), d.performAll (x :: acts) = (d.perform x).performAll acts := fun _ _ => rfl
      cases a <;> simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, e] <;> exact ih _
  · rfl

/-- **`mergeThen` performs the merge only when it kept it**: either the store gets the merge
batch (the step succeeded) or it is untouched (C27-R-refresh-refusal-writes). -/
theorem performAll_mergeThen (j : Bool) (d : Disk) (a1 r : List Action)
    (hr : r.all neutralB = true) :
    d.performAll (mergeThen j a1 r) = d.performAll a1 ∨ d.performAll (mergeThen j a1 r) = d := by
  unfold mergeThen
  split
  · exact .inl (by rw [performAll_append, performAll_noOut, performAll_all _ hr])
  · exact .inr (performAll_all _ hr)

theorem reportLines_all (src : Repo.Src) (S : List (Change R)) (r : Report) :
    (reportLines src S r).all neutralB = true := by
  simp [reportLines, List.all_map, Function.comp_def]

theorem landEvents_all (n : Nat) (ws : String) (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    (landEvents n ws src S c r).all neutralB = true := by
  simp [landEvents, List.all_map, Function.comp_def]

/-! ## `land` and `resolve` are `snapshot` then `merge` -/

theorem landStore_store (o l : Bytes) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    let d : Disk := ⟨o, l⟩
    let d1 := d.performAll (Fast.run (.snapshot dir on ag it rd) o l files)
    d.performAll (landStore o l files dir ag it rd on cid) = d1 ∨
      d.performAll (landStore o l files dir ag it rd on cid) = d1.performAll (Fast.run (.merge cid) d1.objs d1.log []) := by
  intro d d1
  unfold landStore
  by_cases hs : snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = true
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [performAll_append]
    cases on with
    | none => left; rfl
    | some n => right; rfl
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.not_false, ↓reduceIte]
    exact .inl rfl

/-! ### Sequences of `mochi` commands -/

/-- The store files after running `mochi` commands one after the other. -/
def runCmds : Disk → List (Cmd × List (List String × Bytes)) → Disk
  | d, [] => d
  | d, (c, fs) :: r => runCmds (d.performAll (Fast.run c d.objs d.log fs)) r

/-- On the store files, the actions are a sequence of `mochi` commands. -/
def RunsAs (d : Disk) (acts : List Action) : Prop := ∃ cs, d.performAll acts = runCmds d cs

theorem runCmds_append (d : Disk) (a b : List (Cmd × List (List String × Bytes))) :
    runCmds d (a ++ b) = runCmds (runCmds d a) b := by
  induction a generalizing d with
  | nil => rfl
  | cons x r ih => obtain ⟨c, fs⟩ := x; exact ih _

theorem runsAs_neutral {d : Disk} {acts : List Action} (h : acts.all neutralB = true) : RunsAs d acts :=
  ⟨[], performAll_all d h⟩

theorem landStore_runs (o l : Bytes) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    RunsAs ⟨o, l⟩ (landStore o l files dir ag it rd on cid) := by
  rcases landStore_store o l files dir ag it rd on cid with h | h
  · exact ⟨[(.snapshot dir on ag it rd, files)], h⟩
  · exact ⟨[(.snapshot dir on ag it rd, files), (.merge cid, [])], h⟩

@[simp] theorem landedModes_all (dir : String) (inp : Input) :
    (landedModes dir inp).all neutralB = true := by
  unfold landedModes
  split <;> simp

/-- The reply to a landing leaves the store files alone. -/
theorem landReply_all (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (hx : ∀ st S c r, (extra st S c r).1.all neutralB = true) (dropped : List (List String × String))
    (retry : Bool) (o2 l2 : Bytes) :
    (landReply inp json ws dir cid extra dropped retry o2 l2).all neutralB = true := by
  unfold landReply landReplyOf
  split
  · exact failA_all _ _
  · next st c r _ =>
    have hxe := hx st (storeOf st) c r
    generalize extra st (storeOf st) c r = E at hxe ⊢
    obtain ⟨xev, xj, xc⟩ := E
    simp only at hxe
    simp only [List.all_append, Bool.and_eq_true]
    repeat' constructor
    all_goals first
      | (simp [reportLines_all, landEvents_all, hxe]; done)
      | (simp [reportLines_all, landEvents_all, hxe, List.all_map, Function.comp_def]; done)
      | (split <;> simp [reportLines_all, landEvents_all, hxe, List.all_map, Function.comp_def]; done)
      | (split <;> split <;> simp [reportLines_all, landEvents_all, hxe, List.all_map, Function.comp_def]; done)
      | ((repeat' split) <;> simp [reportLines_all, landEvents_all, hxe, hx, List.all_map, Function.comp_def])

/-- **A landing is a sequence of `mochi` commands on the store files**:
the snapshot (and merge) of the workspace, then the P4 resolution if any. -/
theorem landWith_runs (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (hx : ∀ st S c r, (extra st S c r).1.all neutralB = true) :
    RunsAs ⟨o, l⟩ (landWith inp json ws o l dir ag it rd on cid extra) := by
  obtain ⟨cs, hcs⟩ := landStore_runs o l (p4Files o l inp.files on).1 dir ag it rd on cid
  unfold landWith
  dsimp only
  split
  · exact ⟨cs, by rw [performAll_append, performAll_noOut, performAll_all _ (failA_all _ _), hcs]⟩
  · exact ⟨cs, by rw [performAll_append, performAll_noOut, performAll_all _ (landReply_all _ _ _ _ _ _ hx _ _ _ _), hcs]⟩

/-- A mode change is a command of its own (`Cmd.chmods`), so the actions a landing adds for the
workspace's modes are a command sequence like the rest of its batch (C27-R-modes-land). -/
theorem modeChange_runs (d : Disk) (st2 : FState)
    (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (ag it : String)
    (h : FState.load d.objs d.log = .ok st2) : RunsAs d (modeChange st2 ops ag it) := by
  unfold modeChange
  split
  · exact ⟨[], rfl⟩
  · refine ⟨[(.chmods ag s!"{it} (file modes)" ops, [])], ?_⟩
    have ef : Fast.run (.chmods ag s!"{it} (file modes)" ops) d.objs d.log [] =
        match st2.doChmods ops ag s!"{it} (file modes)" with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, h]; try rfl
    show d.performAll _ = d.performAll (Fast.run (.chmods ag s!"{it} (file modes)" ops) d.objs d.log [])
    rw [ef]
    cases hch : st2.doChmods ops ag s!"{it} (file modes)" with
    | error e => rfl
    | ok r => obtain ⟨st3, macts⟩ := r; rfl

theorem modeActs_runs (d : Disk) (st2 : FState) (inp : Input) (ag it : String)
    (h : FState.load d.objs d.log = .ok st2) : RunsAs d (modeActs st2 inp ag it) := by
  unfold modeActs
  split
  · exact ⟨[], rfl⟩
  · exact modeChange_runs d st2 _ ag it h

theorem modeStep_runs {o l : Bytes} {st : FState} (hload : FState.load o l = .ok st)
    (acts : List Action) (inp : Input) (ag it : String) :
    RunsAs ((⟨o, l⟩ : Disk).performAll acts) (modeStep st acts inp ag it) := by
  unfold modeStep
  split
  · next st3 hafter => exact modeChange_runs _ st3 _ ag it (afterOnW_load hload hafter)
  · exact ⟨[], rfl⟩

theorem runsAs_append {d : Disk} {a b : List Action} (ha : RunsAs d a)
    (hb : RunsAs (d.performAll a) b) : RunsAs d (a ++ b) := by
  obtain ⟨cs, hcs⟩ := ha
  obtain ⟨cs', hcs'⟩ := hb
  refine ⟨cs ++ cs', ?_⟩
  rw [performAll_append, runCmds_append, ← hcs, hcs']

/-- **A landing's actions are a command sequence**, the mode change it may add included
(C27-R-modes-land). `hload` is new and holds at every call site: the planner always has the
state the store's bytes load to, and it is what says the mode change the batch adds is the
command `Cmd.chmods` run on the disk the landing left. -/
theorem landChecked_runs (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (hx : ∀ st S c r, (extra st S c r).1.all neutralB = true) (hload : FState.load o l = .ok st) :
    RunsAs ⟨o, l⟩ (landChecked inp json ws o l st dir ag it rd b on cid extra) := by
  have hw := landWith_runs inp json ws o l dir ag it rd on cid extra hx
  unfold landChecked
  dsimp only
  repeat' split
  all_goals
    first
      | exact hw
      | exact runsAs_neutral (failA_all _ _)
      | exact runsAs_append hw (modeStep_runs hload _ inp ag it)
      | simpa using hw

theorem retryActs_all (inp : Input) (json : Bool) (ws dir : String) (o l : Bytes) (b : Base) (c : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (hx : ∀ st S c r, (extra st S c r).1.all neutralB = true) :
    (retryActs inp json ws dir o l b c extra).all neutralB = true := by
  unfold retryActs
  rw [List.all_append, landReply_all _ _ _ _ _ _ hx]
  split
  · rfl
  · split <;> rfl

theorem resolveExtra_all (n : Nat) (ws : String) (ids : List String) (st : FState) (S : List (Change R)) (c : Change R) (r : Report) :
    (resolveExtra n ws ids st S c r).1.all neutralB = true := by
  simp [resolveExtra]

theorem withBuildReads_all (json : Bool) (gr : List (List String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (h : ∀ st S c r, (extra st S c r).1.all neutralB = true) (st : FState) (S : List (Change R)) (c : Change R) (r : Report) :
    (withBuildReads json gr extra st S c r).1.all neutralB = true := by
  unfold withBuildReads
  have := h st S c r
  revert this
  cases extra st S c r with
  | mk ev rest =>
    intro hev
    have hs : ∀ xj, (stillOpenLines xj).all neutralB = true := by
      intro xj; unfold stillOpenLines; split
      · split <;> simp [say, neutralB]
      · rfl
    simp only [List.all_append, hev, Bool.true_and, hs, Bool.and_true]
    split <;> split <;> simp [say, neutralB, hs]

/-- C15c: the typed field report says and records, and never writes to the
store. -/
theorem withFields_all (inp : Input) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Json.J) × Nat)
    (h : ∀ st S c r, (extra st S c r).1.all neutralB = true) (st : FState) (S : List (Change R)) (c : Change R) (r : Report) :
    (withFields inp json fc un mg extra st S c r).1.all neutralB = true := by
  unfold withFields
  have hev := h st S c r
  revert hev
  cases extra st S c r with
  | mk ev rest =>
    intro hev
    simp only [List.all_append, hev, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro a ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      simp [say, neutralB]
    · split
      · rfl
      · simp [event, neutralB]

/-- On the store files, `mochi land` and `mochi resolve` are a sequence of
`mochi` commands. -/
theorem land_runs (cmd : ACmd) (hc : (∃ ws ag it rd j, cmd = .land ws ag it rd j) ∨
      ∃ ids ws it rd j, cmd = .resolve ids ws it rd j) (inp : Input) (o l : Bytes) :
    RunsAs ⟨o, l⟩ (runA cmd inp o l) := by
  have q : ∀ (j : Bool) (m : String), RunsAs ⟨o, l⟩ (failA j m) := fun j m => runsAs_neutral (failA_all j m)
  unfold runA runAOn
  cases hl : FState.load o l with
  | error e => exact q _ _
  | ok st =>
  dsimp only
  rcases hc with ⟨ws, ag, it, rd, j, rfl⟩ | ⟨ids, ws, it, rd, j, rfl⟩
  · dsimp only
    split
    · exact q _ _
    split
    · exact q _ _
    split
    · exact runsAs_neutral (retryActs_all _ _ _ _ _ _ _ _ _ (fun _ _ _ _ => rfl))
    split
    · exact q _ _
    split
    · exact q _ _
    · exact landChecked_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (withBuildReads_all _ _ _ (withFields_all _ _ _ _ _ _ (fun _ _ _ _ => rfl))) hl
  · dsimp only
    split
    · exact q _ _
    split
    · exact q _ _
    split
    · exact runsAs_neutral (retryActs_all _ _ _ _ _ _ _ _ _ (resolveExtra_all _ _ _))
    split
    · exact q _ _
    split
    · exact q _ _
    split
    · exact q _ _
    split
    · exact q _ _
    · exact landChecked_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (withBuildReads_all _ _ _ (withFields_all _ _ _ _ _ _ (resolveExtra_all _ _ _))) hl


/-- No hash collision is ever reported (the assumption `Twin` makes per step). -/
def NoCollisionF : Prop := ∀ (c : Cmd) (files : List (List String × Bytes)) (d : Disk),
  Action.err "hash collision\n" ∉ Fast.run c d.objs d.log files
def NoCollisionR : Prop := ∀ (c : Cmd) (files : List (List String × Bytes)) (d : Disk),
  Action.err "hash collision\n" ∉ Cli.run c d.objs d.log files

theorem disk_eta (d : Disk) : (⟨d.objs, d.log⟩ : Disk) = d := rfl

/-- Running `mochi` commands keeps twin repositories twins. -/
theorem twin_runCmds (hF : NoCollisionF) (hR : NoCollisionR) :
    ∀ (cs : List (Cmd × List (List String × Bytes))) {fd rd : Disk}, Twin fd rd → ∃ rd', Twin (runCmds fd cs) rd'
  | [], fd, rd, h => ⟨rd, h⟩
  | (c, fs) :: r, fd, rd, h => twin_runCmds hF hR r (Twin.cmd c fs h (hF _ _ _) (hR _ _ _))

theorem twin_runsAs (hF : NoCollisionF) (hR : NoCollisionR) {fd rd : Disk} (h : Twin fd rd) {acts : List Action}
    (hr : RunsAs fd acts) : ∃ rd', Twin (fd.performAll acts) rd' := by
  obtain ⟨cs, hcs⟩ := hr
  rw [hcs]; exact twin_runCmds hF hR cs h


/-! ## The other commands leave the store alone -/

theorem fileActs_all (st : FState) (v : FView) (dir : String) (x : Tree.Inode × List String) :
    (fileActs st v dir x).all neutralB = true := by
  obtain ⟨f, p⟩ := x
  unfold fileActs
  dsimp only
  split
  · simp
  · simp only [List.all_append, List.all_cons, List.all_nil, neutralB_mkParent, neutralB_safeWrite,
      Bool.and_true, Bool.true_and, List.all_flatMap, List.all_eq_true]
    intro a _
    simp

theorem checkoutOut_all (j : Bool) (ws dir : String) (m : Base) (n : Nat) (cf : List (List String)) :
    (checkoutOut j ws dir m n cf).all neutralB = true := by
  unfold checkoutOut; split <;> simp [List.all_map, Function.comp_def]

theorem checkoutActs_all (n : Nat) (j : Bool) (ws : String) (st : FState) (v : FView) (dir : String) (m : Base) :
    (checkoutActs n j ws st v dir m).all neutralB = true := by
  unfold checkoutActs
  dsimp only
  · simp only [List.all_append, List.all_flatMap, fileActs_all, checkoutOut_all, List.all_cons, List.all_nil,
      neutralB_mkdir, neutralB_safeWrite, neutralB_event, neutralB_exit, Bool.and_true]
    simp

/-- The same for the marker-general checkout a read-only view uses
(C31-G7-head-view): the marker is a string and a JSON value, so nothing about
which actions it produces depends on it. -/
theorem checkoutOutMark_all (j : Bool) (ws dir : String) (m : Marker) (n : Nat)
    (c : List (List String)) : (checkoutOutMark j ws dir m n c).all neutralB = true := by
  unfold checkoutOutMark
  split <;> simp [neutralB, outJ, say]

theorem checkoutMark_all (n : Nat) (j : Bool) (ws : String) (st : FState) (v : FView) (dir : String)
    (m : Marker) : (checkoutMark n j ws st v dir m).all neutralB = true := by
  unfold checkoutMark
  dsimp only
  · simp only [List.all_append, List.all_flatMap, fileActs_all, checkoutOutMark_all, List.all_cons,
      neutralB_mkdir, neutralB_safeWrite, neutralB_event, neutralB_exit, Bool.and_true]
    simp

theorem conflictsActs_all (j : Bool) (st : FState) : (conflictsActs j st).all neutralB = true := by
  unfold conflictsActs
  split
  · exact failA_all _ _
  · simp only [List.all_append, List.all_cons, List.all_nil, neutralB_exit, Bool.and_true]
    split
    · simp
    · split
      · simp
      · simp [List.all_flatMap, List.all_map, Function.comp_def]

theorem statusActs_all (j : Bool) (ws : String) (inp : Input) (st : FState) :
    (statusActs j ws inp st).all neutralB = true := by
  unfold statusActs
  dsimp only
  split
  · exact failA_all _ _
  · exact failA_all _ _
  · split
    · exact failA_all _ _
    · simp only [List.all_append, List.all_cons, List.all_nil, neutralB_exit, Bool.and_true]
      split <;> (try split) <;> (try split) <;> (try split) <;>
        simp [List.all_append, List.all_map, Function.comp_def]

/-- **`workspace status` never changes the store files.** -/
theorem status_neutral (ws : String) (j : Bool) (inp : Input) (o l : Bytes) :
    ∀ a ∈ runA (.status ws j) inp o l, Neutral a := by
  apply all_neutral
  unfold runA runAOn
  split
  · exact failA_all _ _
  · exact statusActs_all _ _ _ _

/-- **`workspace rm` and `conflicts` never change the store files.** -/
theorem other_neutral (cmd : ACmd) (hc : (∃ n j, cmd = .wsRm n j) ∨ ∃ j, cmd = .conflicts j)
    (inp : Input) (o l : Bytes) : ∀ a ∈ runA cmd inp o l, Neutral a := by
  apply all_neutral
  unfold runA runAOn
  split
  · exact failA_all _ _
  · dsimp only
    rcases hc with ⟨n, j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only
      split
      · exact failA_all _ _
      split
      · exact failA_all _ _
      · simp only [List.all_cons, List.all_nil, neutralB_rmtree, neutralB_event, neutralB_exit, Bool.and_true,
          Bool.true_and]
        split <;> rfl
    · exact conflictsActs_all _ _

/-- **`workspace new` is nothing, or `mochi merge-heads`.** -/
theorem wsNew_store (n : String) (b : Option ChangeId) (j : Bool) (inp : Input) (o l : Bytes) :
    ∃ ag it, let d : Disk := ⟨o, l⟩
      d.performAll (runA (.wsNew n b j) inp o l) = d ∨
      d.performAll (runA (.wsNew n b j) inp o l) = d.performAll (Fast.run (.mergeHeads ag it) o l []) := by
  have q : ∀ (acts : List Action), acts.all neutralB = true → (⟨o, l⟩ : Disk).performAll acts = ⟨o, l⟩ :=
    fun acts h => performAll_all _ h
  unfold runA runAOn
  split
  · exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
  · next st _ =>
    dsimp only
    split
    · exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
    split
    · exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
    split
    · split
      · exact ⟨"", "", .inl (q _ (checkoutActs_all _ _ _ _ _ _ _))⟩
      · exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
    · unfold headWorkspace
      split
      · exact ⟨"", "", .inl (q _ (checkoutActs_all _ _ _ _ _ _ _))⟩
      · refine ⟨n, "merge heads", ?_⟩
        dsimp only
        split
        · exact .inl (performAll_all _ (failA_all _ _))
        split
        · exact .inl (performAll_all _ (failA_all _ _))
        · exact (performAll_mergeThen _ _ _ _ (checkoutActs_all _ _ _ _ _ _ _)).symm

/-! ### `refresh` -/

/-- **A refresh writes the modes a checkout of the same base writes** -- the seam with C3
over modes (`CheckoutModes` is C4, `LandModes` is C2, and the refresh cell is tests's). Both
`refreshMark` and `checkoutActs` write the SAME bytes to the SAME file for the same view, so
the refresh's mode half needs no statement of its own about what `modesText` means: it is
C4's, applied to the view the refresh moved to. Stated as the shared action rather than as an
equality of the lists, because the two commands differ in everything else they write. -/
theorem refresh_modes_is_checkout_modes (now : Nat) (json : Bool) (ws : String) (st : FState)
    (v : FView) (dir : String) (m m' : Base) :
    ∃ b, safeWrite (modesFile dir) b ∈ refreshMark dir ((v.get treePath).treeOps.toList) m ∧
      safeWrite (modesFile dir) b ∈ checkoutActs now json ws st v dir m' := by
  refine ⟨modesText ((v.get treePath).treeOps.toList)
    (((liveFiles ((v.get treePath).treeOps.toList)
        (lenientTree ((v.get treePath).treeOps.toList))).filter
      fun x => !x.2.contains ".mochi")), ?_, ?_⟩
  · simp [refreshMark]
  · simp [checkoutActs]

/-- The two files a refresh leaves beside the workspace -- its base marker and the modes of
the base it moved to (`refreshMark`, C27-R-refresh-drops-modes) -- are workspace writes, not
store ones. -/
@[simp] theorem refreshMark_all (dir : String) (tops : List Tree.Op) (m : Base) :
    (refreshMark dir tops m).all neutralB = true := by
  unfold refreshMark
  simp only [List.all_cons, List.all_nil, neutralB_safeWrite, Bool.and_true]

theorem syncActs_all (dir : String) (h W : List (List String × Bytes)) : (syncActs dir h W).all neutralB = true := by
  unfold syncActs
  simp only [List.all_append, Bool.and_eq_true, List.all_eq_true, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro a ⟨⟨p, b⟩, -, ha⟩
    split at ha
    · cases ha
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl <;> simp
  · rintro a ⟨⟨p, b⟩, -, ha⟩
    split at ha
    · cases ha
    · cases ha; rfl

theorem exitOf_append_exit (acts : List Action) (k : Nat) : exitOf (acts ++ [.exit k]) = some k := by
  unfold exitOf; simp [List.foldl_append]

theorem exitOf_append_exit2 (acts : List Action) (a : Action) (k : Nat) :
    exitOf (acts ++ [a, .exit k]) = some k := by
  unfold exitOf; simp [List.foldl_append]

/-- An action that only prints (or sets the exit code). -/
def printB : Action → Bool
  | .out _ | .err _ | .exit _ => true
  | _ => false

theorem refuseOpen_prints (j : Bool) (ws : String) (cs : List (Nat × List String)) :
    (refuseOpen j ws cs).all printB = true := by
  unfold refuseOpen; cases j <;> simp [printB, outJ]

theorem exitOf_refuseOpen (j : Bool) (ws : String) (cs : List (Nat × List String)) :
    exitOf (refuseOpen j ws cs) = some exitOpen := by
  unfold refuseOpen; exact exitOf_append_exit _ _

theorem refuseOpen_all (j : Bool) (ws : String) (cs : List (Nat × List String)) :
    (refuseOpen j ws cs).all neutralB = true := by
  unfold refuseOpen; cases j <;> simp [neutralB, outJ]

theorem refreshOn_all (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    (refreshOn inp j ws o l st n h).all neutralB = true := by
  unfold refreshOn conflictedOn HistoricalRefresh.sync
  dsimp only
  split
  · split
    · split
      · exact refuseOpen_all _ _ _
      · exact failA_all _ _
    split
    · exact failA_all _ _
    · simp only [List.all_append, List.all_cons, List.all_nil, neutralB_exit, neutralB_event,
        neutralB_safeWrite, refreshMark_all, syncActs_all, Bool.and_true, Bool.true_and]
      split <;> simp [outJ, say, neutralB, List.all_map, Function.comp_def]
  split
  · exact failA_all _ _
  split
  · exact failA_all _ _
  · split
    · simp only [List.all_append, List.all_cons, List.all_nil, neutralB_exit, Bool.and_true]
      split <;> simp [List.all_map, Function.comp_def]
    · split
      · exact failA_all _ _
      · simp only [List.all_append, List.all_cons, List.all_nil, neutralB_exit, neutralB_event,
          neutralB_safeWrite, refreshMark_all, syncActs_all, Bool.and_true, Bool.true_and]
        split <;> simp [List.all_map, Function.comp_def]
        all_goals first
          | (intro x _ _ _ hx; subst hx; rfl)
          | (refine ⟨fun x _ => by split <;> rfl, ?_⟩; intro x _ _ _ hx; subst hx; rfl)
          | (exact fun x _ => by split <;> rfl)


theorem exitOf_failA (j : Bool) (m : String) : exitOf (failA j m) = some exitFailed := by
  unfold failA; cases j <;> simp [exitOf]

/-- **`refresh` keeps read sets meaning what the agent read.** When it moves
a workspace (exit 0), every file read since the last landing has the same
content in the new base as in the old one, so the next landing's read set,
named in the new base, is still what the agent read. -/
theorem refresh_reads (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId)
    (hx : exitOf (refreshOn inp j ws o l st n h) = some exitOk) :
    ∀ p ∈ parseReads inp.reads, fileAt (st.changeView n) p = fileAt (st.changeView h) p := by
  unfold refreshOn conflictedOn HistoricalRefresh.sync at hx
  simp only [fileCache_lookup] at hx
  split at hx
  · split at hx
    · split at hx
      · rw [exitOf_refuseOpen] at hx; cases hx
      · rw [exitOf_failA] at hx; cases hx
    split at hx
    · rw [exitOf_failA] at hx; cases hx
    · rename_i hm
      intro p hp
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq] at hm
      have := List.filter_eq_nil_iff.1 (Classical.not_not.1 hm) p hp
      simpa using this
  split at hx
  · rw [exitOf_failA] at hx; cases hx
  split at hx
  · rw [exitOf_failA] at hx; cases hx
  · split at hx
    · rw [exitOf_append_exit] at hx; cases hx
    · split at hx
      · rw [exitOf_failA] at hx; cases hx
      · rename_i hm
        intro p hp
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq] at hm
        have := List.filter_eq_nil_iff.1 (Classical.not_not.1 hm) p hp
        simpa using this

/-- **`refresh` onto a `main` with an open conflict, of a workspace with
edits, refuses and writes nothing.** Exit 4 is given only by `refuseOpen`
(`main` has conflicts the workspace did not make, and moving its edits onto
them would leave them unlandable until they are resolved), and then every
action only prints: no workspace file, no base, no event, no store write. A
workspace with no edits moves onto any `main` (`viewFilesAny`). -/
theorem refresh_open (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId)
    (hx : exitOf (refreshOn inp j ws o l st n h) = some exitOpen) :
    (refreshOn inp j ws o l st n h).all printB = true := by
  revert hx
  unfold refreshOn conflictedOn HistoricalRefresh.sync
  dsimp only
  split
  · split
    · split
      · intro _; exact refuseOpen_prints _ _ _
      · intro hx; rw [exitOf_failA] at hx; cases hx
    split
    · intro hx; rw [exitOf_failA] at hx; cases hx
    · intro hx; rw [exitOf_append_exit2] at hx; cases hx
  split
  · intro hx; rw [exitOf_failA] at hx; cases hx
  split
  · intro hx; rw [exitOf_failA] at hx; cases hx
  · split
    · intro hx; rw [exitOf_append_exit] at hx; cases hx
    · split
      · intro hx; rw [exitOf_failA] at hx; cases hx
      · intro hx; rw [exitOf_append_exit2] at hx; cases hx

/-! ## A refresh removes only what the workspace had not edited

C27-R-refresh-drops-edit: `mochi refresh` deleted a workspace file at a path `main` had
removed, destroying an unlanded edit, and said it had kept it. The sync is driven by the view
the workspace is moved onto, which has no entry at such a path, so `syncActs` removed it; the
bytes were in no change, because the workspace never landed them. `keptEdits` is what the
sync now carries, and these are the statements that say it works.
-/

theorem kv_lookup_mem {β : Type} {k : List String} {v : β} :
    ∀ {l : List (List String × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · next he => simp at he; subst he; cases h; exact .head _
    · exact .tail _ (kv_lookup_mem h)

theorem kv_mem_isSome {β : Type} {k : List String} {v : β} :
    ∀ {l : List (List String × β)}, (k, v) ∈ l → (l.lookup k).isSome = true
  | (a, b) :: l, h => by
    by_cases hx : k = a
    · subst hx; simp [List.lookup_cons]
    · have hb : (k == a) = false := beq_eq_false_iff_ne.mpr hx
      rcases List.mem_cons.mp h with he | h
      · exact absurd (congrArg Prod.fst he) hx
      · rw [List.lookup_cons, hb]; exact kv_mem_isSome h

theorem rmtreesOf_append (a b : List Action) :
    rmtreesOf (a ++ b) = rmtreesOf a ++ rmtreesOf b := List.filterMap_append ..

/-- The half of `syncActs` that writes removes nothing. -/
theorem rmtreesOf_syncWrites (dir : String) (have_ : List (List String × Bytes)) :
    ∀ W : List (List String × Bytes),
      rmtreesOf (W.flatMap fun x => if have_.lookup x.1 == some x.2 then []
        else [mkParent dir x.1, safeWrite (underDir dir x.1) x.2]) = []
  | [] => rfl
  | x :: W => by
    have ih := rmtreesOf_syncWrites dir have_ W
    rw [List.flatMap_cons, rmtreesOf_append, ih, List.append_nil]
    by_cases h : (have_.lookup x.1 == some x.2) = true
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      show rmtreesOf [mkParent dir x.1, safeWrite (underDir dir x.1) x.2] = []
      unfold safeWrite
      split <;> rfl

/-- **Everything a sync removes is a path the workspace has and the view does not.** -/
theorem syncActs_rmtree (dir : String) (files W : List (List String × Bytes)) (s : String)
    (hs : s ∈ rmtreesOf (syncActs dir files W)) :
    ∃ q b, (q, b) ∈ files ∧ s = underDir dir q ∧ (W.lookup q).isNone = true := by
  rw [syncActs, rmtreesOf_append, rmtreesOf_syncWrites, List.nil_append] at hs
  obtain ⟨a, ha, hsa⟩ := List.mem_filterMap.mp hs
  obtain ⟨y, hy, hya⟩ := List.mem_filterMap.mp ha
  obtain ⟨yp, yb⟩ := y
  simp only [] at hya
  cases hw : W.lookup yp with
  | some v => rw [hw] at hya; simp at hya
  | none =>
    have ha' : a = Action.rmtree (underDir dir yp) := by
      rw [hw] at hya; simpa using hya.symm
    subst ha'
    have hss : underDir dir yp = s := by simpa using hsa
    exact ⟨yp, yb, hy, hss.symm, by rw [hw]; rfl⟩

/-- **A sync that carries the kept edits removes only files whose bytes are their base's.**
At a path the workspace has its own bytes at, `keptEdits` puts an entry in the view, so the
removal half does not fire; so every path it does remove still holds what its base checked
out, and those bytes are the base change's. -/
theorem syncActs_kept_rmtree (dir : String) (files W : List (List String × Bytes))
    (baseAt : List String → Option Bytes) (s : String)
    (hs : s ∈ rmtreesOf (syncActs dir files (W ++ keptEdits files baseAt W))) :
    ∃ q b, files.lookup q = some b ∧ s = underDir dir q ∧
      (q.contains ".mochi" = true ∨ baseAt q = some b) := by
  obtain ⟨q, b0, hmem, hsq, hnone⟩ := syncActs_rmtree dir files _ s hs
  have hW : (W.lookup q).isNone = true := by
    rw [List.lookup_append] at hnone
    cases h : W.lookup q with
    | none => rfl
    | some v => rw [h] at hnone; simp at hnone
  have hk : (keptEdits files baseAt W).lookup q = none := by
    rw [List.lookup_append] at hnone
    cases h : W.lookup q with
    | some v => rw [h] at hnone; simp at hnone
    | none =>
      rw [h, Option.none_or] at hnone
      exact Option.isNone_iff_eq_none.mp hnone
  -- the first entry at `q` fails `keptEdits`' test, and `W` has no entry there
  obtain ⟨b, hb⟩ : ∃ b, files.lookup q = some b := by
    cases h : files.lookup q with
    | some b => exact ⟨b, rfl⟩
    | none =>
      exact absurd (kv_mem_isSome hmem) (by rw [h]; simp)
  refine ⟨q, b, hb, hsq, ?_⟩
  by_cases hm : q.contains ".mochi" = true
  · exact .inl hm
  · refine .inr (Classical.byContradiction fun hne => ?_)
    have hpred : ((W.lookup q).isNone && baseAt q != some b && !q.contains ".mochi") = true := by
      rw [hW, show (baseAt q != some b) = true from bne_iff_ne.mpr hne,
        show q.contains ".mochi" = false from by simpa using hm]
      rfl
    have hin : (q, b) ∈ keptEdits files baseAt W :=
      List.mem_filter.mpr ⟨kv_lookup_mem hb, hpred⟩
    exact absurd (kv_mem_isSome hin) (by rw [hk]; simp)

theorem failA_prints (j : Bool) (m : String) : (failA j m).all printB = true := by
  unfold failA; split <;> rfl

/-- An action that is not a workspace removal. -/
def noRm : Action → Bool
  | .rmtree _ => false
  | _ => true

theorem noRm_of_print : ∀ {a : Action}, printB a = true → noRm a = true
  | .out _, _ | .err _, _ | .exit _, _ => rfl

theorem rmtreesOf_nil_of_noRm : ∀ {acts : List Action}, acts.all noRm = true →
    rmtreesOf acts = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [rmtreesOf, List.filterMap_cons]
    cases a <;> first
      | exact rmtreesOf_nil_of_noRm h.2
      | exact absurd h.1 (by simp [noRm])

theorem rmtreesOf_nil_of_print {acts : List Action} (h : acts.all printB = true) :
    rmtreesOf acts = [] :=
  rmtreesOf_nil_of_noRm (List.all_eq_true.2 fun a ha =>
    noRm_of_print (List.all_eq_true.1 h a ha))

theorem safeWrite_noRm (f : String) (b : Bytes) : noRm (safeWrite f b) = true := by
  unfold safeWrite; split <;> rfl

/-- Actions appended after a sync that remove nothing do not change what was removed. -/
theorem rmtreesOf_right {A B : List Action} (h : B.all noRm = true) :
    rmtreesOf (A ++ B) = rmtreesOf A := by
  rw [rmtreesOf_append, rmtreesOf_nil_of_noRm h, List.append_nil]

/-- **Every write a sync makes is of the view's own bytes at its own path.** -/
theorem syncActs_write_source (dir : String) (files W : List (List String × Bytes))
    (p : List String) (b' : Bytes)
    (hw : Action.write (underDir dir p) b' ∈ syncActs dir files W) :
    ∃ q ∈ W, underDir dir q.1 = underDir dir p ∧ q.2 = b' := by
  rw [syncActs] at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨q, hq, hqa⟩ := List.mem_flatMap.mp hw
    obtain ⟨qp, qb⟩ := q
    simp only [] at hqa
    split at hqa
    · cases hqa
    · rcases List.mem_cons.mp hqa with he | he
      · exact absurd he (by simp [mkParent])
      · rcases List.mem_cons.mp he with he | he
        · have hinj : underDir dir qp = underDir dir p ∧ qb = b' := by
            unfold safeWrite at he
            split at he
            · cases he
            · exact ⟨(Action.write.inj he.symm).1, (Action.write.inj he.symm).2⟩
          exact ⟨(qp, qb), hq, hinj.1, hinj.2⟩
        · cases he
  · obtain ⟨q, -, hqa⟩ := List.mem_filterMap.mp hw
    obtain ⟨qp, qb⟩ := q
    simp only [] at hqa
    split at hqa
    · cases hqa
    · simp only [Option.some.injEq] at hqa; cases hqa

/-- **A kept edit is one of the workspace's own files.** With `syncActs_write_source`: at a
path the sync's view only has through `keptEdits` -- which since
C27-R-refresh-drops-edit-recreated includes every path `main` re-created, because `dropView`
takes those out of the view first -- the only bytes written there are the workspace's own. -/
theorem keptEdits_mem (files W : List (List String × Bytes))
    (baseAt : List String → Option Bytes) (q : List String × Bytes)
    (hq : q ∈ keptEdits files baseAt W) : q ∈ files :=
  (List.mem_filter.mp hq).1

/-- **C3 at the sync.** A path the workspace holds bytes of its own at -- bytes that are not
its base's checkout -- and that the view being synced to does not hold is neither removed nor
written over with anything but bytes the workspace itself holds there: `keptEdits` keeps it,
and the kept entry is the only one at that path. This is the mechanism half of
`refresh_keeps_edits`; what puts a path outside the view is `dropView`, which since 1431/1451
takes out every path whose KEY changed -- all six routes `tools/fuzz` measured.

`hinj` is injectivity of `underDir dir ·` at this path, which holds of every path a directory
walk produces (no component contains a `/`): the action vocabulary names files by string, so
without it a write at another path with the same rendering could not be told apart. -/
theorem syncActs_keeps_edit (dir : String) (files W : List (List String × Bytes))
    (baseAt : List String → Option Bytes) (p : List String) (bytes : Bytes)
    (hp : files.lookup p = some bytes) (hm : p.contains ".mochi" = false)
    (hedit : baseAt p ≠ some bytes) (hgone : (W.lookup p).isNone = true)
    (hinj : ∀ q, underDir dir q = underDir dir p → q = p) :
    underDir dir p ∉ rmtreesOf (syncActs dir files (W ++ keptEdits files baseAt W)) ∧
      ∀ b', Action.write (underDir dir p) b'
        ∈ syncActs dir files (W ++ keptEdits files baseAt W) → (p, b') ∈ files := by
  have hkept : (p, bytes) ∈ keptEdits files baseAt W :=
    List.mem_filter.mpr ⟨kv_lookup_mem hp, by
      show ((W.lookup p).isNone && baseAt p != some bytes && !p.contains ".mochi") = true
      rw [hgone, show (baseAt p != some bytes) = true from bne_iff_ne.mpr hedit, hm]
      rfl⟩
  have hview : ((W ++ keptEdits files baseAt W).lookup p).isNone = false := by
    have := kv_mem_isSome (List.mem_append_right W hkept)
    cases h : (W ++ keptEdits files baseAt W).lookup p with
    | none => rw [h] at this; cases this
    | some _ => rfl
  constructor
  · intro hs
    obtain ⟨q, b0, -, hsq, hnone⟩ := syncActs_rmtree dir files _ _ hs
    rw [hinj q hsq.symm] at hnone
    rw [hview] at hnone
    cases hnone
  · intro b' hw
    obtain ⟨x, hx, hxp, hxb⟩ := syncActs_write_source dir files _ p b' hw
    have hxq : x.1 = p := hinj x.1 hxp
    rcases List.mem_append.mp hx with hx | hx
    · have hs : (W.lookup x.1).isSome = true := kv_mem_isSome hx
      rw [hxq, Option.isNone_iff_eq_none.mp hgone] at hs
      cases hs
    · have := keptEdits_mem files W baseAt x hx
      rw [← hxq, ← hxb]
      exact this

theorem noRm_of_printB {a : Action} (h : printB a = true) : noRm a = true := by
  cases a <;> simp_all [printB, noRm]

theorem not_write_of_print {acts : List Action} (h : acts.all printB = true)
    (f : String) (b : Bytes) : Action.write f b ∉ acts := by
  intro hw
  exact absurd (List.all_eq_true.1 h _ hw) (by simp [printB])

namespace HistoricalRefresh

theorem accepted {mine base files target : Workspace} {us uh a b}
    (h : ¬ ((mine != base) && !(uh.isEmpty && check (· == ·) us uh a b base files target)) = true)
    (hd : mine ≠ base) :
    allowed us uh a b (names base) (names files) (names target)
      (proposed (· == ·) base files) (same (· == ·) base target) = true := by
  have hok : uh.isEmpty = true ∧ check (· == ·) us uh a b base files target = true := by
    rw [bne_iff_ne.mpr hd] at h
    simpa using h
  exact hok.2

theorem present {base files target : Workspace} {us uh a b} {p bytes}
    (ha : allowed us uh a b (names base) (names files) (names target)
      (proposed (· == ·) base files) (same (· == ·) base target) = true)
    (hp : (p,bytes) ∈ files) :
    ((overlay (proposed (· == ·) base files) files target).lookup p).isSome = true := by
  rcases (covered ha).2 p (List.mem_map_of_mem hp) with he | he
  · exact kv_mem_isSome (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using he⟩))
  · by_cases hedit : p ∈ proposed (· == ·) base files
    · exact kv_mem_isSome (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using hedit⟩))
    · obtain ⟨⟨q,b'⟩,hq,eq⟩ := List.mem_map.mp he.2
      change q = p at eq
      subst q
      exact kv_mem_isSome (List.mem_append_left _ (List.mem_filter.mpr ⟨hq, by simp [hedit]⟩))

end HistoricalRefresh

set_option maxHeartbeats 2000000 in
/-- **A refresh removes only files the workspace had not edited.** Every workspace file
`refreshOn` removes is one whose bytes are still its base view's content at that path -- so
they are the base change's, and in the store -- or one under `.mochi`, or else the workspace
held no edits at all, which is the guard of the branch that moves a clean workspace by sync.
No byte that was only in the workspace is removed.

C27-R-refresh-drops-edit is exactly this statement failing: the sync was driven by a view
with no entry at a path `main` had removed, so the workspace's own bytes there were deleted,
with exit 0 and a reply that said they were kept. -/
theorem refreshOn_removes_only_base (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (n h : ChangeId) (s : String)
    (hs : s ∈ rmtreesOf (refreshOn inp json ws o l st n h)) :
    ∃ q b, inp.files.lookup q = some b ∧ s = underDir (wsDir ws) q ∧
      (q.contains ".mochi" = true
        ∨ (fileAt (st.changeView n) q).map joinLines = some b
        ∨ mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
            = viewFilesAny st (st.changeView n)) := by
  have mem_lookup : ∀ (q : List String) (b0 : Bytes), (q, b0) ∈ inp.files →
      ∃ b, inp.files.lookup q = some b := by
    intro q b0 hq
    cases hl : inp.files.lookup q with
    | some b => exact ⟨b, rfl⟩
    | none => exact absurd (kv_mem_isSome hq) (by rw [hl]; simp)
  have tail : ∀ (A : List Action) (a b c : List Action), a.all noRm = true → b.all noRm = true →
      c.all noRm = true → rmtreesOf (((A ++ a) ++ b) ++ c) = rmtreesOf A := by
    intro A a b c ha hb hc
    rw [rmtreesOf_right hc, rmtreesOf_right hb, rmtreesOf_right ha]
  have pbase : ∀ (dir : String) (tops : List Tree.Op) (m : Base),
      (refreshMark dir tops m).all noRm = true := by
    intro dir tops m; simp [refreshMark, safeWrite_noRm]
  have pev : ∀ (now : Nat) (k : String) (fs : List (String × Json.J)) (e : Nat),
      [event now k fs, Action.exit e].all noRm = true := by
    intro now k fs e; rfl
  revert hs
  unfold refreshOn conflictedOn HistoricalRefresh.sync
  dsimp only
  split
  · -- the base or `main` has conflicts
    split
    · split
      · intro hs; rw [rmtreesOf_nil_of_print (refuseOpen_prints ..)] at hs; cases hs
      · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
    · next hmine =>
      split
      · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
      · intro hs
        rw [tail _ _ _ _ (pbase ..) (by cases json <;>
          simp [noRm, outJ, say, event, List.all_map, List.all_append,
            Function.comp_def, apply_ite] <;>
          (intro x hx; cases x <;> first | rfl | (revert hx; repeat' split) <;>
            simp [say, outJ])) (pev ..)] at hs
        obtain ⟨q, b0, hq, hsq, hnone⟩ := syncActs_rmtree _ _ _ _ hs
        obtain ⟨b, hb⟩ := mem_lookup q b0 hq
        by_cases hd : mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
            = viewFilesAny st (st.changeView n)
        · exact ⟨q, b, hb, hsq, .inr (.inr hd)⟩
        · have hp := HistoricalRefresh.present (HistoricalRefresh.accepted hmine hd) hq
          simp only [HistoricalRefresh.applyPaths, Thunk.get, bne_iff_ne.mpr hd, ite_true] at hnone
          exact absurd (Option.isNone_iff_eq_none.mp hnone) (Option.isSome_iff_ne_none.mp hp)
  split
  · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
  split
  · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
  · split
    · intro hs
      rw [rmtreesOf_nil_of_noRm (by cases json <;>
          simp [noRm, outJ, say, event, List.all_map, List.all_append,
            Function.comp_def, apply_ite] <;>
          (intro x hx; cases x <;> first | rfl | (revert hx; repeat' split) <;>
            simp [say, outJ]))] at hs
      cases hs
    · split
      · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
      · intro hs
        rw [tail _ _ _ _ (pbase ..) (by cases json <;>
          simp [noRm, outJ, say, event, List.all_map, List.all_append,
            Function.comp_def, apply_ite] <;>
          (intro x hx; cases x <;> first | rfl | (revert hx; repeat' split) <;>
            simp [say, outJ])) (pev ..)] at hs
        obtain ⟨q, b, hb, hsq, hd⟩ := syncActs_kept_rmtree _ _ _ _ _ hs
        exact ⟨q, b, hb, hsq, hd.imp id .inl⟩

set_option maxHeartbeats 2000000 in
/-- An action that is not a write at `f`. -/
def notWriteAt (f : String) : Action → Bool
  | .write g _ => g != f
  | _ => true

theorem all_and (f g : Action → Bool) : ∀ L : List Action,
    L.all (fun a => f a && g a) = (L.all f && L.all g)
  | [] => rfl
  | a :: L => by
    simp only [List.all_cons, all_and f g L]
    cases f a <;> cases g a <;> simp

theorem notWriteAt_safeWrite {f g : String} (h : f ≠ g) (b : Bytes) :
    notWriteAt g (safeWrite f b) = true := by
  unfold safeWrite; split <;> simp [notWriteAt, bne_iff_ne, h]

theorem notWriteAt_of_printB {f : String} {a : Action} (h : printB a = true) :
    notWriteAt f a = true := by cases a <;> simp_all [printB, notWriteAt]

/-- `syncActs_keeps_edit` through the rest of a refresh's batch: everything after the sync
removes nothing and writes nothing at this path -- the base marker it rewrites is not a file
of the user's, and the reply only prints. Stated with the rest abstract so the caller does not
have to unfold the reply. -/
theorem syncActs_keeps_edit_rest (dir : String) (files W : List (List String × Bytes))
    (baseAt : List String → Option Bytes) (p : List String) (bytes : Bytes)
    (rest : List Action)
    (hp : files.lookup p = some bytes) (hm : p.contains ".mochi" = false)
    (hedit : baseAt p ≠ some bytes) (hgone : (W.lookup p).isNone = true)
    (hinj : ∀ q, underDir dir q = underDir dir p → q = p)
    (hrest : rest.all (fun a => noRm a && notWriteAt (underDir dir p) a) = true) :
    underDir dir p ∉ rmtreesOf (syncActs dir files (W ++ keptEdits files baseAt W) ++ rest) ∧
      ∀ b', Action.write (underDir dir p) b'
          ∈ syncActs dir files (W ++ keptEdits files baseAt W) ++ rest → (p, b') ∈ files := by
  obtain ⟨hr, hwr⟩ := syncActs_keeps_edit dir files W baseAt p bytes hp hm hedit hgone hinj
  have hsplit : ∀ a ∈ rest, noRm a = true ∧ notWriteAt (underDir dir p) a = true := fun a ha => by
    have := List.all_eq_true.1 hrest a ha; simpa using this
  refine ⟨by rw [rmtreesOf_right (List.all_eq_true.2 fun a ha => (hsplit a ha).1)]; exact hr,
    fun b' hw => ?_⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact hwr b' hw
  · have := (hsplit _ hw).2
    simp [notWriteAt] at this

/-- **The re-keyed routes discharge C3's view hypothesis.** A path `recreated` reports --
one whose KEY on the new base differs from its key on the old one -- is taken out of the view
at once, provided the workspace holds bytes of its own there. This is routes 2 to 6 of
`tools/fuzz`: re-created with new bytes, with the same bytes, as a binary, renamed away and
back, renamed in case only, turned into a directory and back. -/
theorem dropView_lookup_none_of_mem (W files : List (List String × Bytes))
    (baseAt : List String → Option Bytes) (lost : List (List String))
    (p : List String) (bytes : Bytes) (hlost : lost.contains p = true)
    (hp : files.lookup p = some bytes) (hedit : baseAt p ≠ some bytes) :
    (dropView W files baseAt lost).lookup p = none := by
  induction W with
  | nil => rfl
  | cons q W ih =>
    rw [dropView, List.filter_cons]
    split
    · next hkeep =>
      rw [List.lookup_cons]
      split
      · next hq =>
        exact absurd hkeep (by
          have : q.1 = p := (eq_of_beq hq).symm
          rw [this, hlost, hp]
          simp [hedit])
      · exact ih
    · exact ih

/-- **The removal route discharges it too.** A path the new base does not have at all is
absent from the view before `dropView` runs, and `dropView` only filters. This is route 1:
`main` removed the path (`tools/fuzz` finding 0, fixed in 1335). -/
theorem dropView_lookup_none (W files : List (List String × Bytes))
    (baseAt : List String → Option Bytes) (lost : List (List String)) (p : List String)
    (hW : W.lookup p = none) : (dropView W files baseAt lost).lookup p = none := by
  induction W with
  | nil => rfl
  | cons q W ih =>
    rw [List.lookup_cons] at hW
    split at hW
    · cases hW
    · next hq =>
      rw [dropView, List.filter_cons]
      split
      · rw [List.lookup_cons, hq]; exact ih hW
      · exact ih hW

open HistoricalRefresh in
theorem historical_keeps_edit_rest (dir : String) (files base target : Workspace)
    (p : List String) (bytes : Bytes) (rest : List Action)
    (hp : files.lookup p = some bytes)
    (he : p ∈ proposed (· == ·) base files)
    (hinj : ∀ q, underDir dir q = underDir dir p → q = p)
    (hrest : rest.all (fun a => noRm a && notWriteAt (underDir dir p) a) = true) :
    underDir dir p ∉ rmtreesOf (syncActs dir files
      (overlay (proposed (· == ·) base files) files target) ++ rest) ∧
      ∀ b', Action.write (underDir dir p) b' ∈ syncActs dir files
        (overlay (proposed (· == ·) base files) files target) ++ rest → (p,b') ∈ files := by
  have hs : ∀ a ∈ rest, noRm a = true ∧ notWriteAt (underDir dir p) a = true := fun a ha => by
    simpa using List.all_eq_true.mp hrest a ha
  have use := retains (proposed (· == ·) base files) files target p he
  constructor
  · rw [rmtreesOf_right (List.all_eq_true.mpr fun a ha => (hs a ha).1)]
    intro hr
    obtain ⟨q,_,_,hq,hn⟩ := syncActs_rmtree _ _ _ _ hr
    rw [hinj q hq.symm] at hn
    have hm : (p,bytes) ∈ files.filter (·.1 == p) := List.mem_filter.mpr ⟨kv_lookup_mem hp, by simp⟩
    rw [← use] at hm
    have hv := kv_mem_isSome (List.mem_filter.mp hm).1
    rw [Option.isNone_iff_eq_none.mp hn] at hv
    cases hv
  · intro b' hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨⟨q,y⟩,hq,hf,hy⟩ := syncActs_write_source _ _ _ _ _ hw
      change underDir dir q = _ at hf
      change y = b' at hy
      have := hinj q hf
      subst q y
      have hm : (p,b') ∈ (overlay (proposed (· == ·) base files) files target).filter (·.1 == p) :=
        List.mem_filter.mpr ⟨hq, by simp⟩
      rw [use] at hm
      exact (List.mem_filter.mp hm).1
    · have := (hs _ hw).2
      simp [notWriteAt] at this

set_option maxHeartbeats 4000000 in
/-- **C3 (`refresh_keeps_edits`): a refresh keeps every byte the user wrote.** At a path the
workspace holds bytes of its OWN at -- bytes that are not its base's checkout -- which the
view the sync runs against does not hold, `mochi refresh` neither removes the file nor writes
anything over it but bytes the workspace itself holds there. The six routes `tools/fuzz`
measured are exactly that shape: `main` removed the path, or removed and re-created it with
new bytes, the same bytes or as a binary, or renamed it away and back, or renamed only the
CASE of its last component, or turned it into a directory and back. Each changes the KEY at
the path, and `recreated`/`dropView` take every re-keyed path out of the view before
`keptEdits` runs (1431, 1451), which is what `hgone` says of the landing the refresh
simulates. `hgone` is not an assumption about the routes: `dropView_lookup_none_of_mem`
discharges it for the five re-keying routes and `dropView_lookup_none` for the removal
route, so every route `tools/fuzz` found is covered.

The second disjunct is the branch that moves a workspace with NO edits by sync, whose guard
is that its files are its base's checkout, so there is no byte of the user's to keep.

Written for C27-R-spec-family's C3 on tests' schema, with their disjunction fix. What it does
NOT claim, deliberately: that the bytes survive where `main` holds the path at the SAME key
and has edited it -- there the landing of those edits merges them and the merge is written,
which is `land_lands_edits_core` (C2)'s subject, not this one. -/
theorem refresh_keeps_edits (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState)
    (n h : ChangeId) (p : List String) (bytes : Bytes)
    (hb : Base.parse inp.base = some (.change n)) (hone : st.frontier = [h])
    (hp : inp.files.lookup p = some bytes) (hm : p.contains ".mochi" = false)
    (hedit : (fileAt (st.changeView n) p).map joinLines ≠ some bytes)
    (hinj : ∀ q, underDir (wsDir ws) q = underDir (wsDir ws) p → q = p)
    (hbase : underDir (wsDir ws) p ≠ baseFile (wsDir ws))
    (hgone : ∀ st2 : FState,
      (dropView (viewFilesAny st2 st2.headView) inp.files
        (fun q => (fileAt (st.changeView n) q).map joinLines)
        (recreated ((st.changeView n).get treePath).treeOps.toList
          ((st2.headView).get treePath).treeOps.toList)).lookup p = none) :
    (underDir (wsDir ws) p ∉ rmtreesOf (refreshActs inp j ws o l st) ∧
        ∀ b', Action.write (underDir (wsDir ws) p) b' ∈ refreshActs inp j ws o l st →
          (p, b') ∈ inp.files)
      ∨ mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
          = viewFilesAny st (st.changeView n) := by
  unfold refreshActs
  rw [hb, hone]
  dsimp only
  split
  · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
      fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
  · split
    · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
        fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
    · unfold refreshOn conflictedOn HistoricalRefresh.sync
      dsimp only
      split
      · -- Clean sync or a checked overlay on the resolved head.
        split
        · split
          · exact .inl ⟨by rw [rmtreesOf_nil_of_print (refuseOpen_prints ..)]; exact List.not_mem_nil,
              fun b' hw => absurd hw (not_write_of_print (refuseOpen_prints ..) _ _)⟩
          · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
              fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
        · next hmine =>
          by_cases hd : mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
              = viewFilesAny st (st.changeView n)
          · exact .inr hd
          have ha := HistoricalRefresh.accepted hmine hd
          split
          · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
              fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
          · refine .inl ?_
            simp only [List.append_assoc, HistoricalRefresh.applyPaths, Thunk.get, bne_iff_ne.mpr hd, ite_true]
            refine historical_keeps_edit_rest _ _ _ _ _ _ _ hp ?_ hinj ?_
            · rcases (HistoricalRefresh.covered ha).2 p (List.mem_map_of_mem (kv_lookup_mem hp)) with he | he
              · exact he
              · -- The base itself witnesses presence of every untouched path.
                let old := { st with head := st.snaps.getD n {} }
                have hg := hgone old
                change (dropView (viewFilesAny st (st.changeView n)) inp.files _
                    (recreated ((st.changeView n).get treePath).treeOps.toList
                      ((st.changeView n).get treePath).treeOps.toList)).lookup p = none at hg
                rw [(HistoricalRefresh.covered ha).1] at hg
                have empty (W files : Workspace) (atBase : List String → Option Bytes) :
                    dropView W files atBase [] = W := by simp [dropView]
                rw [empty] at hg
                obtain ⟨⟨q,b⟩,hq,eq⟩ := List.mem_map.mp he.1
                change q = p at eq
                subst q
                have hv := kv_mem_isSome hq
                rw [hg] at hv
                cases hv
            · -- Neither metadata marker can alias a workspace file.
              have hmodes : underDir (wsDir ws) p ≠ modesFile (wsDir ws) := by
                intro hq
                have h2 := hinj [".mochi", "modes"] (by
                  show underDir (wsDir ws) [".mochi", "modes"] = underDir (wsDir ws) p
                  rw [hq]; simp only [underDir, pathStr, modesFile, String.intercalate]
                  rw [String.append_assoc]; rfl)
                rw [← h2] at hm
                simp at hm
              simp only [refreshMark, List.cons_append, List.all_cons, List.all_nil,
                Bool.and_eq_true, Bool.and_true]
              refine ⟨⟨safeWrite_noRm _ _,
                notWriteAt_safeWrite (fun hq => hbase hq.symm) _⟩,
                ⟨safeWrite_noRm _ _, notWriteAt_safeWrite (fun hq => hmodes hq.symm) _⟩, ?_⟩
              rw [all_and]
              simp only [Bool.and_eq_true]
              constructor
              · cases j <;> repeat' split <;>
                  (simp [noRm, outJ, say, event, List.all_map, List.all_append,
                        Function.comp_def] <;>
                    try (try refine ⟨?_, ?_⟩) <;>
                    try (intros; subst_vars; first | rfl | (split <;> rfl)))
              · cases j <;> repeat' split <;>
                  (simp [notWriteAt, outJ, say, event, List.all_map, List.all_append,
                        Function.comp_def] <;>
                    try (try refine ⟨?_, ?_⟩) <;>
                    try (intros; subst_vars; first | rfl | (split <;> rfl)))

      · split
        · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
            fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
        · split
          · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
              fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
          · split
            · exact .inl ⟨by
                rw [rmtreesOf_nil_of_noRm (by cases j <;> simp [noRm, outJ, say, List.all_map,
                  List.all_append, Function.comp_def, apply_ite])]
                exact List.not_mem_nil, fun b' hw => by
                exact absurd hw (not_write_of_print (by
                  cases j <;> simp [printB, outJ, say, List.all_map, List.all_append,
                    Function.comp_def, apply_ite]) _ _)⟩
            · split
              · exact .inl ⟨by rw [rmtreesOf_nil_of_print (failA_prints ..)]; exact List.not_mem_nil,
                  fun b' hw => absurd hw (not_write_of_print (failA_prints ..) _ _)⟩
              · next st2 _ _ _ _ _ =>
                refine .inl ?_
                simp only [List.append_assoc]
                refine syncActs_keeps_edit_rest (wsDir ws) inp.files _
                  (fun q => (fileAt (st.changeView n) q).map joinLines) p bytes _ hp hm hedit
                  ?_ hinj ?_
                · rw [hgone st2]; rfl
                · -- the refresh also writes the modes of the base it moved to
                  -- (`refreshMark`, C27-R-refresh-drops-modes); an edited path is neither
                  -- file, the modes one because `hinj` would make it `.mochi/modes` itself
                  have hmodes : underDir (wsDir ws) p ≠ modesFile (wsDir ws) := by
                    intro hq
                    have h2 := hinj [".mochi", "modes"] (by
                      show underDir (wsDir ws) [".mochi", "modes"] = underDir (wsDir ws) p
                      rw [hq]; simp only [underDir, pathStr, modesFile, String.intercalate]
                      rw [String.append_assoc]; rfl)
                    rw [← h2] at hm
                    simp at hm
                  simp only [refreshMark, List.cons_append, List.all_cons, List.all_nil,
                    Bool.and_eq_true, Bool.and_true]
                  refine ⟨⟨safeWrite_noRm _ _,
                    notWriteAt_safeWrite (fun hq => hbase hq.symm) _⟩,
                    ⟨safeWrite_noRm _ _, notWriteAt_safeWrite (fun hq => hmodes hq.symm) _⟩, ?_⟩
                  rw [all_and]
                  simp only [Bool.and_eq_true]
                  constructor
                  · cases j <;> repeat' split <;>
                      (simp [noRm, outJ, say, event, List.all_map, List.all_append,
                            Function.comp_def] <;>
                        try (try refine ⟨?_, ?_⟩) <;>
                        try (intros; subst_vars; first | rfl | (split <;> rfl)))
                  · cases j <;> repeat' split <;>
                      (simp [notWriteAt, outJ, say, event, List.all_map, List.all_append,
                            Function.comp_def] <;>
                        try (try refine ⟨?_, ?_⟩) <;>
                        try (intros; subst_vars; first | rfl | (split <;> rfl)))

/-- The same for the command, when `main` has one head: `refreshActs` either refuses, which
prints, or runs `refreshOn`. (With several heads it runs the same `refreshOn` on the state
after its merge change, so the same lemma applies there to that state's base view.) -/
theorem refresh_removes_only_base (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (n h : ChangeId) (hb : Base.parse inp.base = some (.change n))
    (hone : st.frontier = [h]) (s : String)
    (hs : s ∈ rmtreesOf (refreshActs inp json ws o l st)) :
    ∃ q b, inp.files.lookup q = some b ∧ s = underDir (wsDir ws) q ∧
      (q.contains ".mochi" = true
        ∨ (fileAt (st.changeView n) q).map joinLines = some b
        ∨ mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
            = viewFilesAny st (st.changeView n)) := by
  revert hs
  unfold refreshActs
  rw [hb, hone]
  dsimp only
  split
  · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
  · split
    · intro hs; rw [rmtreesOf_nil_of_print (failA_prints ..)] at hs; cases hs
    · exact refreshOn_removes_only_base inp json ws o l st n h s

/-! ## A refused refresh does nothing at all

C27-R-refresh-refusal-writes: with several heads on `main`, `refreshActs` had the
`merge-heads` batch in its reply before `refreshOn` had decided, so a refusal moved `main`
and printed the batch's own "change N landed" while saying the workspace was unchanged.
`refresh_open` was true of `refreshOn` and false of the command; these say it of the
command, which is where the bug was. -/

/-- A list whose last `exit` is `k` still has it after anything is put in front. -/
theorem foldl_exit_init {k : Nat} : ∀ (ys : List Action) (init : Option Nat),
    ys.foldl (fun r a => match a with | .exit n => some n | _ => r) none = some k →
    ys.foldl (fun r a => match a with | .exit n => some n | _ => r) init = some k
  | [], _, h => by simp [List.foldl] at h
  | a :: ys, init, h => by
    cases a <;> simp only [List.foldl_cons] at h ⊢ <;>
      first
        | exact h
        | exact foldl_exit_init ys _ h

theorem exitOf_append_right (xs ys : List Action) (k : Nat) (h : exitOf ys = some k) :
    exitOf (xs ++ ys) = some k := by
  unfold exitOf at h ⊢
  rw [List.foldl_append]
  exact foldl_exit_init ys _ h

theorem printB_replyOnly : ∀ a : Action, printB a = replyOnly a
  | .out _ | .err _ | .exit _ => rfl
  | .append .. | .write .. | .mkdir _ | .appendAfter .. | .rmtree _ => rfl

theorem all_replyOnly_of_printB {acts : List Action} (h : acts.all printB = true) :
    acts.all replyOnly = true :=
  List.all_eq_true.2 fun a ha => printB_replyOnly a ▸ List.all_eq_true.1 h a ha

set_option maxHeartbeats 1000000 in
/-- **Whatever `refreshOn` answers other than "moved", it only prints.** Its five `failA`
paths, its `refuseOpen` and its conflicted-edits reply write nothing; the two paths that do
write both end in `exitOk`. -/
theorem refreshOn_prints_of_refusal (inp : Input) (j : Bool) (ws : String) (o l : Bytes)
    (st : FState) (n h : ChangeId)
    (hx : exitOf (refreshOn inp j ws o l st n h) ≠ some exitOk) :
    (refreshOn inp j ws o l st n h).all printB = true := by
  revert hx
  unfold refreshOn conflictedOn HistoricalRefresh.sync
  dsimp only
  split
  · split
    · split
      · intro _; exact refuseOpen_prints _ _ _
      · intro _; exact failA_prints _ _
    split
    · intro _; exact failA_prints _ _
    · intro hx; exact absurd (exitOf_append_exit2 _ _ _) hx
  split
  · intro _; exact failA_prints _ _
  split
  · intro _; exact failA_prints _ _
  · split
    · intro _
      refine List.all_eq_true.2 fun a ha => ?_
      rcases List.mem_append.mp ha with ha | ha
      · revert ha
        cases j
        · simp only [Bool.false_eq_true, if_false, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map]
          rintro (rfl | ⟨x, -, rfl⟩) <;> rfl
        · simp only [if_true, List.mem_cons, List.not_mem_nil, or_false]
          rintro rfl; rfl
      · rcases List.mem_cons.mp ha with rfl | ha
        · rfl
        · cases ha
    · split
      · intro _; exact failA_prints _ _
      · intro hx; exact absurd (exitOf_append_exit2 _ _ _) hx

/-- **A refusal carries no merge batch.** Stated with the batch and the inner reply as
variables, so the command's own proof never has to unfold either. -/
theorem mergeThen_prints {j : Bool} {a1 r : List Action}
    (hr : exitOf r ≠ some exitOk → r.all printB = true)
    (hx : exitOf (mergeThen j a1 r) ≠ some exitOk) :
    (mergeThen j a1 r).all printB = true := by
  unfold mergeThen at hx ⊢
  split at hx
  · next he => exact absurd (exitOf_append_right _ _ _ (by simpa using he)) hx
  · next he => rw [if_neg he]; exact hr hx

set_option maxHeartbeats 1000000 in
/-- **A refused `mochi refresh` only prints**, the command and not the inner function: with
several heads the merge batch is in the reply only when the refresh it was for succeeded
(`mergeThen`), so a refusal carries neither its appends nor its "change N landed". -/
theorem refresh_refusal_prints (inp : Input) (j : Bool) (ws : String) (o l : Bytes)
    (st : FState) (hx : exitOf (refreshActs inp j ws o l st) ≠ some exitOk) :
    (refreshActs inp j ws o l st).all printB = true := by
  revert hx
  unfold refreshActs
  dsimp only
  split
  · intro _; exact failA_prints _ _
  split
  · intro _; exact failA_prints _ _
  · intro _; exact failA_prints _ _
  · split
    · intro _; exact failA_prints _ _
    · split
      · intro hx; exact refreshOn_prints_of_refusal _ _ _ _ _ _ _ _ hx
      · split
        · intro _; exact failA_prints _ _
        · split
          · intro _; exact failA_prints _ _
          · exact fun hx => mergeThen_prints
              (fun hx' => refreshOn_prints_of_refusal _ _ _ _ _ _ _ _ hx') hx

set_option maxHeartbeats 1000000 in
/-- **A refused `mochi workspace new` only prints**, the command and not the inner function.
`workspace new --base head` has `refresh`'s shape -- with several heads it lands a merge change
and then checks out -- and had its bug too: the bad-batch and the two reload-error paths
returned the merge batch, so the refusal kept the merge and printed its "change N landed".
Those three are internal-error paths, which is why no fixture reaches them; this is the
statement that covers them (C27-R-refresh-refusal-writes, the third site). -/
theorem wsNew_refusal_prints (n : String) (b : Option ChangeId) (j : Bool) (inp : Input)
    (o l : Bytes) (st : FState)
    (hx : exitOf (runAOn (.wsNew n b j) inp o l st) ≠ some exitOk) :
    (runAOn (.wsNew n b j) inp o l st).all printB = true := by
  revert hx
  unfold runAOn
  dsimp only
  split
  · intro _; exact failA_prints _ _
  split
  · intro _; exact failA_prints _ _
  split
  · split
    · intro hx; exact absurd (exitOf_checkoutActs ..) hx
    · intro _; exact failA_prints _ _
  · unfold headWorkspace
    dsimp only
    split
    · intro hx; exact absurd (exitOf_checkoutActs ..) hx
    · split
      · intro _; exact failA_prints _ _
      · split
        · intro _; exact failA_prints _ _
        · exact fun hx => mergeThen_prints (fun hx' => absurd (exitOf_checkoutActs ..) hx') hx

theorem wsNew_refusal_no_effect (n : String) (b : Option ChangeId) (j : Bool) (inp : Input)
    (o l : Bytes) (st : FState)
    (hx : exitOf (runAOn (.wsNew n b j) inp o l st) ≠ some exitOk) :
    NoEffect (runAOn (.wsNew n b j) inp o l st) :=
  noEffect_of_replyOnly (all_replyOnly_of_printB
    (wsNew_refusal_prints n b j inp o l st hx))

/-- **and has no effect**, in the shape C27-R-spec-family's schema uses. -/
theorem refresh_refusal_no_effect (inp : Input) (j : Bool) (ws : String) (o l : Bytes)
    (st : FState) (hx : exitOf (refreshActs inp j ws o l st) ≠ some exitOk) :
    NoEffect (refreshActs inp j ws o l st) :=
  noEffect_of_replyOnly (all_replyOnly_of_printB (refresh_refusal_prints inp j ws o l st hx))

/-- **A refused claim or release only prints, and has no effect.** `noteWith`'s three
refusal paths are `failA`, and since C27-R-refresh-refusal-writes the merge batch is no
longer in front of them -- which is what made `claim` and `release` the other two commands
whose refusals wrote. -/
theorem noteWith_prints_of_refusal (inp : Input) (j : Bool) (o l : Bytes)
    (a kind ob : String) (want : Option String)
    (hx : exitOf (noteWith inp j o l a kind ob want) ≠ some exitOk) :
    (noteWith inp j o l a kind ob want).all printB = true := by
  revert hx
  unfold noteWith
  dsimp only
  generalize (if kind = "claim" then claimIntent ob else releaseIntent ob) = I
  split
  · intro _; exact failA_prints _ _
  split
  · intro _; exact failA_prints _ _
  split
  · intro _; exact failA_prints _ _
  · intro hx; exact absurd (by simp [exitOf]) hx

theorem noteWith_refusal_no_effect (inp : Input) (j : Bool) (o l : Bytes)
    (a kind ob : String) (want : Option String)
    (hx : exitOf (noteWith inp j o l a kind ob want) ≠ some exitOk) :
    NoEffect (noteWith inp j o l a kind ob want) :=
  noEffect_of_replyOnly (all_replyOnly_of_printB
    (noteWith_prints_of_refusal inp j o l a kind ob want hx))

/-- **`refresh_open` at the command**: exit 4 is `refuseOpen`'s, and now the whole command
only prints there -- no store write, which is what its own "your workspace is unchanged"
says. -/
theorem refresh_open_cmd (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState)
    (hx : exitOf (refreshActs inp j ws o l st) = some exitOpen) :
    (refreshActs inp j ws o l st).all printB = true :=
  refresh_refusal_prints inp j ws o l st (by rw [hx]; simp [exitOpen, exitOk])

theorem refreshActs_store (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState) :
    ∃ ag it, let d : Disk := ⟨o, l⟩
      d.performAll (refreshActs inp j ws o l st) = d ∨
      d.performAll (refreshActs inp j ws o l st) = d.performAll (Fast.run (.mergeHeads ag it) o l []) := by
  have q : ∀ (acts : List Action), acts.all neutralB = true → (⟨o, l⟩ : Disk).performAll acts = ⟨o, l⟩ :=
    fun acts h => performAll_all _ h
  unfold refreshActs
  dsimp only
  by_cases hm : (splitPath (wsDir ws)).contains ".mochi" = true
  · rw [if_pos hm]; exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
  rw [if_neg hm]
  split
  · exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
  · exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
  · rename_i n _
    by_cases hn : (!st.mainSet.contains n) = true
    · rw [if_pos hn]; exact ⟨"", "", .inl (q _ (failA_all _ _))⟩
    rw [if_neg hn]
    split
    · exact ⟨"", "", .inl (q _ (refreshOn_all _ _ _ _ _ _ _ _))⟩
    · refine ⟨wsId ws, "merge heads", ?_⟩
      split
      · exact .inl (performAll_all _ (failA_all _ _))
      split
      · exact .inl (performAll_all _ (failA_all _ _))
      · exact (performAll_mergeThen _ _ _ _ (refreshOn_all _ _ _ _ _ _ _ _)).symm

/-- **`refresh` writes the store at most once: nothing, or `mochi
merge-heads`** (when `main` has several heads, as `workspace new --base
head`). The landing it computes runs on a copy in memory. -/
theorem refresh_store (ws : String) (j : Bool) (inp : Input) (o l : Bytes) :
    ∃ ag it, let d : Disk := ⟨o, l⟩
      d.performAll (runA (.refresh ws j) inp o l) = d ∨
      d.performAll (runA (.refresh ws j) inp o l) = d.performAll (Fast.run (.mergeHeads ag it) o l []) := by
  unfold runA runAOn
  split
  · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩
  · exact refreshActs_store _ _ _ _ _ _

/-! ### The obligation queue -/

theorem obligationsActs_all (j : Bool) (st : FState) : (obligationsActs j st).all neutralB = true := by
  unfold obligationsActs
  simp only [List.all_append, List.all_cons, List.all_nil, neutralB_exit, Bool.and_true]
  split
  · simp
  · split
    · simp
    · simp [List.all_map, Function.comp_def]

/-- A claim or release is `mochi merge-heads` on the store files, or nothing: it keeps the
merge only when the obligation really changed hands. Before C27-R-refresh-refusal-writes this
was an equality -- the merge was committed even by the internal-error paths, which say the
command failed. -/
theorem noteWith_store (inp : Input) (j : Bool) (o l : Bytes) (a kind ob : String) (want : Option String) :
    (⟨o, l⟩ : Disk).performAll (noteWith inp j o l a kind ob want) = ⟨o, l⟩ ∨
      (⟨o, l⟩ : Disk).performAll (noteWith inp j o l a kind ob want) =
        (⟨o, l⟩ : Disk).performAll (Fast.run (.mergeHeads a (if kind = "claim" then claimIntent ob else releaseIntent ob)) o l []) := by
  unfold noteWith
  dsimp only
  generalize (if kind = "claim" then claimIntent ob else releaseIntent ob) = I
  split
  · exact .inl (performAll_all _ (failA_all _ _))
  split
  · exact .inl (performAll_all _ (failA_all _ _))
  split
  · exact .inl (performAll_all _ (failA_all _ _))
  · exact .inr (by rw [performAll_append, performAll_noOut, performAll_all _ (by split <;> simp)])

theorem claim_store (inp : Input) (j : Bool) (o l : Bytes) (st : FState) (ob a : String) :
    ∃ ag it, (⟨o, l⟩ : Disk).performAll (claimActs inp j o l st ob a) = ⟨o, l⟩ ∨
      (⟨o, l⟩ : Disk).performAll (claimActs inp j o l st ob a) =
        (⟨o, l⟩ : Disk).performAll (Fast.run (.mergeHeads ag it) o l []) := by
  unfold claimActs
  split
  · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩
  · split
    · exact ⟨"", "", .inl (performAll_all _ (by split <;> simp))⟩
    · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩
  · exact ⟨_, _, noteWith_store _ _ _ _ _ _ _ _⟩

theorem release_store (inp : Input) (j : Bool) (o l : Bytes) (st : FState) (ob a : String) :
    ∃ ag it, (⟨o, l⟩ : Disk).performAll (releaseActs inp j o l st ob a) = ⟨o, l⟩ ∨
      (⟨o, l⟩ : Disk).performAll (releaseActs inp j o l st ob a) =
        (⟨o, l⟩ : Disk).performAll (Fast.run (.mergeHeads ag it) o l []) := by
  unfold releaseActs
  split
  · split
    · exact ⟨_, _, noteWith_store _ _ _ _ _ _ _ _⟩
    · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩
  · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩
  · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩

/-- On the store files, `obligations` is nothing and `claim`/`release` are
nothing or one `mochi merge-heads`. -/
theorem queue_store (cmd : ACmd) (hc : (∃ j, cmd = .obligations j) ∨ (∃ ob ws j, cmd = .claim ob ws j) ∨
      ∃ ob ws j, cmd = .release ob ws j) (inp : Input) (o l : Bytes) :
    ∃ ag it, (⟨o, l⟩ : Disk).performAll (runA cmd inp o l) = ⟨o, l⟩ ∨
      (⟨o, l⟩ : Disk).performAll (runA cmd inp o l) = (⟨o, l⟩ : Disk).performAll (Fast.run (.mergeHeads ag it) o l []) := by
  unfold runA runAOn
  split
  · exact ⟨"", "", .inl (performAll_all _ (failA_all _ _))⟩
  · dsimp only
    rcases hc with ⟨j, rfl⟩ | ⟨ob, ws, j, rfl⟩ | ⟨ob, ws, j, rfl⟩
    · exact ⟨"", "", .inl (performAll_all _ (obligationsActs_all _ _))⟩
    · exact claim_store _ _ _ _ _ _ _
    · exact release_store _ _ _ _ _ _ _

theorem queue_twin (hF : NoCollisionF) (hR : NoCollisionR) {fd rd : Disk} (h : Twin fd rd) (cmd : ACmd)
    (hc : (∃ j, cmd = .obligations j) ∨ (∃ ob ws j, cmd = .claim ob ws j) ∨ ∃ ob ws j, cmd = .release ob ws j)
    (inp : Input) : ∃ rd', Twin (fd.performAll (runA cmd inp fd.objs fd.log)) rd' := by
  obtain ⟨ag, it, hs⟩ := queue_store cmd hc inp fd.objs fd.log
  simp only [disk_eta] at hs
  rcases hs with h0 | h1
  · exact ⟨rd, by rw [h0]; exact h⟩
  · exact ⟨_, by rw [h1]; exact Twin.cmd _ [] h (hF _ _ _) (hR _ _ _)⟩

/-- **A read-only view never changes the store.** No `mergeHeads`, no append: the
disk it leaves is the disk it started from (C31-G7-head-view). -/
theorem wsView_store (n : String) (j : Bool) (inp : Input) (o l : Bytes) :
    (⟨o, l⟩ : Disk).performAll (runA (.wsView n j) inp o l) = ⟨o, l⟩ := by
  have q : ∀ (acts : List Action), acts.all neutralB = true →
      (⟨o, l⟩ : Disk).performAll acts = ⟨o, l⟩ := fun acts h => performAll_all _ h
  unfold runA runAOn
  split
  · exact q _ (failA_all _ _)
  · next st _ =>
    dsimp only
    split
    · exact q _ (failA_all _ _)
    split
    · exact q _ (failA_all _ _)
    · unfold headView
      split
      · exact q _ (checkoutMark_all ..)
      · dsimp only
        split
        · exact q _ (failA_all _ _)
        · split
          · exact q _ (failA_all _ _)
          · exact q _ (checkoutMark_all ..)

/-- **Every agent command is a sequence of `mochi` commands on the store files.** -/
theorem agent_runs (cmd : ACmd) (inp : Input) (o l : Bytes) : RunsAs ⟨o, l⟩ (runA cmd inp o l) := by
  cases cmd with
  | land ws ag it r j => exact land_runs _ (.inl ⟨ws, ag, it, r, j, rfl⟩) inp o l
  | resolve ids ws it r j => exact land_runs _ (.inr ⟨ids, ws, it, r, j, rfl⟩) inp o l
  | wsNew n b j =>
    obtain ⟨ag, it, hs⟩ := wsNew_store n b j inp o l
    rcases hs with h0 | h1
    · exact ⟨[], h0⟩
    · exact ⟨[(.mergeHeads ag it, [])], h1⟩
  | wsView n j => exact ⟨[], wsView_store n j inp o l⟩
  | wsRm n j => exact ⟨[], performAll_neutral _ _ (other_neutral _ (.inl ⟨n, j, rfl⟩) inp _ _)⟩
  | refresh ws j =>
    obtain ⟨ag, it, hs⟩ := refresh_store ws j inp o l
    rcases hs with h0 | h1
    · exact ⟨[], h0⟩
    · exact ⟨[(.mergeHeads ag it, [])], h1⟩
  | conflicts j => exact ⟨[], performAll_neutral _ _ (other_neutral _ (.inr ⟨j, rfl⟩) inp _ _)⟩
  | status ws j => exact ⟨[], performAll_neutral _ _ (status_neutral ws j inp _ _)⟩
  | obligations j =>
    obtain ⟨ag, it, hs⟩ := queue_store _ (.inl ⟨j, rfl⟩) inp o l
    rcases hs with h0 | h1
    · exact ⟨[], h0⟩
    · exact ⟨[(.mergeHeads ag it, [])], h1⟩
  | claim ob ws j =>
    obtain ⟨ag, it, hs⟩ := queue_store _ (.inr (.inl ⟨ob, ws, j, rfl⟩)) inp o l
    rcases hs with h0 | h1
    · exact ⟨[], h0⟩
    · exact ⟨[(.mergeHeads ag it, [])], h1⟩
  | release ob ws j =>
    obtain ⟨ag, it, hs⟩ := queue_store _ (.inr (.inr ⟨ob, ws, j, rfl⟩)) inp o l
    rcases hs with h0 | h1
    · exact ⟨[], h0⟩
    · exact ⟨[(.mergeHeads ag it, [])], h1⟩

/-- **Every agent command keeps a repository one built by `mochi` commands.** -/
theorem agent_twin (hF : NoCollisionF) (hR : NoCollisionR) {fd rd : Disk} (h : Twin fd rd)
    (cmd : ACmd) (inp : Input) : ∃ rd', Twin (fd.performAll (runA cmd inp fd.objs fd.log)) rd' :=
  twin_runsAs hF hR h (agent_runs cmd inp fd.objs fd.log)

/-! ## What `land` reports -/

/-- On a twin repository, the fast store as the engine sees it is the
reference store built by `mochi` commands. -/
theorem storeOf_twin {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st) :
    ∃ cs, Cli.load rd.objs rd.log = .ok cs ∧ Built cs ∧ BuiltInv.Good cs.store ∧
      Repo.Faithful (srcOfF st) cs.store ∧
      storeOf st = cs.store.repo.store ∧ mainOf st = cs.store.repo.main := by
  obtain ⟨st', cs, hl', hb, G, F, -⟩ := Api.serve_twin h .changes
  rw [hl] at hl'
  cases hl'
  obtain ⟨cs', hlr, -⟩ : ∃ cs', Cli.load rd.objs rd.log = .ok cs' ∧ True := by
    obtain ⟨_, cs', _, hlr, _⟩ := Api.serve_twin h .changes
    exact ⟨cs', hlr, trivial⟩
  obtain ⟨st'', cs'', hl'', hlr'', hb'', G'', F'', -⟩ := Api.serve_twin h .changes
  rw [hl] at hl''
  cases hl''
  refine ⟨cs'', hlr'', hb'', G'', srcOfF_eq st ▸ F'', ?_, F''.main⟩
  show storeOfF st = _
  rw [storeOfF_eq]; exact F''.store

theorem mem_flagList (a b : Bool) :
    (Flag.stale ∈ flagList a b ↔ a = true) ∧ (Flag.conflicted ∈ flagList a b ↔ b = true) ∧
      (Flag.clean ∈ flagList a b ↔ a = false ∧ b = false) := by
  cases a <;> cases b <;> simp [flagList]

/-- **What `mochi land` reports is the spec's.** `land` and `resolve` print and
log the report `r` of `reportData` on the store files after the landing. On a
repository built by `mochi` commands, `r` is the engine's report for landing
the last change `c` on the Level B repository just before it (store `S`,
`main` `M`, of the reference store `Built` by those commands): its flags are
`FlagsOK`, its stale witnesses are exactly `staleBy`, and its conflicted paths
are exactly the paths `c` writes that are not clean after. -/
theorem reportData_spec {d rd : Disk} (h : Twin d rd) {cid : ChangeId} {st : FState} {c : Change R}
    {r : Report} (hr : reportData d.objs d.log cid = .ok (st, c, r)) :
    c.id = cid ∧ ∃ cs, Cli.load rd.objs rd.log = .ok cs ∧ Built cs ∧
      cs.store.repo.main = (mainOf st).dropLast ++ [c.id] ∧
      FlagsOK (⟨cs.store.repo.store, (mainOf st).dropLast⟩ : Mochi.Repo R) c r.flags ∧
      r.staleBy = staleBy cs.store.repo.store (mainOf st).dropLast c ∧
      ∀ p, p ∈ r.conflicts ↔ p ∈ c.writes ∧
        ¬ (repoRegistry.kindOf p).Clean ((cs.store.repo : Mochi.Repo R).content p) := by
  unfold reportData at hr
  cases hl : FState.load d.objs d.log with
  | error e => rw [hl] at hr; cases hr
  | ok st₀ =>
  rw [hl] at hr
  dsimp only at hr
  unfold reportDataOn at hr
  by_cases hlast : (mainOf st₀).getLast? = some cid
  · simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte] at hr
    cases hc : (storeOf st₀).find? (·.id == cid) with
    | none => rw [hc] at hr; cases hr
    | some c₀ =>
    rw [hc] at hr
    dsimp only at hr
    cases hl2 : landReport (storeOf st₀) (mainOf st₀).dropLast c₀ with
    | error e => rw [hl2] at hr; cases hr
    | ok x =>
    obtain ⟨is, r₀⟩ := x
    rw [hl2] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    have hid : c₀.id = cid := by simpa using List.find?_some hc
    have hcS : c₀ ∈ storeOf st₀ := List.mem_of_find?_eq_some hc
    have hM : mainOf st₀ = (mainOf st₀).dropLast ++ [c₀.id] := by
      rw [hid]; obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast; rw [hys]; simp
    obtain ⟨cs, hlr, hb, -, -, hS, hMcs⟩ := storeOf_twin h hl
    refine ⟨hid, cs, hlr, hb, by rw [← hMcs]; exact hM, ?_, ?_, fun p => ?_⟩
    · rw [← hS]; exact landReport_flags hcS hl2
    · rw [← hS]; exact landReport_staleBy hl2
    · rw [mem_reportConflicts hl2]
      have : (cs.store.repo : Mochi.Repo R) = ⟨storeOf st₀, (mainOf st₀).dropLast ++ [c₀.id]⟩ := by
        rw [← hM, hS, hMcs]
      rw [this]
  · simp only [hlast, ne_eq, not_false_eq_true, ↓reduceIte] at hr
    cases hr

/-- C27: **`reportDataF` reports what `reportData` does, without the replay.**
The same conclusion as `reportData_spec`, for `reportDataF`, which computes the
report from the loaded state (the head after the landing, the store without op
pasts): flags `FlagsOK`, stale witnesses exactly `staleBy`, conflicted paths
exactly the paths `c` writes that are not clean after. -/
theorem reportDataF_spec {d rd : Disk} (h : Twin d rd) {cid : ChangeId} {st : FState} {c : Change R}
    {r : Report} (hr : reportDataF d.objs d.log cid = .ok (st, c, r)) :
    c.id = cid ∧ ∃ cs, Cli.load rd.objs rd.log = .ok cs ∧ Built cs ∧
      cs.store.repo.main = (mainOf st).dropLast ++ [c.id] ∧
      FlagsOK (⟨cs.store.repo.store, (mainOf st).dropLast⟩ : Mochi.Repo R) c r.flags ∧
      r.staleBy = staleBy cs.store.repo.store (mainOf st).dropLast c ∧
      ∀ p, p ∈ r.conflicts ↔ p ∈ c.writes ∧
        ¬ (repoRegistry.kindOf p).Clean ((cs.store.repo : Mochi.Repo R).content p) := by
  obtain ⟨st₁, cs₁, hl₁, hlr₁, -, I, hsr, -⟩ := twin_inv h
  unfold reportDataF at hr
  rw [hl₁] at hr
  dsimp only at hr
  unfold reportDataOnF at hr
  by_cases hlast : (mainOf st₁).getLast? = some cid
  · simp only [hlast, ne_eq, not_true_eq_false, ↓reduceIte] at hr
    cases hc : changeOf st₁ cid with
    | none => rw [hc] at hr; cases hr
    | some c₀ =>
    rw [hc] at hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    rw [changeOf_eq] at hc
    have hid : c₀.id = cid := by simpa using List.find?_some hc
    have hcS : c₀ ∈ storeOf st₁ := List.mem_of_find?_eq_some hc
    have hM : mainOf st₁ = (mainOf st₁).dropLast ++ [c₀.id] := by
      rw [hid]; obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hlast; rw [hys]; simp
    obtain ⟨cs, hlr, hb, G, -, hS, hMcs⟩ := storeOf_twin h hl₁
    have hcs : cs = cs₁ := by rw [hlr] at hlr₁; exact Except.ok.inj hlr₁
    subst hcs
    have Sh := built_shaped hb
    have hcS' : c₀ ∈ cs.store.repo.store := hS ▸ hcS
    have hsb : staleByF (Forge.Thin.storeOfT st₁) (mainOf st₁).dropLast (Forge.Thin.thin c₀) =
        staleBy cs.store.repo.store (mainOf st₁).dropLast c₀ := by
      rw [staleByF_eq, Forge.Thin.storeOfT_eq, staleBy_thin, ← hS]; rfl
    have hconf : ∀ p, p ∈ (keys c₀).filter (fun p => !headClean st₁ p) ↔ p ∈ c₀.writes ∧
        ¬ (repoRegistry.kindOf p).Clean ((cs.store.repo : Mochi.Repo R).content p) := by
      intro p
      rw [List.mem_filter, mem_keys, Bool.not_eq_true']
      constructor
      · rintro ⟨hw, hf⟩
        refine ⟨hw, fun hcl => ?_⟩
        rw [(headClean_iff I hsr G (Sh c₀ hcS' p hw)).2 hcl] at hf
        cases hf
      · rintro ⟨hw, hn⟩
        refine ⟨hw, ?_⟩
        cases hh : headClean st₁ p
        · rfl
        · exact absurd ((headClean_iff I hsr G (Sh c₀ hcS' p hw)).1 hh) hn
    have hrepo : ({ (⟨cs.store.repo.store, (mainOf st₁).dropLast⟩ : Mochi.Repo R) with
        main := (mainOf st₁).dropLast ++ [c₀.id] } : Mochi.Repo R) = cs.store.repo := by
      rw [← hM, hMcs]
    obtain ⟨fs, fc, fl⟩ := mem_flagList
      (!(staleByF (Forge.Thin.storeOfT st₁) (mainOf st₁).dropLast (Forge.Thin.thin c₀)).isEmpty)
      (!((keys c₀).filter fun p => !headClean st₁ p).isEmpty)
    have hstale : (!(staleByF (Forge.Thin.storeOfT st₁) (mainOf st₁).dropLast (Forge.Thin.thin c₀)).isEmpty) = true ↔
        Stale (⟨cs.store.repo.store, (mainOf st₁).dropLast⟩ : Mochi.Repo R) c₀ := by
      rw [hsb, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      exact staleBy_iff
    have hcf : (!((keys c₀).filter fun p => !headClean st₁ p).isEmpty) = true ↔
        Conflicted (⟨cs.store.repo.store, (mainOf st₁).dropLast⟩ : Mochi.Repo R) c₀ := by
      rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
      unfold Conflicted
      rw [hrepo]
      constructor
      · intro hne
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨p, ((hconf p).1 hp).1, ((hconf p).1 hp).2⟩
      · rintro ⟨p, hw, hn⟩
        exact List.ne_nil_of_mem ((hconf p).2 ⟨hw, hn⟩)
    refine ⟨hid, cs, hlr, hb, by rw [← hMcs]; exact hM, ⟨fs.trans hstale, fc.trans hcf, ?_⟩, hsb, hconf⟩
    rw [fl, ← Bool.not_eq_true, ← Bool.not_eq_true, hstale, hcf]
  · simp only [hlast, ne_eq, not_false_eq_true, ↓reduceIte] at hr
    cases hr

/-! ## What `conflicts` lists -/

/-- **Each file `mochi conflicts` lists is conflicted on `main`**: live at
that path, with Level A content that is not clean. -/
theorem conflictFiles_spec {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {f : Nat} {p : List String} (hm : (f, p) ∈ conflictFiles st) :
    ∃ cs, Cli.load rd.objs rd.log = .ok cs ∧ Built cs ∧ Api.pathOf (srcOfF st) f = some p ∧
      ¬ Store.Graggle.Clean (cs.store.repo.content (fileKey f)) := by
  obtain ⟨cs, hlr, hb, G, F, -, -⟩ := storeOf_twin h hl
  unfold conflictFiles at hm
  obtain ⟨f', hf', hx⟩ := List.mem_filterMap.1 hm
  obtain ⟨p', hp', hx⟩ := Option.map_eq_some_iff.1 hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨cs, hlr, hb, hp', ((Repo.mem_conflicts G F f').1 hf').1⟩

end Mochi.Impl.Agent

namespace Mochi.Impl.Agent
open Mochi.Impl.Cli Mochi.Forge.Json

/-- **Event lines are machine-readable.** Each line `event` appends to
`.mochi/events.jsonl` is the encoding of the JSON object with the timestamp,
the kind and the fields, plus a newline, and parsing it gives that object back
(`parse_enc`), so metrics are computed from the log with no model calls. -/
theorem event_parses (n : Nat) (k : String) (fs : List (String × J)) :
    event n k fs = .appendAfter eventsFile
        (String.ofList ((J.obj (("ts", .num n) :: ("event", .str k) :: fs)).enc ++ ['\n'])).toUTF8.toList ∧
      parse (J.obj (("ts", .num n) :: ("event", .str k) :: fs)).enc =
        some (J.obj (("ts", .num n) :: ("event", .str k) :: fs)) :=
  ⟨rfl, parse_enc _⟩

end Mochi.Impl.Agent
