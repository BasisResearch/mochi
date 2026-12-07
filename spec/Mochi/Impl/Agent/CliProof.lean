import Mochi.Impl.Agent.Cli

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

/-- Everything a landing does besides its store part leaves the store alone. -/
theorem landWith_store (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → Change R → Report → List Action × List (String × Json.J) × Nat)
    (hx : ∀ st c r, (extra st c r).1.all neutralB = true) :
    (⟨o, l⟩ : Disk).performAll (landWith inp json ws o l dir ag it rd on cid extra) =
      (⟨o, l⟩ : Disk).performAll (landStore o l inp.files dir ag it rd on cid) := by
  unfold landWith
  dsimp only
  split
  · rw [performAll_append, performAll_noOut, performAll_all _ (failA_all _ _)]
  split
  · rw [performAll_append, performAll_noOut, performAll_all _ (failA_all _ _)]
  · next st c r _ =>
    have hxe := hx st c r
    generalize extra st c r = E at hxe ⊢
    obtain ⟨xev, xj, xc⟩ := E
    simp only [List.append_assoc]
    rw [performAll_append, performAll_noOut, performAll_all _ ?_]
    simp only at hxe
    split <;> simp [List.all_append, reportLines_all, landEvents_all, hxe]

theorem resolveExtra_all (n : Nat) (ws : String) (ids : List String) (st : FState) (c : Change R) (r : Report) :
    (resolveExtra n ws ids st c r).1.all neutralB = true := by
  simp [resolveExtra]

/-- On the store files, `mochi land` and `mochi resolve` are nothing, `mochi
snapshot` on the workspace's base, or that followed by `mochi merge`. -/
theorem land_store (cmd : ACmd) (hc : (∃ ws ag it rd j, cmd = .land ws ag it rd j) ∨
      ∃ ids ws it rd j, cmd = .resolve ids ws it rd j) (inp : Input) (o l : Bytes) :
    ∃ dir on ag it rd cid, let d : Disk := ⟨o, l⟩
      let d1 := d.performAll (Fast.run (.snapshot dir on ag it rd) o l inp.files)
      d.performAll (runA cmd inp o l) = d ∨ d.performAll (runA cmd inp o l) = d1 ∨
      d.performAll (runA cmd inp o l) = d1.performAll (Fast.run (.merge cid) d1.objs d1.log []) := by
  have q : ∀ (j : Bool) (m : String), (⟨o, l⟩ : Disk).performAll (failA j m) = ⟨o, l⟩ :=
    fun j m => performAll_all _ (failA_all j m)
  have base : ∀ j w on cid dir ag it rd extra (hx : ∀ st c r, (extra st c r).1.all neutralB = true),
      ∃ dir' on' ag' it' rd' cid', let d : Disk := ⟨o, l⟩
        let d1 := d.performAll (Fast.run (.snapshot dir' on' ag' it' rd') o l inp.files)
        d.performAll (landWith inp j w o l dir ag it rd on cid extra) = d ∨
        d.performAll (landWith inp j w o l dir ag it rd on cid extra) = d1 ∨
        d.performAll (landWith inp j w o l dir ag it rd on cid extra) =
          d1.performAll (Fast.run (.merge cid') d1.objs d1.log []) := by
    intro j w on cid dir ag it rd extra hx
    refine ⟨dir, on, ag, it, rd, cid, ?_⟩
    dsimp only
    rw [landWith_store _ _ _ _ _ _ _ _ _ _ _ _ hx]
    exact .inr (landStore_store _ _ _ _ _ _ _ _ _)
  unfold runA
  cases hl : FState.load o l with
  | error e => exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
  | ok st =>
  dsimp only
  rcases hc with ⟨ws, ag, it, rd, j, rfl⟩ | ⟨ids, ws, it, rd, j, rfl⟩
  · dsimp only
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    · exact base _ _ _ _ _ _ _ _ (fun _ _ _ => ([], [], exitOk)) (fun _ _ _ => rfl)
  · dsimp only
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    split
    · exact ⟨"", none, "", "", [], 0, .inl (q _ _)⟩
    · exact base _ _ _ _ _ _ _ _ _ (resolveExtra_all _ _ _)

/-- No hash collision is ever reported (the assumption `Twin` makes per step). -/
def NoCollisionF : Prop := ∀ (c : Cmd) (files : List (List String × Bytes)) (d : Disk),
  Action.err "hash collision\n" ∉ Fast.run c d.objs d.log files
def NoCollisionR : Prop := ∀ (c : Cmd) (files : List (List String × Bytes)) (d : Disk),
  Action.err "hash collision\n" ∉ Cli.run c d.objs d.log files

theorem disk_eta (d : Disk) : (⟨d.objs, d.log⟩ : Disk) = d := rfl

/-- **A repository built by agent commands is built by `mochi` commands.** -/
theorem land_twin (hF : NoCollisionF) (hR : NoCollisionR) {fd rd : Disk} (h : Twin fd rd)
    (cmd : ACmd) (hc : (∃ ws ag it rd j, cmd = .land ws ag it rd j) ∨
      ∃ ids ws it rd j, cmd = .resolve ids ws it rd j) (inp : Input) :
    ∃ rd', Twin (fd.performAll (runA cmd inp fd.objs fd.log)) rd' := by
  obtain ⟨dir, on, ag, it, r, cid, hs⟩ := land_store cmd hc inp fd.objs fd.log
  simp only [disk_eta] at hs
  rcases hs with h0 | h1 | h2
  · exact ⟨rd, by rw [h0]; exact h⟩
  · exact ⟨_, by rw [h1]; exact Twin.cmd _ inp.files h (hF _ _ _) (hR _ _ _)⟩
  · have t1 := Twin.cmd (.snapshot dir on ag it r) inp.files h (hF _ _ _) (hR _ _ _)
    exact ⟨_, by rw [h2]; exact Twin.cmd (.merge cid) [] t1 (hF _ _ _) (hR _ _ _)⟩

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
  split
  · exact failA_all _ _
  · simp only [List.all_append, List.all_flatMap, fileActs_all, checkoutOut_all, List.all_cons, List.all_nil,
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

/-- **`workspace rm` and `conflicts` never change the store files.** -/
theorem other_neutral (cmd : ACmd) (hc : (∃ n j, cmd = .wsRm n j) ∨ ∃ j, cmd = .conflicts j)
    (inp : Input) (o l : Bytes) : ∀ a ∈ runA cmd inp o l, Neutral a := by
  apply all_neutral
  unfold runA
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

/-- **`workspace new` is nothing, or `mochi snapshot` on the head** (of the
head's own checkout: the change with no content of its own a workspace on
several clean heads is based on). -/
theorem wsNew_store (n : String) (b : Option ChangeId) (j : Bool) (inp : Input) (o l : Bytes) :
    ∃ dir ag it W, let d : Disk := ⟨o, l⟩
      d.performAll (runA (.wsNew n b j) inp o l) = d ∨
      d.performAll (runA (.wsNew n b j) inp o l) = d.performAll (Fast.run (.snapshot dir none ag it []) o l W) := by
  have q : ∀ (acts : List Action), acts.all neutralB = true → (⟨o, l⟩ : Disk).performAll acts = ⟨o, l⟩ :=
    fun acts h => performAll_all _ h
  unfold runA
  split
  · exact ⟨"", "", "", [], .inl (q _ (failA_all _ _))⟩
  · next st _ =>
    dsimp only
    split
    · exact ⟨"", "", "", [], .inl (q _ (failA_all _ _))⟩
    split
    · exact ⟨"", "", "", [], .inl (q _ (failA_all _ _))⟩
    split
    · split
      · exact ⟨"", "", "", [], .inl (q _ (checkoutActs_all _ _ _ _ _ _ _))⟩
      · exact ⟨"", "", "", [], .inl (q _ (failA_all _ _))⟩
    · unfold headWorkspace
      split
      · exact ⟨"", "", "", [], .inl (q _ (checkoutActs_all _ _ _ _ _ _ _))⟩
      split
      · exact ⟨"", "", "", [], .inl (q _ (checkoutActs_all _ _ _ _ _ _ _))⟩
      · next W _ =>
        refine ⟨wsDir n, n, "merge heads", W, .inr ?_⟩
        dsimp only
        split
        · rw [performAll_append, performAll_noOut, performAll_all _ (failA_all _ _)]
        split
        · rw [performAll_append, performAll_noOut, performAll_all _ (failA_all _ _)]
        · rw [performAll_append, performAll_noOut, performAll_all _ (checkoutActs_all _ _ _ _ _ _ _)]

/-- **Every agent command keeps a repository one built by `mochi` commands.** -/
theorem agent_twin (hF : NoCollisionF) (hR : NoCollisionR) {fd rd : Disk} (h : Twin fd rd)
    (cmd : ACmd) (inp : Input) : ∃ rd', Twin (fd.performAll (runA cmd inp fd.objs fd.log)) rd' := by
  cases cmd with
  | land ws ag it r j => exact land_twin hF hR h _ (.inl ⟨ws, ag, it, r, j, rfl⟩) inp
  | resolve ids ws it r j => exact land_twin hF hR h _ (.inr ⟨ids, ws, it, r, j, rfl⟩) inp
  | wsNew n b j =>
    obtain ⟨dir, ag, it, W, hs⟩ := wsNew_store n b j inp fd.objs fd.log
    simp only [disk_eta] at hs
    rcases hs with h0 | h1
    · exact ⟨rd, by rw [h0]; exact h⟩
    · exact ⟨_, by rw [h1]; exact Twin.cmd _ W h (hF _ _ _) (hR _ _ _)⟩
  | wsRm n j =>
    exact ⟨rd, by rw [performAll_neutral _ _ (other_neutral _ (.inl ⟨n, j, rfl⟩) inp _ _)]; exact h⟩
  | conflicts j =>
    exact ⟨rd, by rw [performAll_neutral _ _ (other_neutral _ (.inr ⟨j, rfl⟩) inp _ _)]; exact h⟩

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
  exact ⟨cs, hlr, hb, hp', (Repo.mem_conflicts G F f').1 hf'⟩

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
