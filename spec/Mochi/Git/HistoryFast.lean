import Mochi.Git.History
import Mochi.Impl.Fast.CliRefine
import Mochi.Impl.Fast.SnapshotB

/-!
# History import through the fast `mochi`

`mochi` now runs the proved fast layer (`Mochi.Impl.Fast`), which stores
compact change objects. The import therefore records each commit as exactly
the command `mochi snapshot` would run, `Fast.run (.snapshot …)`, on the
repository files (`Disk`), with the commit's files as the walk.

`importDisk_twin`: the repository files it produces are the `Twin` of the
reference import's (the same commands under the proved `Cli.run`), so by
`twin_outputs` every `mochi` command prints the same on both; and on the
reference side, after each commit, the store is one `mochi` could have built
and main checks out to exactly the commit's files. Like `Twin` itself, it
assumes neither side reports a hash collision.
-/

namespace Mochi.Git

open Mochi.Impl Mochi.Impl.Cli

/-- Read commit `c`: its header and its resolved tree. -/
def readCommit (H : HashFn) (fetch : Bytes → Option ByteArray) (cache : Cache) (c : Bytes) :
    Except String (Headed × List (String × Node) × Cache) := do
  let some b := fetch c | throw "missing commit object"
  let some (.commit hd) := Obj.decode H.len b | throw "not a commit object"
  let some t := hd.tree | throw "commit has no tree line"
  let (es, cache) ← resolveMemo H fetch maxDepth t cache
  pure (hd, es, cache)

/-- The `mochi snapshot` command recording commit `c`. -/
def commitCmd (hd : Headed) (c : Bytes) : Cmd :=
  .snapshot "." none ((headerValue "author" hd).getD "git") s!"git {hexString c}" []

/-- Whether a command's actions report an error. -/
def anyErr (acts : List Action) : Bool := acts.any fun a => match a with | .err _ => true | _ => false

/-- Import commits in order through the fast `mochi`, on the repository
files. Each step records the commit, its tree and the files after it. -/
def importDisk (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → Disk → List Bytes →
      Except String (Disk × List (Bytes × Headed × List (String × Node) × Disk))
  | _, d, [] => pure (d, [])
  | cache, d, c :: cs => do
    let (hd, es, cache) ← readCommit H fetch cache c
    let acts := Fast.run (commitCmd hd c) d.objs d.log (entriesFiles [] es)
    if anyErr acts then
      throw s!"commit {hexString c}: {String.join (acts.filterMap fun a => match a with
        | .err m => some m | _ => none)}"
    let d₁ := d.performAll acts
    let (d₂, tr) ← importDisk H fetch cache d₁ cs
    pure (d₂, (c, hd, es, d₁) :: tr)

/-- The reference side reports no hash collision on any step of the import
(the assumption `Twin` makes, step by step). -/
def RefOK : Disk → List (Bytes × Headed × List (String × Node) × Disk) → Prop
  | _, [] => True
  | rd, (c, hd, es, _) :: tr =>
    let acts := Cli.run (commitCmd hd c) rd.objs rd.log (entriesFiles [] es)
    Action.err "hash collision\n" ∉ acts ∧ RefOK (rd.performAll acts) tr

/-- What each step of the import guarantees: the commit's tree is `es`; the
fast files after it are the twin of the reference files after the same
commands; and the reference store there is one `mochi` could have built,
whose main checks out to exactly the commit's files. -/
def StepsOK (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Disk → List (Bytes × Headed × List (String × Node) × Disk) → Prop
  | _, [] => True
  | rd, (c, hd, es, d₁) :: tr =>
    let rd₁ := rd.performAll (Cli.run (commitCmd hd c) rd.objs rd.log (entriesFiles [] es))
    CommitTree H fetch c es ∧ Fast.Twin d₁ rd₁ ∧
      (∃ st, rd₁.load = .ok st ∧ Built st ∧
        ∃ W, checkout st.headView = some W ∧ ∀ x, x ∈ W ↔ x ∈ entriesFiles [] es) ∧
      StepsOK H fetch rd₁ tr

theorem readCommit_sound {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {cache cache' : Cache} (hc : cache.OK H fetch) {c : Bytes} {hd : Headed} {es : List (String × Node)}
    (h : readCommit H fetch cache c = .ok (hd, es, cache')) :
    CommitTree H fetch c es ∧ cache'.OK H fetch := by
  simp only [readCommit, bind, Except.bind] at h
  split at h
  · rename_i b hfb
    split at h
    · rename_i hd₀ hdec
      split at h
      · rename_i t ht
        split at h
        · cases h
        · rename_i ec hres
          obtain ⟨es₀, c₀⟩ := ec
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨⟨t1, t2, -, -⟩, hc₀⟩ := resolveMemo_sound hv hc hres
          exact ⟨⟨_, t, by rw [encode_decode hdec]; exact hfb, ht, t1, t2⟩, hc₀⟩
      · cases h
    · cases h
  · cases h

/-- A fast snapshot that reports no error was given a valid workspace. -/
theorem wfB_of_fast {cmd : Cmd} {objs log : Bytes} {files : Workspace} {dir : String} {on : Option ChangeId}
    {ag it : String} (hcmd : cmd = .snapshot dir on ag it rd) (h : anyErr (Fast.run cmd objs log files) = false) :
    wfB (mkWorkspace files) = true := by
  subst hcmd
  simp only [Fast.run] at h
  split at h
  · simp [anyErr] at h
  · cases hw : wfB (mkWorkspace files)
    · simp [hw, anyErr] at h
    · rfl

/-- One step on the reference side. -/
theorem ref_step {rd : Disk} (hr : Reach rd) {files : Workspace} (hw : wfB (mkWorkspace files) = true)
    {ag it : String} (hnc : Action.err "hash collision\n" ∉ Cli.run (.snapshot "." none ag it []) rd.objs rd.log files) :
    ∃ st, (rd.performAll (Cli.run (.snapshot "." none ag it []) rd.objs rd.log files)).load = .ok st ∧ Built st ∧
      ∃ W, checkout st.headView = some W ∧ ∀ x, x ∈ W ↔ x ∈ files := by
  obtain ⟨st₀, hl, hb⟩ := reach_built hr
  have hl' : Cli.load rd.objs rd.log = .ok st₀ := hl
  rcases built_snapshot hb (wfB_sound hw) ag it [] with hcol | ⟨st', acts, hs, hb', W', hW', hmem, -⟩
  · exfalso; apply hnc
    simp [Cli.run, hl', hw, hcol]
  · have hrun : Cli.run (.snapshot "." none ag it []) rd.objs rd.log files = acts := by
      simp [Cli.run, hl', hw, hs]
    rw [hrun]
    refine ⟨st', load_snapshot hl hs, hb', W', hW', fun x => ?_⟩
    rw [hmem, mkWorkspace, List.mem_mergeSort]

/-- The reference files after the commands of a trace. -/
def refAfter : Disk → List (Bytes × Headed × List (String × Node) × Disk) → Disk
  | rd, [] => rd
  | rd, (c, hd, es, _) :: tr =>
    refAfter (rd.performAll (Cli.run (commitCmd hd c) rd.objs rd.log (entriesFiles [] es))) tr

/-- **The fast import is the twin of the proved one, commit by commit.** -/
theorem importDisk_twin {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {cache : Cache} (hc : cache.OK H fetch) {d rd : Disk} (ht : Fast.Twin d rd) {cs : List Bytes}
    {d' : Disk} {tr : List (Bytes × Headed × List (String × Node) × Disk)}
    (hi : importDisk H fetch cache d cs = .ok (d', tr)) (hok : RefOK rd tr) :
    tr.map (·.1) = cs ∧ StepsOK H fetch rd tr ∧ Fast.Twin d' (refAfter rd tr) := by
  induction cs generalizing cache d rd d' tr with
  | nil =>
    simp only [importDisk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨rfl, trivial, ht⟩
  | cons c cs ih =>
    simp only [importDisk, bind, Except.bind] at hi
    split at hi
    · cases hi
    · rename_i r hrc
      obtain ⟨hd, es, cache₁⟩ := r
      obtain ⟨hct, hc₁⟩ := readCommit_sound hv hc hrc
      split at hi
      · cases hi
      · rename_i herr
        simp only [Bool.not_eq_true] at herr
        split at hi
        · cases hi
        · rename_i r₂ h₂
          obtain ⟨d₂, tr₂⟩ := r₂
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨hnc, hok'⟩ := hok
          have hw := wfB_of_fast rfl herr
          have hf : Action.err "hash collision\n" ∉ Fast.run (commitCmd hd c) d.objs d.log (entriesFiles [] es) := by
            intro hm
            have : anyErr (Fast.run (commitCmd hd c) d.objs d.log (entriesFiles [] es)) = true :=
              List.any_eq_true.2 ⟨_, hm, rfl⟩
            rw [herr] at this; cases this
          have ht₁ := Fast.Twin.cmd (commitCmd hd c) (entriesFiles [] es) ht hf hnc
          obtain ⟨hmap, hsteps, htw⟩ := ih hc₁ ht₁ h₂ hok'
          exact ⟨by simp [hmap], ⟨hct, ht₁, ref_step (Fast.twin_reach ht) hw hnc, hsteps⟩, htw⟩

/-! ## Keeping the store in memory

`importDisk` runs `Fast.run`, which reloads the store from the files for
every commit, so a history of `n` commits costs `O(n²)`. `importMem` keeps
the fast store in memory and emits each commit's actions; `importMem_disk`
proves that performing those actions on the files gives exactly what
`importDisk` gives, so `importDisk_twin` covers it. -/

/-- Reloading after a fast snapshot gives the state the snapshot computed. -/
theorem fload_snapshot {d : Disk} {st st' : Fast.FState} {W : Workspace} {ag it : String}
    {acts : List Action} (hl : Fast.FState.load d.objs d.log = .ok st)
    (hs : st.doSnapshot W none ag it [] = .ok (st', acts)) :
    Fast.FState.load (d.performAll acts).objs (d.performAll acts).log = .ok st' ∧
      ∃ x y m, acts = [.append objFile x, .append logFile y, say m] := by
  cases hput : ObjStore.putObj objHash Fast.cobjC
      (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId []) st.objs with
  | none => rw [Fast.fdoSnap_none_col W ag it [] st hput] at hs; cases hs
  | some p =>
    obtain ⟨h, objs⟩ := p
    cases hsub : st.submit (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId []) with
    | none =>
      exfalso
      unfold Fast.FState.doSnapshot at hs
      simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at hs
      rw [hput] at hs
      simp only [Fast.FState.submit_objs, hsub, Option.map_none] at hs
      cases hs
    | some st1 =>
      cases hland : st1.land st.nextChange with
      | none =>
        exfalso
        unfold Fast.FState.doSnapshot at hs
        simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at hs
        rw [hput] at hs
        simp only [Fast.FState.submit_objs, hsub, Option.map_some, Fast.FState.land_objs, hland,
          Option.map_none] at hs
        cases hs
      | some st2 =>
        rw [Fast.fdoSnap_none W ag it [] st hput hsub hland] at hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨?_, _, _, _, rfl⟩
        have hrep : ([Record.submit h] ++ [Record.land st.nextChange]).foldlM Fast.FState.replay
            ({ st with objs := objs } : Fast.FState) =
            .ok ({ ({ st2 with objs := objs } : Fast.FState) with
              log := st.log ++ ([Record.submit h] ++ [Record.land st.nextChange]) }) := by
          rw [← List.append_assoc]
          simp only [List.singleton_append, List.foldlM_cons, List.foldlM_nil, Fast.FState.replay, bind,
            Except.bind, pure, Except.pure, ObjStore.getObj_putObj objHash Fast.cobjC hput,
            Fast.FState.submit_objs, hsub, Option.map_some, Fast.FState.land_ol, hland]
        simp only [performAll_snap]
        exact Fast.FState.load_extend hl hput hrep

/-- `importDisk` with the fast store kept in memory: the actions to perform,
in order, and the commits imported. -/
def importMem (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → Fast.FState → List Bytes → Except String (Fast.FState × List Action × List Bytes)
  | _, st, [] => pure (st, [], [])
  | cache, st, c :: cs => do
    let (hd, es, cache) ← readCommit H fetch cache c
    let W := mkWorkspace (entriesFiles [] es)
    unless wfB W do throw s!"commit {hexString c}: the tree is not a valid workspace"
    let cmd := commitCmd hd c
    match cmd with
    | .snapshot _ on ag it rd =>
      match st.doSnapshot W on ag it rd with
      | .error e => throw s!"commit {hexString c}: {e}"
      | .ok (st', acts) =>
        let (st'', rest, done) ← importMem H fetch cache st' cs
        pure (st'', acts ++ rest, c :: done)
    | _ => throw "unreachable"

/-- **The in-memory import writes what `importDisk` writes.** -/
theorem importMem_disk {H : HashFn} {fetch : Bytes → Option ByteArray} :
    ∀ (cs : List Bytes) (cache : Cache) (d : Disk) (st st' : Fast.FState) (acts : List Action)
      (done : List Bytes),
    Fast.FState.load d.objs d.log = .ok st → importMem H fetch cache st cs = .ok (st', acts, done) →
    (∃ tr, importDisk H fetch cache d cs = .ok (d.performAll acts, tr) ∧ tr.map (·.1) = cs ∧ done = cs) ∧
      Fast.FState.load (d.performAll acts).objs (d.performAll acts).log = .ok st'
  | [], cache, d, st, st', acts, done, hl, hi => by
    simp only [importMem, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨⟨[], rfl, rfl, rfl⟩, hl⟩
  | c :: cs, cache, d, st, st'', acts, done, hl, hi => by
    simp only [importMem, bind, Except.bind] at hi
    split at hi
    · cases hi
    · rename_i r hrc
      obtain ⟨hd, es, cache₁⟩ := r
      split at hi
      · rename_i hw
        simp only [commitCmd] at hi
        have hw' : wfB (mkWorkspace (entriesFiles [] es)) = true := by simpa using hw
        cases hs : st.doSnapshot (mkWorkspace (entriesFiles [] es)) none ((headerValue "author" hd).getD "git")
            s!"git {hexString c}" [] with
        | error e => rw [hs] at hi; cases hi
        | ok sa =>
          obtain ⟨st', acts₁⟩ := sa
          rw [hs] at hi
          cases h₂ : importMem H fetch cache₁ st' cs with
          | error e => simp only [h₂] at hi; cases hi
          | ok r₂ =>
            obtain ⟨st₃, rest, done₂⟩ := r₂
            simp only [h₂, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            obtain ⟨hl', x, y, m, hacts⟩ := fload_snapshot hl hs
            have hrun : Fast.run (commitCmd hd c) d.objs d.log (entriesFiles [] es) = acts₁ := by
              have hl'' : Fast.FState.load d.objs d.log = .ok st := hl
              simp [Fast.run, commitCmd, hl'', hw', hs]
            obtain ⟨⟨tr, htr, hmap, hdone⟩, hload⟩ :=
              importMem_disk cs cache₁ (d.performAll acts₁) st' st₃ rest done₂ hl' h₂
            have hload' : Fast.FState.load (d.performAll (acts₁ ++ rest)).objs
                (d.performAll (acts₁ ++ rest)).log = .ok st₃ := by
              simpa [Disk.performAll, List.foldl_append] using hload
            refine ⟨⟨(c, hd, es, d.performAll acts₁) :: tr, ?_, by simp [hmap], by rw [hdone]⟩, hload'⟩
            simp only [importDisk, bind, Except.bind, hrc, hrun]
            have herr : anyErr acts₁ = false := by
              rw [hacts]; simp [anyErr, say]
            simp only [herr, Bool.false_eq_true, ↓reduceIte]
            rw [htr]
            simp [Disk.performAll, List.foldl_append, pure, Except.pure]
      · cases hi

/-! ## Without converting file bytes to lists

`importMemB` is `importMem` with the workspace as `ByteArray`s taken straight
from the blobs (`entriesFilesB`) and `doSnapshotB`, so a commit converts only
the files it changes. `importMemB_eq`: it is `importMem`. -/

mutual
def nodeFilesB (pre : List String) (name : String) : Node → Fast.WorkspaceB
  | .file _ (.blob d) => [(pre ++ [name], d)]
  | .file _ (.gitlink _) => []
  | .dir es => entriesFilesB (pre ++ [name]) es

def entriesFilesB (pre : List String) : List (String × Node) → Fast.WorkspaceB
  | [] => []
  | (n, c) :: r => nodeFilesB pre n c ++ entriesFilesB pre r
end

mutual
theorem nodeFilesB_toW (pre : List String) (name : String) : ∀ c : Node,
    (nodeFilesB pre name c).toW = nodeFiles pre name c
  | .file _ (.blob d) => by simp [nodeFilesB, nodeFiles, Fast.WorkspaceB.toW, BA.toList_eq]
  | .file _ (.gitlink _) => by simp [nodeFilesB, nodeFiles, Fast.WorkspaceB.toW]
  | .dir es => by simp only [nodeFilesB, nodeFiles]; exact entriesFilesB_toW _ es

theorem entriesFilesB_toW (pre : List String) : ∀ es : List (String × Node),
    (entriesFilesB pre es).toW = entriesFiles pre es
  | [] => rfl
  | (n, c) :: r => by
    simp only [entriesFilesB, entriesFiles, Fast.WorkspaceB.toW, List.map_append] at *
    rw [← entriesFilesB_toW pre r, ← nodeFilesB_toW pre n c]
    simp [Fast.WorkspaceB.toW]
end

def mkWorkspaceB (files : Fast.WorkspaceB) : Fast.WorkspaceB :=
  files.mergeSort fun a b => pathStr a.1 ≤ pathStr b.1

theorem mkWorkspaceB_toW (files : Fast.WorkspaceB) : (mkWorkspaceB files).toW = mkWorkspace files.toW := by
  unfold mkWorkspaceB mkWorkspace Fast.WorkspaceB.toW
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

def importMemB (H : HashFn) (fetch : Bytes → Option ByteArray) :
    Cache → Fast.FState → List Bytes → Except String (Fast.FState × List Action × List Bytes)
  | _, st, [] => pure (st, [], [])
  | cache, st, c :: cs => do
    let (hd, es, cache) ← readCommit H fetch cache c
    let W := mkWorkspaceB (entriesFilesB [] es)
    unless wfB W.paths do throw s!"commit {hexString c}: the tree is not a valid workspace"
    let cmd := commitCmd hd c
    match cmd with
    | .snapshot _ on ag it rd =>
      match st.doSnapshotB W on ag it rd with
      | .error e => throw s!"commit {hexString c}: {e}"
      | .ok (st', acts) =>
        let (st'', rest, done) ← importMemB H fetch cache st' cs
        pure (st'', acts ++ rest, c :: done)
    | _ => throw "unreachable"

theorem importMemB_eq (H : HashFn) (fetch : Bytes → Option ByteArray) :
    ∀ (cache : Cache) (st : Fast.FState) (cs : List Bytes),
    importMemB H fetch cache st cs = importMem H fetch cache st cs
  | _, _, [] => rfl
  | cache, st, c :: cs => by
    simp only [importMemB, importMem]
    have hW : ∀ es, mkWorkspace (entriesFiles [] es) = (mkWorkspaceB (entriesFilesB [] es)).toW := fun es => by
      rw [mkWorkspaceB_toW, entriesFilesB_toW]
    simp only [hW, Fast.wfB_toW, Fast.doSnapshotB_eq, importMemB_eq H fetch]

/-- Drop what an action list prints. -/
def quietActs (acts : List Action) : List Action :=
  acts.filter fun a => match a with | .out _ => false | _ => true

theorem performAll_quiet (d : Disk) (acts : List Action) : d.performAll (quietActs acts) = d.performAll acts := by
  induction acts generalizing d with
  | nil => rfl
  | cons a acts ih =>
    cases a <;> simp [quietActs, Disk.performAll, Disk.perform] at ih ⊢ <;> exact ih _

/-! ## Bounded memory: one window of commits at a time

Loading every object of a history at once does not fit for large
repositories (emacs: 40 GB unpacked). The import instead runs window by
window: the shell hands the core the objects of a window's commits only, the
core builds a verified store from them (`ofBatch`), checks that the commits
form a first-parent chain, imports them with `importMem` from the fast store
it kept, and returns the new fast store. `importWindow_twin`: each window
keeps the files the `Twin` of the reference files, reloads to the store the
core keeps, and gives `StepsOK` for every commit in it. -/

/-- Each commit's first parent is the one before it (`prev` for the first). -/
def chainB (H : HashFn) (fetch : Bytes → Option ByteArray) : Option Bytes → List Bytes → Bool
  | _, [] => true
  | prev, c :: cs =>
    match (fetch c).bind (Obj.decode H.len) with
    | some (.commit hd) =>
      (match prev with
        | none => true
        | some p => hd.parents.head? == some p) && chainB H fetch (some c) cs
    | _ => false

/-- What the core keeps between windows. -/
structure Session where
  H : HashFn
  st : Fast.FState
  prev : Option Bytes
  done : Nat

/-- Import one window of commits, given the `git cat-file --batch` output of
their objects. Returns the next session and the actions to perform. -/
def importWindow (s : Session) (commits : List Bytes) (batch : ByteArray) :
    Except String (Session × List Action) := do
  let store := ofBatch s.H batch
  unless chainB s.H store.fetch s.prev commits do throw "the commits are not a first-parent chain"
  let (st', acts, done) ← importMemB s.H store.fetch {} s.st commits
  pure (⟨s.H, st', commits.getLast?.orElse fun _ => s.prev, s.done + done.length⟩, quietActs acts)

theorem cacheOK_empty (H : HashFn) (fetch : Bytes → Option ByteArray) : Cache.OK H fetch {} := by
  intro h es d hh; simp at hh

/-- **One window of the bounded-memory import.** -/
theorem importWindow_twin {s s' : Session} {cs : List Bytes} {batch : ByteArray} {acts : List Action}
    {d rd : Disk} (ht : Fast.Twin d rd) (hl : Fast.FState.load d.objs d.log = .ok s.st)
    (hw : importWindow s cs batch = .ok (s', acts)) :
    chainB s.H (ofBatch s.H batch).fetch s.prev cs = true ∧
    Fast.FState.load (d.performAll acts).objs (d.performAll acts).log = .ok s'.st ∧
    ∃ tr, tr.map (·.1) = cs ∧
      (RefOK rd tr → StepsOK s.H (ofBatch s.H batch).fetch rd tr ∧
        Fast.Twin (d.performAll acts) (refAfter rd tr)) := by
  simp only [importWindow, bind, Except.bind, importMemB_eq] at hw
  split at hw
  · rename_i hch
    split at hw
    · cases hw
    · rename_i r hm
      obtain ⟨st', acts₀, done⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hch' : chainB s.H (ofBatch s.H batch).fetch s.prev cs = true := by simpa using hch
      obtain ⟨⟨tr, htr, hmap, -⟩, hload⟩ := importMem_disk cs {} d s.st st' acts₀ done hl hm
      refine ⟨hch', by rw [performAll_quiet]; exact hload, tr, hmap, fun hok => ?_⟩
      obtain ⟨-, hsteps, htw⟩ :=
        importDisk_twin (verified_ofBatch s.H batch) (cacheOK_empty _ _) ht htr hok
      exact ⟨hsteps, by rw [performAll_quiet]; exact htw⟩
  · cases hw

end Mochi.Git
