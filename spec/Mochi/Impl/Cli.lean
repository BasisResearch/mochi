import Mochi.Impl.Workspace
import Mochi.Impl.Settle
import Mochi.Impl.Store
import Mochi.Impl.ObjStore
import Mochi.Impl.Log

/-!
# The `mochi` command, as a pure function

Everything the `mochi` executable decides is here: parsing arguments,
loading the repository (decoding the object file and the log, then replaying
the log through `EStore.submit`/`EStore.land`), running a command, and the
bytes to print or append. The result is a list of `Action`s; the I/O shell in
`Main.lean` only reads the files and the workspace directory it is told to,
and performs the actions (see `docs/TCB.md`).

On disk, `.mochi/objects` is a sequence of frames, one change object each,
and `.mochi/log` a sequence of framed log records. Both are append-only.
-/

namespace Mochi.Impl.Cli

open Mochi.Impl.TreeK Mochi.Impl.LinesS

abbrev Hash := Bytes

def objFile : String := ".mochi/objects"
def logFile : String := ".mochi/log"
def mochiDir : String := ".mochi"

/-- Directories the workspace walk does not enter. `__pycache__` is here because
compiled bytecode does not belong in the tree and landings swept it in five
times (711, 747, 748, 755, 761): importing a tool module by path writes it, so
running `tools/` scripts inside a workspace left it for `land` to find. -/
def skipDir (name : String) : Bool :=
  name == ".mochi" || name == ".git" || name == ".lake" || name == "__pycache__"

/-! ## Repository state -/

structure State where
  objs : ObjStore Hash
  log : List (Record Hash)
  store : EStore
  texts : List (Nat × Bytes)

def State.empty : State := ⟨ObjStore.empty, [], EStore.init, []⟩

/-- Replay one log record. -/
def replay (st : State) : Record Hash → Except String State
  | .submit h => do
    let some o := ObjStore.getObj changeObjC st.objs h | throw s!"missing or undecodable object {h}"
    let some s := st.store.submit o.change | throw s!"duplicate change {o.change.id}"
    pure { st with log := st.log ++ [.submit h], store := s, texts := o.texts ++ st.texts }
  | .land c => do
    let some s := st.store.land c | throw s!"cannot land change {c}"
    pure { st with log := st.log ++ [.land c], store := s }

/-- Load from the bytes of the object file and the log file. -/
def load (objBytes logBytes : Bytes) : Except String State := do
  let (objs, otail) := readFrames objBytes
  unless otail.isEmpty do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (ObjStore.put objHash b s).map (·.2)) ObjStore.empty
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes logBytes
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM replay { State.empty with objs := os }

/-! ## Views -/

def State.headView (st : State) : View := ⟨st.store.head.get, st.texts⟩

def State.changeView (st : State) (i : ChangeId) : View := ⟨st.store.snapAt i, st.texts⟩

/-- Every id used so far, plus one. -/
def State.nextId (st : State) : Nat :=
  let ids := st.store.repo.store.flatMap fun c => c.edits.flatMap fun e =>
    match e with
    | ⟨[], o⟩ => [o.id, Tree.Op.inode o] ++ (match Tree.Op.effect o with
        | some (.inode d, _) => [d]
        | _ => [])
    | ⟨_ :: _, o⟩ => [Lines.Op.id o]
  ids.foldl max 0 + 1

def State.nextChange (st : State) : ChangeId :=
  (st.store.repo.store.map (·.id)).foldl max 0 + 1

/-- Landed changes no landed change depends on. -/
def State.frontier (st : State) : List ChangeId :=
  let landed := st.store.repo.landed
  st.store.repo.main.filter fun i => !landed.any (·.deps.contains i)

/-- Main's newest change, as the parents of a change that continues it (none before the
first). One change and never the frontier: only a checked merge may join main's heads. -/
def State.newest (st : State) : List ChangeId := st.store.repo.main.getLast?.toList

/-- The view at `newest`. -/
def State.newestView (st : State) : View :=
  match st.store.repo.main.getLast? with
  | some i => st.changeView i
  | none => st.headView

/-! ## Commands -/

inductive Cmd where
  | init
  /-- `rd`: the paths the agent read (its read set), split at `/`. -/
  | snapshot (dir : String) (on : Option ChangeId) (agent intent : String) (rd : List (List String))
  | log
  | show (at_ : Option ChangeId) (path : Option String)
  | merge (c : ChangeId)
  | recover
  /-- Land a change with no content of its own on every head of `main`
  (`deps` = the frontier), so later work has one change to build on. -/
  | mergeHeads (agent intent : String)
  /-- Land a change whose only edits are MODE changes (C27-R-modes-land): each entry is an
  inode, the place the author saw it at and the kind it should have. A store mutation has to be
  a command, because that is the alphabet crash recovery replays (`RunsAs`), and a mode change
  is no more a snapshot than `mergeHeads` is. Not reachable from `parse`: `mogi import` and a
  landing with modes build it directly. -/
  | chmods (agent intent : String)
      (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))

/-- A path argument, split at `/` (empty components dropped). -/
def splitPath (p : String) : List String := (p.splitOn "/").filter (· != "")

/-- `mochi init | snapshot [--on N] [--agent A] [--intent I] [--read PATH]... DIR | log |
show [--at N] [PATH] | merge N | recover`. -/
def parse : List String → Option Cmd
  | ["init"] => some .init
  | "snapshot" :: rest =>
    let rec go (on : Option ChangeId) (ag it : String) (rd : List (List String)) : List String → Option Cmd
      | "--on" :: n :: r => n.toNat?.bind fun k => go (some k) ag it rd r
      | "--agent" :: a :: r => go on a it rd r
      | "--intent" :: i :: r => go on ag i rd r
      | "--read" :: q :: r => go on ag it (rd ++ [splitPath q]) r
      | [dir] => some (.snapshot dir on ag it rd)
      | _ => none
    go none "human" "" [] rest
  | ["log"] => some .log
  | ["show"] => some (.show none none)
  | ["show", "--at", n] => n.toNat?.map fun k => .show (some k) none
  | ["show", "--at", n, p] => n.toNat?.map fun k => .show (some k) (some p)
  | ["show", p] => some (.show none (some p))
  | ["merge", n] => n.toNat?.map .merge
  | ["recover"] => some .recover
  | "merge-heads" :: rest =>
    let rec goM (ag it : String) : List String → Option Cmd
      | "--agent" :: a :: r => goM a it r
      | "--intent" :: i :: r => goM ag i r
      | [] => some (.mergeHeads ag it)
      | _ => none
    goM "human" "merge heads" rest
  | _ => none

def usage : String :=
  "usage: mochi init | snapshot [--on N] [--agent A] [--intent I] [--read PATH]... DIR | log | show [--at N] [PATH] | merge N | merge-heads [--agent A] [--intent I] | recover\n"

/-- What the shell must do. -/
inductive Action where
  | out (b : Bytes)
  | err (msg : String)
  | mkdir (dir : String)
  | append (file : String) (b : Bytes)
  | write (file : String) (b : Bytes)
  /-- Append to a file that is not part of the store (the event log), as a
  message: performed only once the command's batch is durable. -/
  | appendAfter (file : String) (b : Bytes)
  /-- Remove a directory and everything under it (a workspace). -/
  | rmtree (dir : String)
  /-- The process's exit code (the last one wins). -/
  | exit (code : Nat)

/-- The exit code a command asks for, if any (the last `exit`). -/
def exitOf (acts : List Action) : Option Nat :=
  acts.foldl (fun r a => match a with | .exit n => some n | _ => r) none

def say (s : String) : Action := .out s.toUTF8.toList

def pathStr (p : List String) : String := "/".intercalate p

/-- Turn the shell's directory walk (paths relative to the snapshot root,
split at `/`) into a workspace, sorted by path. -/
def mkWorkspace (files : List (List String × Bytes)) : Workspace :=
  files.mergeSort fun a b => pathStr a.1 ≤ pathStr b.1

/-- Decide `Workspace.WF` (proved sound in `CliInv.wfB_sound`). -/
def wfB (W : Workspace) : Bool :=
  decide (W.map (·.1)).Nodup && W.all (fun x => decide (x.1 ≠ []) && x.1.all (· != "")) &&
    W.all fun x => W.all fun y => !(x.1.isPrefixOf y.1) || x.1 == y.1

/-- Record a snapshot of `W`: returns the new state and the actions. -/
def doSnapshot (st : State) (W : Workspace) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) : Except String (State × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if i ∈ st.store.repo.main then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := snapshot v W cid deps ⟨agent, intent⟩ st.nextId rd
  let some (h, objs) := ObjStore.putObj objHash changeObjC o st.objs | throw "hash collision"
  let some s := st.store.submit o.change | throw "duplicate change id"
  let recs : List (Record Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  let st' : State := ⟨objs, st.log ++ recs, s, o.texts ++ st.texts⟩
  pure (st', [.append objFile (frame (changeObjC.enc o)), .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- `doSnapshot` for a landing that also sets modes (C31-R-modes-fold). -/
def doSnapshotFolded (st : State) (W : Workspace) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (State × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if i ∈ st.store.repo.main then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := snapshotM v W cid deps ⟨agent, intent⟩ st.nextId rd ms
  let some (h, objs) := ObjStore.putObj objHash changeObjC o st.objs | throw "hash collision"
  let some s := st.store.submit o.change | throw "duplicate change id"
  let recs : List (Record Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  let st' : State := ⟨objs, st.log ++ recs, s, o.texts ++ st.texts⟩
  pure (st', [.append objFile (frame (changeObjC.enc o)), .append logFile (writeRecords Codec.bytes recs),
    say s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"])

/-- With nothing to fold it is `doSnapshot` itself. -/
theorem doSnapshotFolded_nil (st : State) (W : Workspace) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) :
    doSnapshotFolded st W on agent intent rd [] = doSnapshot st W on agent intent rd := by
  unfold doSnapshotFolded doSnapshot
  simp only [snapshotM_nil]

/-- What a merge of `main`'s frontier lands. Its only edits settle the files whose sides
are the same bytes (`settleB`). -/
def State.mergeObj (st : State) (info : Meta) : ChangeObj :=
  let b := settleB st.headView (st.frontier.map st.changeView) st.nextId
  ⟨⟨st.nextChange, st.frontier, b.edits, [], info⟩, b.texts⟩

/-- `merge-heads`: submit and land `mergeObj`, whose dependencies are `main`'s frontier. -/
def doMergeHeads (st : State) (agent intent : String) : Except String (State × List Action) := do
  let cid := st.nextChange
  let o := st.mergeObj ⟨agent, intent⟩
  let some (h, objs) := ObjStore.putObj objHash changeObjC o st.objs | throw "hash collision"
  let some s := st.store.submit o.change | throw "duplicate change id"
  let some s := s.land cid | throw "cannot land"
  let recs : List (Record Hash) := [.submit h, .land cid]
  pure (⟨objs, st.log ++ recs, s, o.texts ++ st.texts⟩, [.append objFile (frame (changeObjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs), say s!"change {cid} landed\n"])

/-- **A change whose only edits are mode changes** (C27-R-modes-land), the reference's own:
submitted and landed at once on `main`'s NEWEST change -- the landing whose modes they are --
and never on the frontier, which made a landing's `+x` a join of every head that no check had
seen (2233: four parents, one of them red). It has one tree op per entry at a fresh id, carrying the past the fast expansion derives: this
change's earlier ops newest first, then the view's tree op ids (`expand_chmods`). That order
is `treeExp`'s, and it is what lets the ops of one change share one `seen` instead of each
holding a copy of it. -/
def doChmods (st : State) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (agent intent : String) : Except String (State × List Action) := do
  let cid := st.nextChange
  let seen := sortIds (((st.newestView.get treePath).asTree.ops).map (·.id))
  let es : List (Edit repoRegistry) := ops.zipIdx.map fun ((f, p, n, k), j) =>
    ⟨[], (⟨st.nextId + j, .chmod f p n k,
      ((List.range j).map (st.nextId + ·)).reverse ++ seen⟩ : Tree.Op)⟩
  let o : ChangeObj := ⟨⟨cid, st.newest, es, [], ⟨agent, intent⟩⟩, []⟩
  let some (h, objs) := ObjStore.putObj objHash changeObjC o st.objs | throw "hash collision"
  let some s := st.store.submit o.change | throw "duplicate change id"
  let some s := s.land cid | throw "cannot land"
  let recs : List (Record Hash) := [.submit h, .land cid]
  pure (⟨objs, st.log ++ recs, s, o.texts ++ st.texts⟩, [.append objFile (frame (changeObjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs), say s!"change {cid} landed\n"])

def showView (v : View) (path : Option String) : List Action :=
  let tops := (v.get treePath).asTree.ops
  match TreeK.flatten ⟨tops⟩ with
  -- main has no single flattening, so no path has content to show: that is a
  -- failure, like `no file` and `is conflicted` below, not a line of stdout.
  -- It used to `say` it, so `mochi show PATH` exited 0 and printed
  -- "CONFLICT in the tree" where a caller reads the file's content -- and one
  -- tree conflict makes EVERY path on main unreadable, which is how 699 went
  -- unnoticed while it blocked the fleet (`--remote` already errors here).
  | none => [.err "CONFLICT in the tree\n"]
  | some t =>
    let files := liveFiles tops t
    match path with
    | none => files.map fun (f, p) => match fileLines v f with
      | some _ => say s!"{pathStr p}\n"
      | none => say s!"{pathStr p}  CONFLICT\n"
    | some q => match files.find? (pathStr ·.2 == q) with
      | none => [.err s!"no file {q}\n"]
      | some (f, _) => match fileLines v f with
        | some ls => [.out (joinLines (ls.map (·.2)))]
        | none => [.err s!"{q} is conflicted\n"]

def showLog (st : State) : List Action :=
  st.store.repo.main.filterMap fun i => (st.store.find i).map fun c =>
    say s!"change {c.id} deps {c.deps} by {c.info.agent} {c.info.intent} ({c.edits.length} edits)\n"

/-- Run a command. `objBytes`/`logBytes` are the repository files (empty if
absent), `files` the walk of the snapshot directory. -/
def run (cmd : Cmd) (objBytes logBytes : Bytes) (files : List (List String × Bytes)) : List Action :=
  match cmd with
  | .init => [.mkdir mochiDir, .write objFile [], .write logFile [], say "initialised .mochi\n"]
  -- The effect `mochi recover` must have, as whole-file writes. The shell does
  -- not perform these writes (a truncate then write can lose everything on a
  -- power loss); it runs the WAL recovery protocol, proved to have exactly
  -- this effect (`Mochi.Crash.cli_recover_disk`).
  | .recover =>
    let (os, _) := readFrames objBytes
    let (ls, _) := readFrames logBytes
    [.write objFile (frames os), .write logFile (frames ls), say "recovered\n"]
  | cmd => match load objBytes logBytes with
    | .error e => [.err (e ++ "\n")]
    | .ok st => match cmd with
      | .snapshot _ on ag it rd =>
        if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
        match doSnapshot st (mkWorkspace files) on ag it rd with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")]
      | .log => showLog st
      | .show none p => showView st.headView p
      | .show (some i) p =>
        if i ∈ st.store.repo.main then showView (st.changeView i) p else [.err s!"change {i} has not landed\n"]
      | .merge c => match st.store.land c with
        | some _ => [.append logFile (writeRecords Codec.bytes [.land c]), say s!"change {c} landed\n"]
        | none => [.err s!"cannot land change {c}\n"]
      | .mergeHeads ag it => match doMergeHeads st ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")]
      | .chmods ag it ops => match doChmods st ops ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")]
      | _ => []

/-! ## Correctness -/

/-- The log only grows: a snapshot appends its records. -/
theorem doSnapshot_log {st st' : State} {W on ag it rd acts}
    (h : doSnapshot st W on ag it rd = .ok (st', acts)) : ∃ rs, st'.log = st.log ++ rs := by
  unfold doSnapshot at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp only [reduceCtorEq, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq, Prod.mk.injEq] at h; done)
    | skip
  all_goals
    injection h with h
    cases h
    exact ⟨_, rfl⟩

/-! ### Facts about reachable stores -/

theorem run_snoc {a b c : EStore} (h : EStore.Run a b) (hs : EStore.Step b c) : EStore.Run a c := by
  induction h with
  | refl s => exact .step hs (.refl _)
  | step h1 _ ih => exact .step h1 (ih hs)

def MainIn (s : EStore) : Prop := ∀ i ∈ s.repo.main, i ∈ s.repo.store.map (·.id)

theorem step_main {a b : EStore} (h : EStore.Step a b) (ha : MainIn a) : MainIn b := by
  cases h with
  | submit c hs =>
    simp only [EStore.submit] at hs
    split at hs
    · cases hs
    · cases hs
      intro i hi
      have := ha i hi
      simp only [List.map_append, List.mem_append]
      exact .inl this
  | land i hl =>
    simp only [EStore.land] at hl
    split at hl
    · cases hl
    · next c hc =>
      split at hl
      · cases hl
        intro j hj
        simp only [EStore.landC, List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl
        · exact ha j hj
        · simp only [EStore.find] at hc
          exact List.mem_map_of_mem (List.mem_of_find?_eq_some hc)
      · cases hl

theorem run_main {a b : EStore} (h : EStore.Run a b) (ha : MainIn a) : MainIn b := by
  induction h with
  | refl => exact ha
  | step h1 _ ih => exact ih (step_main h1 ha)

theorem foldl_max_le : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max_le l (max a y)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 x hx

theorem nextChange_fresh (st : State) : st.nextChange ∉ st.store.repo.store.map (·.id) := by
  intro h
  have := (foldl_max_le (st.store.repo.store.map (·.id)) 0).2 _ h
  simp only [State.nextChange] at this
  omega

/-- **Snapshot, end to end**: on a reachable store whose head view is well
formed, `mochi snapshot` either reports a hash collision in the object store
(detected, never hidden), or lands a change after which the head checks out
to exactly the workspace. -/
theorem snapshot_lands {st : State} (hr : EStore.Run EStore.init st.store)
    (hv : st.headView.OK st.nextId) {W : Workspace} (hW : W.WF) (ag it : String) (rd : List (List String)) :
    doSnapshot st W none ag it rd = .error "hash collision" ∨
    ∃ st' acts, doSnapshot st W none ag it rd = .ok (st', acts) ∧
      EStore.Run EStore.init st'.store ∧
      ∃ W', checkout st'.headView = some W' ∧ (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup := by
  have hcorrect := snapshot_correct hv hW st.nextChange st.frontier ⟨ag, it⟩ rd
  have hfresh := SnapMain.snapshot_fresh @diffLines_correct hv hW st.nextChange st.frontier ⟨ag, it⟩ rd
  have hid : (snapshot st.headView W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd).change.id =
      st.nextChange := rfl
  have hdeps : (snapshot st.headView W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd).change.deps =
      st.frontier := rfl
  unfold doSnapshot
  simp only [bind, Except.bind, pure, Except.pure]
  generalize snapshot st.headView W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd = o at hid hdeps hcorrect hfresh ⊢
  let s : EStore := { st.store with repo := { st.store.repo with store := st.store.repo.store ++ [o.change] } }
  have hsub : st.store.submit o.change = some s := by
    simp only [EStore.submit, hid]
    rw [ite_eq_right (nextChange_fresh st)]
  have hfind : s.find st.nextChange = some o.change := by
    simp only [EStore.find, s, List.find?_append]
    rw [List.find?_eq_none.2 fun c hc hce => nextChange_fresh st (by
      simp only [beq_iff_eq] at hce; exact hce ▸ List.mem_map_of_mem hc)]
    simp [hid]
  have hmain : MainIn st.store := run_main hr (fun i hi => absurd hi List.not_mem_nil)
  have hland : s.land st.nextChange = some (s.landC o.change) := by
    simp only [EStore.land, hfind]
    rw [ite_eq_left]
    refine ⟨fun h => nextChange_fresh st (hid ▸ hmain _ h), fun d hd => ?_⟩
    rw [hdeps] at hd
    exact (List.mem_filter.1 hd).1
  cases hput : ObjStore.putObj objHash changeObjC o st.objs with
  | none => left; rfl
  | some ho =>
    obtain ⟨h, objs⟩ := ho
    right
    simp only [hsub, hland]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · exact run_snoc (run_snoc hr (.submit _ hsub)) (.land _ hland)
    · have hrs : EStore.Run EStore.init s := run_snoc hr (.submit _ hsub)
      have hview : (⟨(s.landC o.change).head.get, o.texts ++ st.texts⟩ : View) = st.headView.apply o := by
        simp only [State.headView, View.apply]
        congr 1
        funext p
        refine EStore.landC_head hrs o.change (fun d hd => ?_) (fun p => hfresh p) p
        rw [hdeps] at hd
        exact (List.mem_filter.1 hd).1
      show ∃ W', checkout (⟨(s.landC o.change).head.get, o.texts ++ st.texts⟩ : View) = some W' ∧ _
      rw [hview]
      exact hcorrect

end Mochi.Impl.Cli
