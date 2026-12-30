import Mochi.Impl.Fast.Snapshot
import Mochi.Impl.Fast.SnapshotFast
import Mochi.Impl.Fast.Settle

/-!
# The fast `mochi` command

`Cli.run` with the fast store, fast views and compact change objects. Same
commands, same actions, same output text. The on-disk object format is the
compact `cobjC`. To be proved: loading and every command refine the
reference `Cli` through `CObj.expand` (`Fast/CliProof.lean`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

namespace FState

def replay (st : FState) : Record Cli.Hash → Except String FState
  | .submit h => do
    let some o := st.objs.getObj cobjC h | throw s!"missing or undecodable object"
    let some s := st.submit o | throw s!"duplicate change {o.id}"
    pure { s with log := st.log ++ [.submit h] }
  | .land c => do
    let some s := st.land c | throw s!"cannot land change {c}"
    pure { s with log := st.log ++ [.land c] }

def load (objBytes logBytes : Bytes) : Except String FState := do
  let (objs, otail) := readFrames objBytes
  unless otail.isEmpty do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {}
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes logBytes
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM replay { (default : FState) with objs := os }

def headView (st : FState) : FView := ⟨st.env, st.head.get, st.texts⟩

def changeView (st : FState) (i : ChangeId) : FView := ⟨st.env, st.snapAt i, st.texts⟩

def doSnapshot (st : FState) (W : Workspace) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) : Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := v.snapshot W cid deps ⟨agent, intent⟩ st.nextId rd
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

/-- **A change that only sets modes** (C27-R-modes). Each entry is an inode, the place its
author saw it at, and the kind it should have; the change lands on main's newest change
(`newest`), so it never joins heads.
This is how a mode reaches the store without the snapshot having to carry one: `mogi import`
reads git's modes and lands them here, and the mirror can land a CHANGED mode (including
dropping a bit), which keepmodes could never do. With no entries it is a merge of the head
with nothing, so it is never worth landing -- callers check first. -/
def doChmods (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (agent intent : String) : Except String (FState × List Action) := do
  let cid := st.nextChange
  let edits : List CEdit := ms.zipIdx.map fun ((f, p, n, k), j) =>
    .tree (st.nextId + j) (.chmod f p n k)
  let o : CObj := ⟨cid, st.newest, [], ⟨agent, intent⟩, edits, []⟩
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let some s := s.land cid | throw "cannot land"
  let recs : List (Record Cli.Hash) := [.submit h, .land cid]
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs), say s!"change {cid} landed\n"])

/-- What a merge of the frontier lands, on the fast store. -/
def mergeObj (st : FState) (info : Meta) : CObj :=
  mergeOf st.nextChange st.frontier info st.nextId (st.headView.get treePath).treeOps.toList
    st.headView.shown (st.frontier.map fun i => (st.changeView i).shown)

def doMergeHeads (st : FState) (agent intent : String) : Except String (FState × List Action) := do
  let cid := st.nextChange
  let o := st.mergeObj ⟨agent, intent⟩
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let some s := ({ st with objs } : FState).submit o | throw "duplicate change id"
  let some s := s.land cid | throw "cannot land"
  let recs : List (Record Cli.Hash) := [.submit h, .land cid]
  pure ({ s with log := st.log ++ recs }, [.append objFile (frame (cobjC.enc o)),
    .append logFile (writeRecords Codec.bytes recs), say s!"change {cid} landed\n"])

def showView (v : FView) (path : Option String) : List Action :=
  let tops := (v.get treePath).treeOps.toList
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
    | none => files.map fun (f, p) => match v.fileLines f with
      | some _ => say s!"{pathStr p}\n"
      | none => say s!"{pathStr p}  CONFLICT\n"
    | some q => match files.find? (pathStr ·.2 == q) with
      | none => [.err s!"no file {q}\n"]
      | some (f, _) => match v.fileLines f with
        | some ls => [.out (joinLines (ls.map (·.2)))]
        | none => [.err s!"{q} is conflicted\n"]

def showLog (st : FState) : List Action :=
  st.main.toList.filterMap fun i => st.changes[i]?.map fun c =>
    say s!"change {c.id} deps {c.deps} by {c.info.agent} {c.info.intent} ({c.edits.length} edits)\n"

/-- `doSnapshot` for a landing that also sets modes: ONE numbered change carrying the
content and the modes. Beside `doSnapshot`, never a widening of it. The modes are folded
into the SAME builder (`FView.snapshotM`), so their ids come from `st.nextId`; the earlier
`CObj.withModeEdits` seeded its counter at 0 and mis-numbered a landing with no content
edits. -/
def doSnapshotFolded (st : FState) (W : Workspace) (on : Option ChangeId) (agent intent : String)
    (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    Except String (FState × List Action) := do
  let (v, deps) ← match on with
    | none => pure (st.headView, st.frontier)
    | some i =>
      if st.mainSet.contains i then pure (st.changeView i, [i])
      else throw s!"change {i} has not landed"
  let cid := st.nextChange
  let o := v.snapshotM W cid deps ⟨agent, intent⟩ st.nextId rd ms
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

/-- The folded snapshot with nothing to fold IS the snapshot, so no landing without mode
ops can take a different route through this change than it took before. -/
theorem doSnapshotFolded_nil (st : FState) (W : Workspace) (on : Option ChangeId)
    (agent intent : String) (rd : List (List String)) :
    st.doSnapshotFolded W on agent intent rd [] = st.doSnapshot W on agent intent rd := by
  unfold doSnapshotFolded doSnapshot
  simp

#print axioms doSnapshotFolded_nil

end FState

def run (cmd : Cmd) (objBytes logBytes : Bytes) (files : List (List String × Bytes)) : List Action :=
  match cmd with
  | .init => [.mkdir mochiDir, .write objFile [], .write logFile [], say "initialised .mochi\n"]
  -- not performed by the shell; see `Cli.run .recover`
  | .recover =>
    let (os, _) := readFrames objBytes
    let (ls, _) := readFrames logBytes
    [.write objFile (frames os), .write logFile (frames ls), say "recovered\n"]
  | cmd => match FState.load objBytes logBytes with
    | .error e => [.err (e ++ "\n")]
    | .ok st => match cmd with
      | .snapshot _ on ag it rd =>
        if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
        match st.doSnapshot (mkWorkspace files) on ag it rd with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")]
      | .log => st.showLog
      | .show none p => FState.showView st.headView p
      | .show (some i) p =>
        if st.mainSet.contains i then FState.showView (st.changeView i) p
        else [.err s!"change {i} has not landed\n"]
      | .mergeHeads ag it => match st.doMergeHeads ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")]
      | .chmods ag it ops => match st.doChmods ops ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")]
      | .merge c => match st.land c with
        | some _ => [.append logFile (writeRecords Codec.bytes [.land c]), say s!"change {c} landed\n"]
        | none => [.err s!"cannot land change {c}\n"]
      | _ => []

end Mochi.Impl.Fast
