import Mochi.Remote.HeadCk
import Mochi.Impl.Agent.Resolve
import Mochi.Impl.Fast.LoadB
import Mochi.Hot.LandB
import Mochi.Hot.ResolveThin

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def files (v : FView) : Option (List (Nat × List String)) :=
  let ops := (v.get treePath).treeOps.toList
  (TreeK.flatten ⟨ops⟩).map (liveFiles ops)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: trace STORE")
  let ob ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/objects")
  let lb ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/log")
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw (IO.userError "torn object frames")
  let some os := objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) ({} : FObjs)
    | throw (IO.userError "object collision")
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw (IO.userError "torn records")
  let some rs := rs | throw (IO.userError "undecodable records")
  let mut st : FState := { (default : FState) with objs := os }
  let mut before699 : Option FState := none
  for record in rs do
    if let .submit h := record then
      if (st.objs.getObj cobjC h).any (·.id == 699) then before699 := some st
    if let .land id := record then
      if id ≥ 687 && id ≤ 699 then
        let some o := st.changes[id]? | throw (IO.userError "missing object")
        IO.println s!"beforeLand={id} deps={reprStr o.deps} frontier={reprStr st.frontier} agent={o.info.agent}"
    match st.replay record with
    | .error e => throw (IO.userError s!"replay error at {reprStr record}: {e}")
    | .ok next => st := next
    if let .land id := record then
      if id ≥ 687 && id ≤ 699 then
        IO.println s!"land={id} ownFiles={reprStr ((files (st.changeView id)).map List.length)} headFiles={reprStr ((files st.headView).map List.length)}"
      if id == 699 then
        let some pre := before699 | throw (IO.userError "missing pre699")
        let some o := st.changes[699]? | throw (IO.userError "missing699")
        let some own := files (st.changeView 699) | throw (IO.userError "bad own699 tree")
        let base := (files (pre.changeView 694)).getD []
        let main := (files pre.headView).getD []
        let added := own.filter fun e => !base.any (·.2 == e.2)
        for (f, path) in added do
          let old := (main.find? (·.2 == path)).map (·.1)
          let equalBytes := old.any fun old =>
            ((pre.headView.fileLines old).map fun ls => joinLines (ls.map (·.2))) ==
            (((st.changeView 699).fileLines f).map fun ls => joinLines (ls.map (·.2)))
          IO.println s!"newInOwn699={f} path={reprStr path} existingInHead={reprStr old} bytesEqual={equalBytes}"
        let some W := viewFilesB (st.changeView 699) | throw (IO.userError "conflicted own699 lines")
        let rd := o.reads.filterMap fun key =>
          (base.find? fun (f,_) => fileKey f == key).map (·.2)
        let rebuilt := (pre.changeView 694).snapshotB W 699 o.deps o.info pre.nextId rd
        IO.println s!"rebuilt699Equal={cobjC.enc rebuilt == cobjC.enc o} rebuiltExceptReadsEqual={cobjC.enc { rebuilt with reads := o.reads } == cobjC.enc o} readsEqual={rebuilt.reads == o.reads} preNextId={pre.nextId} newOwnFiles={added.length} workspaceFiles={W.length}"
        let enc := cobjC.enc o
        let startExtend ← IO.monoMsNow
        let extended := pre.extend [enc] (([.submit (objHash enc), .land 699] : List (Record Cli.Hash)).map (Record.codec Codec.bytes).enc)
        let extendedOK := extended.toOption.any fun s => (files s.headView).isNone
        IO.println s!"extended699InvalidHead={extendedOK}"
        let extendMs := (← IO.monoMsNow) - startExtend
        IO.println s!"extendAndAfterFlattenMs={extendMs}"
        IO.println s!"baseOnChange694={reprStr (baseOn pre (.change 694))} beforeTreeClean={(files pre.headView).isSome} afterTreeClean={(files st.headView).isSome}"
        match Agent.ResolveThin.report st 699 with
        | .error e => IO.println s!"reportError={e}"
        | .ok (_, _, r) => IO.println s!"flags699={reprStr (r.flags.map fun f => match f with | .clean => "clean" | .stale => "stale" | .conflicted => "conflicted")} conflictKeys699={reprStr r.conflicts}"
        let mut okCount := 0
        let beforeStart ← IO.monoMsNow
        for _ in [0:20] do
          if (TreeK.flatten ⟨(pre.headView.get treePath).treeOps.toList⟩).isSome then okCount := okCount + 1
        let beforeMs := (← IO.monoMsNow) - beforeStart
        let afterStart ← IO.monoMsNow
        for _ in [0:20] do
          if (TreeK.flatten ⟨(st.headView.get treePath).treeOps.toList⟩).isNone then okCount := okCount + 1
        let afterMs := (← IO.monoMsNow) - afterStart
        IO.println s!"twentyBeforeFlattenMs={beforeMs} twentyAfterFlattenMs={afterMs} outcomes={okCount}"
        break
