import Mochi.Impl.Fast.Cli
import Mochi.Impl.Agent.Cli

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- One archived landing on `base`, as the retired writer recorded it. -/
def landOn (st : FState) (base : ChangeId) (ws : Workspace) (agent : String)
    (reads : List (List String)) : IO (FState × List Action) := do
  let .ok (st, acts) := st.doSnapshot ws (some base) agent s!"{agent} edit" reads
    | throw <| IO.userError "invalid archived edit"
  let some cid := st.changes.toList.map Prod.fst |>.max? | throw <| IO.userError "no archived edit"
  let some landed := st.land cid | throw <| IO.userError "cannot land archived edit"
  let recs : List (Record Cli.Hash) := [.land cid]
  return ({ landed with log := st.log ++ recs }, acts ++ [.append logFile (writeRecords Codec.bytes recs)])

-- The offline migrator verifies this test archive before use. With LEFT, RIGHT, BOTH and READS
-- the archive also holds what the retired writer could leave behind: two landings on
-- change 1, the second of which read a file the first one changed, and their merge.
def main (args : List String) : IO Unit := do
  let source :: archive :: paths :: stale := args
    | throw <| IO.userError "expected source, archive, paths"
  let rows ← ((← IO.FS.readFile paths).splitOn "\n" |>.filter (· != "")).mapM fun row => do
    let kind : Tree.Kind ← match row.toList.head? with
      | some 'f' => pure .file
      | some 'x' => pure .exe
      | some 'l' => pure .link
      | _ => throw <| IO.userError "invalid fixture kind"
    let path : String := (row.drop 1).toString
    return ((path.splitOn "/", (← IO.FS.readBinFile (System.FilePath.mk source / path)).toList), kind)
  let ws := mkWorkspace (rows.map Prod.fst)
  unless wfB ws do throw <| IO.userError "invalid genesis tree"
  let empty : FState := default
  -- Resolve path modes against the inodes allocated by the content builder.
  -- Only the folded change is serialized.
  let modes := rows.filterMap fun ((path, _), kind) =>
    if kind == .file then none else some (path, kind)
  let .ok (preview, _) := empty.doSnapshot ws none "fixture" "genesis" []
    | throw <| IO.userError "invalid genesis files"
  let ops := Agent.modeOpsForInput (preview.headView.get treePath).treeOps.toList (some modes)
  unless ops.length == modes.length do throw <| IO.userError "unresolved genesis mode"
  let .ok (first, acts) := empty.doSnapshotFolded ws none "fixture" "genesis" [] ops
    | throw <| IO.userError "invalid genesis snapshot"
  let acts ← match stale with
    | [] => pure acts
    | [left, right, both, reads] => do
      let tree (dir : String) : IO Workspace := return mkWorkspace (← rows.mapM fun ((path, _), _) =>
        return (path, (← IO.FS.readBinFile (System.FilePath.mk dir / pathStr path)).toList))
      let (st, a) ← landOn first 1 (← tree left) "left" []
      let (st, b) ← landOn st 1 (← tree right) "right" [reads.splitOn "/"]
      let .ok (_, c) := st.doSnapshot (← tree both) none "fixture" "merge" []
        | throw <| IO.userError "invalid archived merge"
      pure (acts ++ a ++ b ++ c)
    | _ => throw <| IO.userError "expected left, right, their merge and the path right read"
  let bytes (file : String) := acts.flatMap fun
    | .append f b => if f == file then b else []
    | _ => []
  let dir := System.FilePath.mk archive / ".mochi"
  IO.FS.createDir dir
  IO.FS.writeBinFile (dir / "objects") ⟨(bytes ".mochi/objects").toArray⟩
  IO.FS.writeBinFile (dir / "log") ⟨(bytes ".mochi/log").toArray⟩
  IO.FS.writeFile (dir / "lock") ""
