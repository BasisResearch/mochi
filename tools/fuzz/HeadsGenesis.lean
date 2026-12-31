import Mochi.Impl.Fast.Cli
import Mochi.Impl.Agent.Cli

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- A store as the retired writer could leave it. Each STEP lands one change:
`edit:BASE:FILE:TEXT` writes a file, `exe:BASE:FILE` only marks it executable, and
`idle:BASE` edits nothing. -/
def main (args : List String) : IO Unit := do
  let archive :: steps := args | throw <| IO.userError "expected archive and steps"
  let ws (a b : String) : Workspace := mkWorkspace [(["a.txt"],a.toUTF8.toList),(["b.txt"],b.toUTF8.toList)]
  let fail (s : String) := IO.userError s!"cannot archive {s}"
  let step (st : FState) (s : String) : IO (FState × List Action) := do
    let snap (base : Option ChangeId) (w : Workspace) (ops : List Agent.ModeOp) := do
      let .ok r := if ops == [] then st.doSnapshot w base "old" s [] else st.doSnapshotFolded w base "old" s [] ops
        | throw (fail s)
      pure r
    let (st',acts) ← match s.splitOn ":" with
      | ["first"] => snap none (ws "a\n" "b\n") []
      | ["edit",base,file,text] =>
        let t := text ++ "\n"
        snap (some base.toNat!) (if file == "a" then ws t "b\n" else ws "a\n" t) []
      | ["exe",base,file] =>
        let ops := Agent.modeOpsForInput (st.headView.get treePath).treeOps.toList (some [([file ++ ".txt"],.exe)])
        snap (some base.toNat!) (ws "a\n" "b\n") ops
      | ["idle",base] =>
        let o : CObj := {id := st.nextChange, deps := [base.toNat!], reads := [], info := ⟨"old",s⟩, edits := [], texts := []}
        let bytes := cobjC.enc o
        let some (objs,_) := FObjs.put bytes st.objs | throw (fail s)
        let some n := st.submit o | throw (fail s)
        pure ({n with objs := (← match FObjs.put bytes st.objs with | some p => pure p.2 | none => throw (fail s)), log := st.log ++ [.submit objs]},
          [.append objFile (Impl.frame bytes), .append logFile (writeRecords Codec.bytes [.submit objs])])
      | _ => throw (fail s)
    let id := st.nextChange
    if st'.mainSet.contains id then return (st',acts)
    let some l := st'.land id | throw (fail s)
    let rs : List (Record Cli.Hash) := [.land id]
    return ({l with log := st'.log ++ rs}, acts ++ [.append logFile (writeRecords Codec.bytes rs)])
  let mut st : FState := default
  let mut acts : List Action := []
  for s in "first" :: steps do
    let (n,a) ← step st s
    st := n
    acts := acts ++ a
  let bytes (file : String) := acts.flatMap fun
    | .append f b => if f == file then b else []
    | _ => []
  let dir := System.FilePath.mk archive / ".mochi"
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "objects") (bytes objFile).toByteArray
  IO.FS.writeBinFile (dir / "log") (bytes logFile).toByteArray
  IO.FS.writeFile (dir / "lock") ""
