import Mochi.Impl.Fast.LoadB
import Mochi.Impl.Agent.Reach

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure Row where
  id : Nat
  deps : List Nat
  tree : List (Nat × Tree.Raw)
  lineKeys : List Path
  lineCount : Nat

private def row (o : CObj) : Row :=
  ⟨o.id, o.deps, o.edits.filterMap (fun e => match e with | .tree i r => some (i,r) | _ => none),
   (o.edits.filterMap fun e => match e with | .line k ks .. => some (k::ks) | _ => none).eraseDups,
   o.edits.foldl (fun n e => match e with | .line .. => n+1 | _ => n) 0⟩

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: objects STORE")
  let ob ← IO.FS.readBinFile (System.FilePath.mk dir / ".mochi/objects")
  let (frames, endPos) := readFramesB ob 0
  unless endPos == ob.size do throw (IO.userError "torn frames")
  let wanted := [689,690,692,693,694,699,701,702,703,705,707]
  let mut rows : List Row := []
  let mut edges : List (Nat × Nat) := []
  for b in frames do
    let some (id, off) := BCodec.decNatB b 0 | throw (IO.userError "bad object id")
    let some (deps, _) := (BCodec.list BCodec.nat).dec b off | throw (IO.userError "bad object deps")
    edges := edges ++ deps.map (id,·)
    if wanted.contains id then
      let some o := cobjB.decode b | throw (IO.userError s!"bad object {id}")
      let r := row o
      let mk := r.tree.filter fun (_,a) => match a with | .mk .. => true | _ => false
      let rm := r.tree.filter fun (_,a) => match a with | .rm .. => true | _ => false
      let mv := r.tree.filter fun (_,a) => match a with | .mv .. => true | _ => false
      IO.println s!"object={id} deps={reprStr deps} tree_mk={mk.length} tree_rm={rm.length} tree_mv={mv.length} line_keys={r.lineKeys.length} line_ops={r.lineCount}"
      if id == 699 then IO.println s!"keys699={reprStr r.lineKeys}"
      rows := rows ++ [r]
  for a in [694,699,701,705] do
    for b in [690,692,697,702,703,707] do
      IO.println s!"ancestor from={a} to={b} reachable={reachB edges a b}"
  let some r702 := rows.find? (·.id == 702) | throw (IO.userError "no702")
  let some r705 := rows.find? (·.id == 705) | throw (IO.userError "no705")
  for change in [702,707] do
    let some rc := rows.find? (·.id == change) | throw (IO.userError s!"no{change}")
    for (id,raw) in rc.tree do
      IO.println s!"tree{change} id={id} raw={reprStr raw}"
      if let .mk (.inode parent) name _ := raw then
        let parentRemoved := r705.tree.any fun (_,raw) => match raw with | .rm f => f == parent | _ => false
        let fileRemoved := r705.tree.any fun (_,raw) => match raw with | .rm f => f == id | _ => false
        let sameNameMade := r705.tree.filter fun (_,raw) => match raw with | .mk _ n _ => n == name | _ => false
        IO.println s!"new{change}file={name} inode={id} parent={parent} parentRemoved705={parentRemoved} fileRemoved705={fileRemoved} sameNameMade705={reprStr sameNameMade}"
  for f in [467433,568086,778955] do
    let removed := r705.tree.any fun (_,raw) => match raw with | .rm n => n == f | _ => false
    let wrote702 := r702.lineKeys.contains (fileKey f)
    let wrote703 := (rows.find? (·.id == 703)).any (·.lineKeys.contains (fileKey f))
    IO.println s!"droppedCheck inode={f} removed705={removed} written702={wrote702} written703={wrote703}"
