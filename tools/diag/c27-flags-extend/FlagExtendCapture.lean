import Mochi.Hot.BootTreeCache
import Mochi.Impl.Fast.SnapshotBA
import Mochi.Remote.ReqB
import Mochi.Hot.ViewFilesA

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Remote

/-- Reconstruct the actual archived candidate's causal workspace and reads.
The daemon independently checks this read-only input; verification compares the
appended change to the original object, excluding only the deliberately new intent.
-/
def main (args : List String) : IO Unit := do
  let [dir, target, output] := args | throw (IO.userError "usage: flags_extend_capture STORE CID OUTPUT_PREFIX")
  let some cid := target.toNat? | throw (IO.userError "CID must be a natural")
  let ob ← IO.FS.readBinFile (dir ++ "/.mochi/objects")
  let lb ← IO.FS.readBinFile (dir ++ "/.mochi/log")
  let .ok st := FState.loadB ob lb | throw (IO.userError "capture load")
  let some c := st.changes[cid]? | throw (IO.userError "missing candidate")
  let [base] := c.deps | throw (IO.userError "fixture needs one actual base")
  let some files := viewFilesBA (st.changeView cid) | throw (IO.userError "candidate view must flatten")
  let tops := ((st.changeView base).get treePath).treeOps.toList
  let some tree := TreeK.flatten ⟨tops⟩ | throw (IO.userError "base tree must flatten")
  let tm := firstMap tree
  let reads := c.reads.filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => pathOfM tm (tree.length+1) (.inode f)
    | _ => none
  unless readKeys tops reads == c.reads do throw (IO.userError "ordered reads differ")
  let input : InputB := { files := files, base := (Base.change base).render.toUTF8, now := 1729 }
  let command := ACmd.land c.info.agent (some c.info.agent)
    (c.info.intent ++ "; reconstructed flags extension replay") reads true
  IO.FS.writeBinFile (output ++ ".request.bin") (encodeAgentB command input)
  IO.FS.writeBinFile (output ++ ".original.cobj") (cobjC.enc c).toByteArray
  IO.println s!"reconstructed={cid} base={base} files={files.length} ordered_reads={reads.length} edits={c.edits.length}; graph/facts/policy absent; original RPC unavailable"
