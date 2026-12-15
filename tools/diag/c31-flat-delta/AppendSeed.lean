import Mochi.Shell.FootRead
import Mochi.Foot.FlatDelta
import Mochi.Foot.FlatStore
import Mochi.Foot.ReaderIxFuse

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot Mochi.Disk

/-- Append one genuine causal edit on a new scratch copy of a supplied store.
The input store is read only. The chosen file has the most writers among
positive, nonempty historical documents; this exercises a written-file hit. -/
def main (args : List String) : IO UInt32 := do
  let [seed,out] := args | throw (IO.userError "usage: append-seed READONLY_SEED NEW_COPY")
  if ← (System.FilePath.mk out).pathExists then throw (IO.userError "output already exists")
  IO.FS.createDirAll s!"{out}/.mochi"
  for name in ["objects","log"] do
    let r ← IO.Process.output {cmd := "cp",args := #["--reflink=always",s!"{seed}/.mochi/{name}",s!"{out}/.mochi/{name}"]}
    unless r.exitCode == 0 do throw (IO.userError s!"copy failed: {name}")
  IO.Process.setCurrentDir out
  let ob ← IO.FS.readBinFile ".mochi/objects"
  let lb ← IO.FS.readBinFile ".mochi/log"
  let some D ← Mochi.Shell.FootRead.tables false ob lb | throw (IO.userError "not a clean mapped store")
  let get := changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let deps := depIndex get tabs.op.order
  let data := preparedRunDataWith D none tabs.op tabs.anc deps tabs.keyCache tabs.cols
  let R := snapshotKeysReader data.keys data.store.reads
  let some parent := R.main.back? | throw (IO.userError "empty main")
  let old := flatSavedAt R parent
  let mut best : Option (Nat × List String × List Nat × Nat) := none
  for (f,path) in old.files do
    if let some ids := old.m[f]? then
      unless ids.isEmpty do
        let score := (R.writers (fileKey f)).length
        if score > (best.map (·.2.2.2)).getD 0 then best := some (f,path,ids,score)
  let some (f,path,ids,score) := best | throw (IO.userError "no positive nonempty file")
  let oid := D.small.nextId
  let cid := R.storeOrder.toList.foldl max 0 + 1
  let child : CObj := ⟨cid,[parent],[],⟨"flat-delta-copy","one causal inserted line"⟩,
    [.line "f" [toString f] oid (.ins .start (.atom ids.head!))],[(oid,"flat delta scratch line".toUTF8)]⟩
  let bytes := cobjC.enc child
  let h := objHash bytes
  let newOb := ob ++ frameB bytes.toByteArray
  let tail := (writeRecords Codec.bytes [.submit h,.land cid]).toByteArray
  IO.FS.writeBinFile ".mochi/objects" newOb
  IO.FS.writeBinFile ".mochi/log" (lb ++ tail)
  IO.println s!"scratch append parent={parent} child={cid} op={oid} inode={f} path={path} writers={score} live={ids.length}"
  IO.println s!"objects {ob.size}->{newOb.size}, log {lb.size}->{lb.size+tail.size}"
  return 0
