import Mochi.Hot.BootFlatGrowth

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- A real encoded store whose first landing inserts a file, followed by
one-parent deletes. It isolates replay-cache use in the actual daemon. -/
def main (args : List String) : IO UInt32 := do
  let [out,count,deletes] := args | throw (IO.userError "usage: seed OUT LINES DELETES")
  let some n := count.toNat? | throw (IO.userError "invalid line count")
  let some d := deletes.toNat? | throw (IO.userError "invalid delete count")
  unless 0 < d && d < n do throw (IO.userError "need 0 < deletes < lines")
  if ← System.FilePath.pathExists out then throw (IO.userError "output already exists")
  let edits := (List.range n).map fun k =>
    CEdit.line "f" ["1"] (k+2) (.ins (if k == 0 then .start else .atom (k+1)) .stop)
  let first : CObj := ⟨1,[],[],⟨"cache-check","insert lines"⟩,
    .tree 1 (.mk .root "lines" .file) :: edits,
    (List.range n).map fun k => (k+2,"line".toUTF8)⟩
  let tail := (List.range d).map fun k =>
    (⟨k+2,[k+1],[],⟨"cache-check","delete one live line"⟩,
      [.line "f" ["1"] (n+2+k) (.del (k+2))],[]⟩ : CObj)
  let changes := first::tail
  let encoded := changes.map fun o =>
    let bytes := cobjC.enc o
    (objHash bytes,bytes.toByteArray)
  let ob := framesB (encoded.map Prod.snd)
  let records := (changes.zip encoded).flatMap fun (o,p) => [.submit p.1,.land o.id]
  let lb := (writeRecords Codec.bytes records).toByteArray
  IO.FS.createDirAll s!"{out}/.mochi"
  IO.FS.writeBinFile s!"{out}/.mochi/objects" ob
  IO.FS.writeBinFile s!"{out}/.mochi/log" lb
  IO.println s!"lines={n} deletes={d} landings={d+1} objects={ob.size} log={lb.size}"
  return 0
