import Mochi.Hot.BootFlatLinks

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-! Fresh insertions after a real fork keep headIs=none. This exercises the
new daemon replay path, rather than the old deletion-only growth cache. -/
def main (args : List String) : IO UInt32 := do
  let [out,lines,appends] := args | throw (IO.userError "usage: seed OUT LINES APPENDS")
  let some n := lines.toNat? | throw (IO.userError "invalid lines")
  let some d := appends.toNat? | throw (IO.userError "invalid appends")
  unless n > 0 && d > 0 do throw (IO.userError "positive sizes required")
  if ← System.FilePath.pathExists out then throw (IO.userError "output already exists")
  let edits := (List.range n).map fun k =>
    CEdit.line "f" ["1"] (k+2) (.ins (if k == 0 then .start else .atom (k+1)) .stop)
  let first : CObj := ⟨1,[],[],⟨"head-docs-check","initial file"⟩,
    .tree 1 (.mk .root "lines" .file)::edits,
    (List.range n).map fun k => (k+2,"line".toUTF8)⟩
  let forks : List CObj := [
    ⟨2,[1],[],⟨"head-docs-check","fork a"⟩,[],[]⟩,
    ⟨3,[1],[],⟨"head-docs-check","fork b"⟩,[],[]⟩]
  let tail := (List.range d).map fun k =>
    (⟨k+4,(if k == 0 then [2,3] else [k+3]),[],⟨"head-docs-check","fresh line"⟩,
      [.line "f" ["1"] (n+2+k) (.ins (.atom (n+1+k)) .stop)],
      [(n+2+k,"new line".toUTF8)]⟩ : CObj)
  let changes := first::(forks++tail)
  let encoded := changes.map fun o =>
    let bytes := cobjC.enc o
    (objHash bytes,bytes.toByteArray)
  let ob := framesB (encoded.map Prod.snd)
  let records := (changes.zip encoded).flatMap fun (o,p) => [.submit p.1,.land o.id]
  let lb := (writeRecords Codec.bytes records).toByteArray
  IO.FS.createDirAll s!"{out}/.mochi"
  IO.FS.writeBinFile s!"{out}/.mochi/objects" ob
  IO.FS.writeBinFile s!"{out}/.mochi/log" lb
  IO.println s!"lines={n} appends={d} landings={d+3} objects={ob.size} log={lb.size}"
  return 0
