import Mochi.Hot.BootRowsFast
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli

/-- Compare native errors, flag rows, complete checkpoint encoding and record log.
The equality theorem additionally covers every internal state field. -/
def signature : Except String (FState × List (ChangeId × List Flag)) →
    Except String (List UInt8 × List (ChangeId × List Flag) × List UInt8)
  | .error e => .error e
  | .ok (s, rows) => .ok (ckptC.enc (s.toCkpt 0 0 []), rows, writeRecords Codec.bytes s.log)

def check (ob lb : ByteArray) : Bool :=
  match signature (loadRows ob.toList lb.toList), signature (loadRowsHashB ob lb) with
  | .error e, .error f => e == f
  | .ok a, .ok b => decide (a = b)
  | _, _ => false

def fixture : ByteArray × ByteArray := Id.run do
  let os : List CObj := [
    ⟨1, [], [], ⟨"setup", "tree"⟩, [.tree 1 (.mk .root "f.txt" .file)], []⟩,
    ⟨2, [1], [fileKey 1], ⟨"alice", "edit"⟩,
      [.line "f" ["1"] 2 (.ins .start .stop)], [(2, "alice".toUTF8)]⟩,
    ⟨3, [1], [fileKey 1], ⟨"bob", "concurrent"⟩,
      [.line "f" ["1"] 3 (.ins .start .stop)], [(3, "bob".toUTF8)]⟩]
  let obj := (os.flatMap fun o => frame (cobjC.enc o)).toByteArray
  let records := os.flatMap fun o => [.submit (objHash (cobjC.enc o)), .land o.id]
  return (obj, (writeRecords Codec.bytes records).toByteArray)

def main : IO Unit := do
  let (ob, lb) := fixture
  let mut cases := 0
  let mut mismatches := 0
  -- Every truncation in either file, complete frames with invalid payloads,
  -- repeated content-addressed objects, missing objects and illegal landings.
  let inputs := [ByteArray.empty, ob, ob ++ ob, (frame []).toByteArray,
      (frame [255, 1, 7]).toByteArray]
  for o in inputs do
    for l in [ByteArray.empty, lb, lb ++ lb,
        (writeRecords Codec.bytes [.land 999]).toByteArray,
        (writeRecords Codec.bytes [.submit []]).toByteArray,
        (frame [255]).toByteArray] do
      cases := cases + 1
      if !check o l then mismatches := mismatches + 1
  for n in List.range (ob.size + 1) do
    cases := cases + 1
    if !check (ob.extract 0 n) lb then mismatches := mismatches + 1
  for n in List.range (lb.size + 1) do
    cases := cases + 1
    if !check ob (lb.extract 0 n) then mismatches := mismatches + 1
  let .ok (_, rows) := loadRowsHashB ob lb | throw (IO.userError "fixture must load")
  unless !rows.isEmpty do throw (IO.userError "fixture must contain flagged landings")
  IO.println s!"cases {cases}; flagged {rows.length}; mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "cold flags mismatch")
