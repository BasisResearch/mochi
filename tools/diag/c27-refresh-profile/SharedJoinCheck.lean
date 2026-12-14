import Mochi.Hot.BootShared
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli

/-- Compare native errors, flag rows, complete checkpoint encoding and record log.
The equality theorem additionally covers every internal state field. -/
def sharedSignature : Except String (FState × List (ChangeId × List Flag)) →
    Except String (List UInt8 × List (ChangeId × List Flag) × List UInt8)
  | .error e => .error e
  | .ok (s, rows) => .ok (ckptC.enc (s.toCkpt 0 0 []), rows, writeRecords Codec.bytes s.log)

def sharedCheck (ob lb : ByteArray) : Bool :=
  match sharedSignature (loadRows ob.toList lb.toList), sharedSignature (loadRowsHashB ob lb) with
  | .error e, .error f => e == f
  | .ok a, .ok b => decide (a = b)
  | _, _ => false

def sharedFixture : ByteArray × ByteArray := Id.run do
  let os : List CObj := [
    ⟨1, [], [], ⟨"setup", "tree"⟩, [.tree 1 (.mk .root "f.txt" .file)], []⟩,
    ⟨2, [1], [fileKey 1], ⟨"alice", "edit"⟩,
      [.line "f" ["1"] 2 (.ins .start .stop)], [(2, "alice".toUTF8)]⟩,
    ⟨3, [1], [fileKey 1], ⟨"bob", "concurrent"⟩,
      [.line "f" ["1"] 3 (.ins .start .stop)], [(3, "bob".toUTF8)]⟩]
  let obj := (os.flatMap fun o => frame (cobjC.enc o)).toByteArray
  let records := os.flatMap fun o => [.submit (objHash (cobjC.enc o)), .land o.id]
  return (obj, (writeRecords Codec.bytes records).toByteArray)

def lineSignature (s : FL) :=
  (s.opsRev, s.has.toList, s.verts.toList, s.edgesRev, s.inc.toList,
   s.dead.toList, s.dels.toList)

/-- Separate original body, so native comparisons retain the original merge. -/
def referenceJoin (E : Env) (a b : FL) : FL :=
  if b.opsRev.isEmpty then a else FL.apply E b.ops a

theorem referenceJoin_eq (E : Env) (a b : FL) : referenceJoin E a b = FL.join E a b := rfl

def main : IO Unit := do
  let (ob, lb) := sharedFixture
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
      if !sharedCheck o l then mismatches := mismatches + 1
  for n in List.range (ob.size + 1) do
    cases := cases + 1
    if !sharedCheck (ob.extract 0 n) lb then mismatches := mismatches + 1
  for n in List.range (lb.size + 1) do
    cases := cases + 1
    if !sharedCheck ob (lb.extract 0 n) then mismatches := mismatches + 1
  for n in List.range 40 do
    let os : List CObj := [
      ⟨1, [], [], ⟨"a", "initial"⟩, [.line "f" ["9"] 1 (.ins .start .stop)], []⟩,
      ⟨2, [1], [], ⟨"b", "left"⟩, [.line "f" ["9"] 2 (.ins (.atom 1) .stop)], []⟩,
      ⟨3, [1], [], ⟨"c", "right"⟩, [.line "f" ["9"] (n % 5) (.del (n % 4))], []⟩,
      ⟨4, (if n % 3 == 0 then [2,3] else if n % 3 == 1 then [2,2,3] else [3,2]),
       [], ⟨"d", "merge"⟩, [.line "f" ["9"] 5 (.ins .start .stop)], []⟩]
    let objects := (os.flatMap fun o => frame (cobjC.enc o)).toByteArray
    let records := os.flatMap fun o => [.submit (objHash (cobjC.enc o)), .land o.id]
    cases := cases + 1
    if !sharedCheck objects (writeRecords Codec.bytes records).toByteArray then
      mismatches := mismatches + 1
  let .ok (_, rows) := loadRowsHashB ob lb | throw (IO.userError "fixture must load")
  unless !rows.isEmpty do throw (IO.userError "fixture must contain flagged landings")
  let raw := [((1, Lines.Raw.ins .start .stop)), (2, Lines.Raw.ins (.atom 1) .stop),
    (3, Lines.Raw.del 1), (1, Lines.Raw.del 2)]
  let E := ((default : Env).addChange 1 []).addOps 1 raw |>.1
  let mut joins := 0
  for n in List.range 32 do
    let ids := (List.range (n % 9)).map (fun x => (x * 7 + n) % 8)
    let a := FL.apply E ids FL.empty
    let ha := FL.apply_hasOK E ids FL.empty LP.hasOK_empty
    for m in List.range 32 do
      let bs := [(List.range (m % 10)).map (fun x => (x + m) % 8), a.opsRev]
      for rev in bs do
        -- The right-hand snapshot need not have a consistent index.
        let b : FL := { opsRev := rev }
        joins := joins + 1
        if lineSignature (FL.joinShared E a b ha) != lineSignature (referenceJoin E a b) then
          mismatches := mismatches + 1
  IO.println s!"join_cases {joins}"
  IO.println s!"cases {cases}; flagged {rows.length}; mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "cold flags mismatch")
