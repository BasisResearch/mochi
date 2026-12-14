import Mochi.Remote.BootRowsOnce
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Remote Mochi.Crash
namespace BootOnceCheck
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


abbrev SnapSignature := List UInt8 × List UInt8 × (String × Option (List UInt8 × List (ChangeId × List Flag) × List UInt8))

def snapSig (s : SnapT) : SnapSignature :=
  let encoded := match signature (s.st.map fun st => (st, [])) with
    | .error e => (e, none)
    | .ok v => ("", some v)
  (s.bytes.toList, s.l.toList, encoded)

def stateSig : DStateT → Option (Nat × Nat × SnapSignature × SnapSignature)
  | .pub s (.wal (.serve a b) (some t) none false) => some (a,b,snapSig s,snapSig t)
  | _ => none

def seedOK (got : SnapT × Option BootRowSeed) (ob lb : ByteArray) : Bool :=
  match signature (loadRows ob.toList lb.toList), got.2 with
  | .error _, none => true
  | .ok (_, rows, _), some seed => rows == seed.rows && (snapSig seed.snap == snapSig got.1)
  | _, _ => false

def checkOne (ob lb : ByteArray) : Bool := Id.run do
  let got := bootSnapshotRows ob lb
  if snapSig got.1 != snapSig (SnapT.bootArrays ob lb) || !seedOK got ob lb then return false
  for dirty in [Ret.enoent,.ok,.err,.data [],.wrote 0,.short 1,.eexist] do
    if ((fastBootArraysRows ob lb dirty).map (fun x => stateSig x.1)) !=
        ((fastBootArrays ob lb dirty).map stateSig) then return false
  let co := ob.toList
  let cl := lb.toList
  let old := fastBootNext (.wal (.fastRec co cl) none none false)
  let new := fastBootNextRows (.wal (.fastRec co cl) none none false)
  if (old.map stateSig) != (new.map fun x => stateSig x.1) then return false
  let recovered := DStateT.wal (.recovered co cl) none none false
  -- Exact recovered observations, both copies of the boot snapshot and control sizes.
  let mk := fun _ _ _ => (⟨none, [], .fail "unused"⟩ : Plan)
  match (dNextRows mk recovered).1, dNextT mk recovered with
  | .emit (.recovered os ls) k, .emit (.recovered ot lt) j =>
    return (os == ot && ls == lt && stateSig k == stateSig j)
  | _, _ => return false

end BootOnceCheck
open BootOnceCheck in
def main : IO Unit := do
  let (ob, lb) := fixture
  let mut cases := 0
  let mut mismatches := 0
  let inputs := [ByteArray.empty, ob, ob ++ ob, (frame []).toByteArray, (frame [255,1,7]).toByteArray]
  for o in inputs do
    for l in [ByteArray.empty,lb,lb ++ lb,(writeRecords Codec.bytes [.land 999]).toByteArray,
        (writeRecords Codec.bytes [.submit []]).toByteArray,(frame [255]).toByteArray] do
      cases := cases + 1
      if !checkOne o l then mismatches := mismatches + 1
  for n in List.range (ob.size + 1) do
    cases := cases + 1
    if !checkOne (ob.extract 0 n) lb then mismatches := mismatches + 1
  for n in List.range (lb.size + 1) do
    cases := cases + 1
    if !checkOne ob (lb.extract 0 n) then mismatches := mismatches + 1
  IO.println s!"boot_cases {cases}; 7 dirty marker kinds + fast/recovered + seed/state/rows per case; mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "joint boot mismatch")
