import Mochi.Hot.BootTreeCache
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Impl.TreeK Mochi.Tree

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


def generated (seed : Nat) : List Tree.Op :=
  (List.range (seed % 9)).map fun k =>
    let n := seed / (k + 1) + k
    let id := n % 5
    let p := if n % 3 == 0 then Parent.root else .inode ((n / 3) % 5)
    let raw := match n % 4 with
      | 0 => Raw.mk p (toString (n % 2)) .file
      | 1 => Raw.mk p (toString (n % 2)) .dir
      | 2 => Raw.mv ((n / 4) % 5) p (toString (n % 2))
      | _ => Raw.rm ((n / 4) % 5)
    ⟨id, raw, (List.range (n % 8)).map (fun j => (j + n) % 5)⟩

/-- Independent old body: no public flatten/loader entry-point replacement. -/
def originalFlatten (ops : List Tree.Op) : Option (List (Inode × Loc)) :=
  (placesOfF ops).bind fun t => if rootedAllF t && distinctF t then some t else none

theorem originalFlatten_eq (ops : List Tree.Op) : originalFlatten ops = flatten ⟨ops⟩ := by
  rw [flatten_eq_flattenF]
  rfl

def treeLoadCheck (ob lb : ByteArray) : Bool :=
  match signature (loadRows ob.toList lb.toList), signature (loadRowsTreeB ob lb) with
  | .error a, .error b => a == b
  | .ok a, .ok b => decide (a = b)
  | _, _ => false

def main : IO Unit := do
  let mut cache : PlaceCache := {}
  let mut cases := 0
  let mut dirty := 0
  let mut mismatches := 0
  for seed in List.range 2000 do
    let ops := generated seed
    -- Warm cache, repeats, growth, shrinkage, reorder, changed pasts, stale cache.
    for current in [ops, ops, ops ++ ops, ops.reverse, ops.take (seed % 3),
        ops.map (fun o => {o with past := o.id :: o.past}), []] do
      let (got, next) := flattenCached ⟨current⟩ cache
      let want := originalFlatten current
      if got != want then mismatches := mismatches + 1
      if want.isNone then dirty := dirty + 1
      cache := next
      cases := cases + 1
  IO.println s!"tree_cases {cases}; dirty {dirty}; mismatches {mismatches}"
  let (ob, lb) := fixture
  let mut loads := 0
  for o in [ByteArray.empty, ob, ob ++ ob, (frame []).toByteArray, (frame [255,1,7]).toByteArray] do
    for l in [ByteArray.empty, lb, lb ++ lb, (writeRecords Codec.bytes [.land 999]).toByteArray,
        (writeRecords Codec.bytes [.submit []]).toByteArray, (frame [255]).toByteArray] do
      loads := loads + 1
      if !treeLoadCheck o l then mismatches := mismatches + 1
  for n in List.range (ob.size + 1) do
    loads := loads + 1
    if !treeLoadCheck (ob.extract 0 n) lb then mismatches := mismatches + 1
  for n in List.range (lb.size + 1) do
    loads := loads + 1
    if !treeLoadCheck ob (lb.extract 0 n) then mismatches := mismatches + 1
  -- Reused operation ids, duplicate deps, concurrent placements, removes/moves,
  -- missing parents, non-prefix heads; all accepted/rejected exactly as before.
  for n in List.range 100 do
    let os : List CObj := [
      ⟨1, [], [], ⟨"a", "base"⟩, [.tree 1 (.mk .root "a" .dir), .tree 2 (.mk (.inode 1) "f" .file)], []⟩,
      ⟨2, [1], [], ⟨"b", "left"⟩, [.tree (n % 7) (.mv 2 .root "x")], []⟩,
      ⟨3, [1], [], ⟨"c", "right"⟩, [.tree (n % 5) (if n % 2 == 0 then .rm 2 else .mk .root "x" .file)], []⟩,
      ⟨4, (if n % 3 == 0 then [2,3] else if n % 3 == 1 then [3,2,2] else [3]),
        [], ⟨"d", "repair"⟩, [.tree 9 (.mv 2 (.inode (n % 4)) "z")], []⟩]
    let o := (os.flatMap fun x => frame (cobjC.enc x)).toByteArray
    let rs := os.flatMap fun x => [.submit (objHash (cobjC.enc x)), .land x.id]
    loads := loads + 1
    if !treeLoadCheck o (writeRecords Codec.bytes rs).toByteArray then mismatches := mismatches + 1
  IO.println s!"loader_cases {loads}; mismatches {mismatches}"
  if mismatches != 0 || dirty == 0 then throw (IO.userError "tree cache mismatch")
