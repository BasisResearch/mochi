import Mochi.Disk.BootCache
import Mochi.Foot.BootHash

/-! Reuse the mandatory object scan's hashes when checking a saved locator.
A saved hash is never trusted: every frame is hashed and collision checked.
The locator and Small share that work instead of hashing the objects twice. -/
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Foot

/-- The collision check with an already computed object hash. -/
def putLocated (B : ObjectBuilder) (q : Cli.Hash × ByteArray) : Option ObjectBuilder :=
  match B.cache[q.1]? with
  | some prior => if eqB prior q.2 then some B else none
  | none => some ⟨⟨q::B.objects.objs⟩,B.cache.insert q.1 q.2⟩

theorem putLocated_eq (B : ObjectBuilder) (b : ByteArray) :
    putLocated B (objHashB b,b) = B.put b := by
  unfold ObjectBuilder.put
  generalize objHashB b = key
  rfl

/-- Both the scanner and the canonical locator consume this one list. -/
def locatedFrames (ob : ByteArray) : List (Cli.Hash × Nat × Nat) :=
  (readLocsB ob 0).map fun q =>
    (Sha256R.objHash (ob.extract q.1 (q.1+q.2)),q.1,q.2)

theorem locatedFrames_eq (ob : ByteArray) : locatedFrames ob = objLocs ob := by
  simp only [locatedFrames,objLocs,Sha256R.objHash_eq]

theorem located_payloads (ob : ByteArray) :
    (locatedFrames ob).map (fun q => (q.1,ob.extract q.2.1 (q.2.1+q.2.2))) =
      (readFramesB ob 0).1.map (fun b => (objHashB b,b)) := by
  rw [locatedFrames_eq,← readLocsB_eq]
  simp only [objLocs,List.map_map,Function.comp_def]

/-- Retain the original collision failure behavior without repeating SHA. -/
def buildLocated (ob : ByteArray) (locs : List (Cli.Hash × Nat × Nat)) : Option FObjs :=
  ((locs.map fun q => (q.1,ob.extract q.2.1 (q.2.1+q.2.2))).foldlM
    putLocated ⟨{},{}⟩).map (·.objects)

theorem putLocated_fold (bs : List ByteArray) (B : ObjectBuilder) :
    (bs.map (fun b => (objHashB b,b))).foldlM putLocated B =
      bs.foldlM ObjectBuilder.put B := by
  induction bs generalizing B with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.foldlM_cons,putLocated_eq]
    cases B.put b <;> simp only [bind,Option.bind] <;> first | rfl | apply ih

theorem buildLocated_eq (ob : ByteArray) :
    buildLocated ob (locatedFrames ob) =
      (readFramesB ob 0).1.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {} := by
  rw [buildLocated,located_payloads,putLocated_fold]
  exact buildObjectsHash_eq _

/-- Small's original scan, supplied with the shared, freshly hashed locator.
The caller retains that same list for the exact cache comparison. -/
def bootScanLocated (ob lb : ByteArray) (locs : List (Cli.Hash × Nat × Nat)) :
    Except String Small := do
  let oend := (readFramesB ob 0).2
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildLocated ob locs | throw "hash collision in .mochi/objects"
  let (rs,ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM (hashStep (objectHashCache os.objs)) {}

/-- No health, prefix identity, cache authenticity or hash assumption. -/
theorem bootScanLocated_eq (ob lb : ByteArray) :
    bootScanLocated ob lb (locatedFrames ob) = bootScan ob lb := by
  simp only [bootScanLocated,bootScan,buildLocated_eq,hashFold_eq]
  rfl

/-- Canonical locator/index with hashing already paid for by the scan. -/
def locatedIndex (ob lb : ByteArray) (locs : List (Cli.Hash × Nat × Nat)) :=
  (locs,ixWithB ob locs ((readRecords Codec.bytes lb.toList).1.getD []))

theorem locatedIndex_eq (ob lb : ByteArray) :
    locatedIndex ob lb (locatedFrames ob) = locsIx ob lb := by
  rw [locatedFrames_eq]
  rfl

/-- The actual selection remains canonical even for a resealed false cache. -/
theorem checkedLocatedIndex_eq (ob lb : ByteArray)
    (candidate : Option (List (Cli.Hash × Nat × Nat) × List (Nat × Nat × Nat))) :
    (checkedMemo (locatedIndex ob lb (locatedFrames ob)) candidate).1 = locsIx ob lb := by
  rw [locatedIndex_eq]
  exact checkedMemo_eq _ _

#print axioms checkedLocatedIndex_eq
#print axioms bootScanLocated_eq
#print axioms locatedIndex_eq
end Mochi.Disk
