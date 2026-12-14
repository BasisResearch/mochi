import Mochi.Foot.After
import Mochi.Impl.Fast.ReplayHash
import Mochi.Impl.Fast.Sha256R

/-! Exact small-state boot with shared hash lookups. The existing object
builder checks full bytes on a duplicate hash, retaining collision refusals.
Neither index constructs a loaded state or changes the accepted stores. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def hashStep (cache : Std.HashMap Cli.Hash ByteArray) (S : Small) :
    Record Cli.Hash → Except String Small
  | .submit h => do
    let some o := cache[h]?.bind (decB cobjB) | throw "missing or undecodable object"
    if S.deps.contains o.id then throw s!"duplicate change {o.id}"
    pure { S with
      storeOrder := S.storeOrder.push o.id
      deps := S.deps.insert o.id o.deps
      nextId := ((FState.idsOf o).foldl max (S.nextId - 1)) + 1
      nextChange := max S.nextChange (o.id + 1)
      logRev := .submit h :: S.logRev }
  | .land c => sstep {} S (.land c)

theorem hashStep_eq (cache : Std.HashMap Cli.Hash ByteArray) (os : FObjs)
    (hc : ∀ h, cache[h]? = os.get h) (S : Small) (r : Record Cli.Hash) :
    hashStep cache S r = sstep os S r := by
  cases r <;> simp only [hashStep, sstep, getObjB, hc] <;> rfl

theorem hashFold_eq (os : FObjs) (rs : List (Record Cli.Hash)) (S : Small) :
    rs.foldlM (hashStep (objectHashCache os.objs)) S = rs.foldlM (sstep os) S := by
  have he : hashStep (objectHashCache os.objs) = sstep os := by
    funext s r
    exact hashStep_eq _ os (objectHashCache_get os.objs) s r
  rw [he]

def bootScanHash (ob lb : ByteArray) : Except String Small := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := Sha256R.build objs
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM (hashStep (objectHashCache os.objs)) {}

/-- All bytes, including corrupt frames, missing/duplicate objects, invalid
lands, empty stores and hash collisions. No store invariant is assumed. -/
theorem bootScanHash_eq (ob lb : ByteArray) : bootScanHash ob lb = bootScan ob lb := by
  simp only [bootScanHash, bootScan, Sha256R.build_eq, buildObjectsHash_eq, hashFold_eq]
  rfl

#print axioms hashStep_eq
#print axioms hashFold_eq
#print axioms bootScanHash_eq
end Mochi.Foot
