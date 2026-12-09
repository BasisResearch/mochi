import Zip
import Mochi.Impl.Codec

/-!
# A compressed segment of history records (C28)

A segment holds a list of records (byte strings: change objects, or one file's line
texts) as one zlib stream from the vendored, verified lean-zip, with the length of the
uncompressed bytes. `readSeg_writeSeg`: reading a written segment gives back exactly its
records, from lean-zip's round-trip theorem and Mochi's codec round trip. Grouping
records by file before they go into segments is undone exactly by `Mochi.Cold.ungroup`
(`ungroup_group`, in spec/); how the two compose in the store waits for the cold log
format (C27).

The theorems are about the logical functions. Compiled lean-zip runs unproved code on
the encoder's side (`docs/TCB.md`, "lean-zip"), so a writer checks each segment with the
proved decoder before keeping it (`writeSegChecked`): a segment that does not read back
is kept uncompressed (level 0, stored blocks) instead (C28-R1).
-/

namespace Mochi.Cold

open Mochi.Impl Zip.Native

abbrev Rec := List UInt8

structure Seg where
  /-- the length of the uncompressed bytes -/
  raw : Nat
  /-- a zlib stream of `(Codec.list Codec.bytes).enc records` -/
  z : ByteArray

def recsBytes (recs : List Rec) : ByteArray := ⟨((Codec.list Codec.bytes).enc recs).toArray⟩

def writeSeg (level : UInt8) (recs : List Rec) : Seg :=
  let d := recsBytes recs
  ⟨d.size, ZlibEncode.compress d level⟩

def readSeg (s : Seg) : Option (List Rec) :=
  match ZlibDecode.decompressSingle s.z s.raw with
  | .ok d => (Codec.list Codec.bytes).decode d.data.toList
  | .error _ => none

/-- **A segment reads back exactly the records written into it**, at every level. -/
theorem readSeg_writeSeg (level : UInt8) (recs : List Rec) :
    readSeg (writeSeg level recs) = some recs := by
  simp only [readSeg, writeSeg, zlib_decompressSingle_compress _ level _ (Nat.le_refl _)]
  simp [recsBytes, Codec.decode_encode]

/-- The writer's check: keep the compressed segment only if it reads back; else level 0.
Logically the check always passes (`readSeg_writeSeg`); compiled, it guards the encoder's
unproved code paths. -/
def writeSegChecked (level : UInt8) (recs : List Rec) : Seg × Bool :=
  let s := writeSeg level recs
  if readSeg s == some recs then (s, true) else (writeSeg 0 recs, false)

theorem readSeg_writeSegChecked (level : UInt8) (recs : List Rec) :
    readSeg (writeSegChecked level recs).1 = some recs := by
  unfold writeSegChecked
  dsimp only
  split <;> exact readSeg_writeSeg _ _

end Mochi.Cold
