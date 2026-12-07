import Mochi.Impl.Codec
import Mochi.Git.Hash.Sha256.Api

/-!
# Object hashes

The object store is generic over its hash function: every theorem in
`ObjStore.lean` holds for any `hash : Bytes → H`, because the store checks
for collisions instead of assuming there are none. The executable's object
hash is SHA-256 (`objHash`), computed by m1-mogi's copy of lean4-hash and
proved equal to the FIPS 180-4 specification (`objHash_spec`). 64-bit FNV-1a
remains only as the frame checksum of the log, where it guards against torn
writes, not collisions.
-/

namespace Mochi.Impl

/-- The object hash: SHA-256, as 32 bytes. -/
def objHash (b : Bytes) : Bytes := (Hash.Sha256.sha256 b.toByteArray).toList

/-- `objHash` is the FIPS 180-4 SHA-256 of the bytes. -/
theorem objHash_spec (b : Bytes) : objHash b = Hash.Sha256.Spec.sha256_bytes b := by
  unfold objHash
  rw [Hash.Sha256.sha256_spec, List.toList_data_toByteArray]

/-- 64-bit FNV-1a (the frame checksum). -/
def fnv1a (b : Bytes) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The 8 little-endian bytes of a `UInt64`. -/
def u64Bytes (x : UInt64) : Bytes :=
  (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8

/-- Frame checksum. -/
def checksum (b : Bytes) : Bytes := u64Bytes (fnv1a b)

theorem checksum_length (b : Bytes) : (checksum b).length = 8 := by
  simp [checksum, u64Bytes]

def Codec.u64 : Codec UInt64 := Codec.iso Codec.nat UInt64.ofNat UInt64.toNat fun _ => UInt64.ofNat_toNat

end Mochi.Impl
