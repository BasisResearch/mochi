module

public import Mochi.Git.Hash.Sha1.Spec
public import Mochi.Git.Hash.Sha256.Bridge

/-!
# `Hash.Sha1.Impl`: a byte-level SHA-1 reference, and its bridge to the spec

Mochi's, in the style of lean4-hash's `Hash.Sha256.Impl`/`Bridge`. Padding,
block cutting and word reading are lean4-hash's byte-level ones (§5.1.1 and
§5.2.1 are the same for SHA-1 and SHA-256), and so are their bridges
(`padBytes_bridge`, `blocks_bridge`). The compression is `Spec.compress`
itself, so `sha1_bridge` is pure data flow.
-/

@[expose] public section

namespace Hash.Sha1.Impl

open Hash.Sha256 (Impl.padBytes Impl.blocks Impl.wordsOfBlock Impl.bytesOfWord)

abbrev Word := BitVec 32

/-- FIPS 180-4 §6.1 on a byte string: pad, cut into blocks, compress. -/
def hash (msg : List UInt8) : Vector Word 5 :=
  ((Impl.blocks (Impl.padBytes msg)).map Impl.wordsOfBlock).foldl Spec.compress Spec.H0

/-- The 20-byte digest. -/
def sha1 (msg : List UInt8) : List UInt8 :=
  (List.finRange 5).flatMap fun i => Impl.bytesOfWord (hash msg)[i]

theorem hash_bridge (msg : List UInt8) :
    hash msg = Spec.hash (Hash.Sha256.Spec.bitsOfBytes msg) := by
  rw [hash, Spec.hash, ← Hash.Sha256.Bridge.padBytes_bridge,
    Hash.Sha256.Bridge.blocks_bridge _ (Hash.Sha256.Impl.length_padBytes msg)]

theorem output_bridge (H : Vector Word 5) :
    Hash.Sha256.Spec.bitsOfBytes ((List.finRange 5).flatMap fun i => Impl.bytesOfWord H[i])
      = Spec.bitsOfWords H := by
  rw [Hash.Sha256.Bridge.bitsOfBytes_flatMap, Spec.bitsOfWords]
  simp only [Hash.Sha256.Bridge.bitsOfBytes_bytesOfWord]

/-- The byte-level reference computes FIPS 180-4 SHA-1 on every byte string. -/
theorem sha1_bridge (msg : List UInt8) : sha1 msg = Spec.sha1_bytes msg := by
  rw [Spec.sha1_bytes, Spec.sha1, ← hash_bridge, ← output_bridge]
  exact (Hash.Sha256.Spec.bytesOfBits_bitsOfBytes (sha1 msg)).symm

end Hash.Sha1.Impl
