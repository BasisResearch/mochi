import Mochi.Git.Hash.Sha1.Spec
import Mochi.Git.Hash.Sha1.SHA1.Core
import Mochi.Git.Hash.Sha1.Proof
import Mochi.Git.Hash.Sha1.FastHash

/-!
# SHA-1: the copied implementation is the FIPS 180-4 spec

`Hash.Sha1.sha1` is Kim Morrison's SHA-1 from lean-crypto-hash (copied under
`Sha1/`, Apache-2.0, NIST-vector tested upstream), with its output words
written big-endian. `sha1_spec` proves it equal to `Hash.Sha1.Spec.sha1_bytes`
on every byte string; that is the one proof this directory adds
(`Sha1/Proof.lean`: the copied code computes the byte-level reference
`Sha1/Impl.lean`, whose bridge to the spec reuses lean4-hash's padding and
parsing bridges).

Axioms: `propext`, `Classical.choice`, `Quot.sound`. `Classical.choice`
comes from the copied definitions themselves (`#print axioms
Crypto.Hash.Internal.SHA1.compressBlock` already lists it: the bounds proofs
of its `for` loops), so any theorem that mentions `sha1` inherits it. The
proofs in `Sha1/Proof.lean` add none of their own; where a core lemma would
have (`Vector.getElem_ofFn`, `Array.toList_ofFn`, `BitVec.getLsbD_allOnes`),
they use a choice-free replacement.
-/

namespace Hash.Sha1

/-- The 20-byte SHA-1 digest. -/
def sha1 (msg : ByteArray) : ByteArray :=
  (Crypto.ByteVector.ofUInt32BE
    (Crypto.Hash.Internal.SHA1.hashWith msg Crypto.Hash.Internal.SHA1.H0)).toByteArray

theorem sha1_spec (msg : ByteArray) : (sha1 msg).data.toList = Spec.sha1_bytes msg.data.toList := by
  rw [sha1, Proof.hashWith_eq_impl, Impl.sha1_bridge]

#print axioms sha1_spec

end Hash.Sha1
