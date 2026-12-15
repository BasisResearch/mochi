import Mochi.Disk.BootLocated
import Mochi.Impl.Fast.Sha256Dense

/-!
# C27-R-bootcreep: the boot's frame walk, with the dense hash

Every boot walks the objects file and hashes each frame: `locatedFrames` is the
mandatory scan the locator and the change index are validated against
(`BootLocated.lean`, `BootCache.lean`), and on a production clone of 1,367
landings and 149.7 MB of objects it is **5.8 s of a 22.1 s kept mapped boot**
-- the largest phase of it, measured with the daemon's own clock.

It is the hash, not the walk. On those same bytes:

| implementation | ms | MB/s |
|---|---:|---:|
| `objHashB` (`Hash.Sha256.sha256`, the reference) | 9,265 | 16 |
| `Sha256R.objHash` (what `locatedFrames` runs) | 6,139 | 24 |
| `Sha256Dense.objHash` (written, proved equal, wired nowhere) | **2,308** | **65** |

`Sha256Dense` builds the same digest with its fixed vectors constructed directly
as arrays, and `Sha256Dense.objHash_eq` proves it is `Sha256R.objHash` on every
input; its own module installs no compiler replacement, so nothing used it.
This module is that wiring for the boot's walk: `locatedFramesD` is
`locatedFrames` with the dense hash, `locatedFramesD_eq` proves they are equal
on every byte array, and the `csimp` makes compiled code use it, so
`locatedFrames`, `locatedFrames_eq`, `located_payloads` and everything
`BootLocated` and `BootCache` prove about the scan stand unchanged.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- `locatedFrames` with `Sha256Dense`'s digest. -/
def locatedFramesD (ob : ByteArray) : List (Cli.Hash × Nat × Nat) :=
  (readLocsB ob 0).map fun q =>
    (Sha256Dense.objHash (ob.extract q.1 (q.1+q.2)),q.1,q.2)

/-- **The same locator rows, for any bytes.** -/
theorem locatedFramesD_eq (ob : ByteArray) : locatedFramesD ob = locatedFrames ob := by
  simp only [locatedFramesD,locatedFrames,Sha256Dense.objHash_eq]

@[csimp] theorem locatedFrames_eq_dense : @locatedFrames = @locatedFramesD := by
  funext ob
  exact (locatedFramesD_eq ob).symm

#print axioms locatedFramesD_eq
#print axioms locatedFrames_eq_dense

end Mochi.Disk
