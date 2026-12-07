module

public import Mochi.Git.Hash.Sha1.SHA1.Core
import all Mochi.Git.Hash.Sha1.SHA1.Core
import all Mochi.Git.Hash.Sha1.SHA1.Constants
import all Mochi.Git.Hash.Sha1.Hash.Streaming

/-!
# SHA-1 rounds as a tail-recursive loop

Mochi's. `roundsFast` runs rounds `t, t+1, …` of `compressBlock`'s loop with
the five working variables as unboxed `UInt32` arguments instead of `mut`
variables in a `for` loop. Each round is written term for term as upstream's,
so `FastHash.lean` can reuse the proof of `compressBlock`. It lives in its own
file: compiled in the same module as its caller, the compiler unrolls the
recursion on the literal `80` until it hits the recursion limit.
-/

namespace Crypto.Hash.Internal.SHA1

/-- Rounds `t, t+1, …` of `compressBlock`'s loop, the working variables as
unboxed arguments. -/
@[expose] public def roundsFast (W : Vector UInt32 80) :
    Nat → Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 × UInt32 × UInt32 × UInt32 × UInt32
  | 0, _, a, b, c, d, e => (a, b, c, d, e)
  | k + 1, t, a, b, c, d, e =>
    let kt := if t < 20 then K[0] else if t < 40 then K[1] else if t < 60 then K[2] else K[3]
    let temp := Crypto.Hash.Internal.UInt32.rotateLeft a 5 + f t b c d + e + W[t]! + kt
    roundsFast W k (t + 1) temp a (Crypto.Hash.Internal.UInt32.rotateLeft b 30) c d

end Crypto.Hash.Internal.SHA1
