module

public import Mochi.Git.Hash.Sha1.Lean.UInt

/-!
# A native `UInt32.rotateLeft` for compiled code

Mochi's, using the technique of lean-zip's `UInt64.ctz_eq_ctzFast`: keep the
slow definition as the specification and register a `csimp` theorem that
replaces it with a fast body in compiled code. Upstream's
`Crypto.Hash.Internal.UInt32.rotateLeft` goes through `BitVec.rotateLeft`,
which computes with arbitrary-precision naturals; SHA-1 calls it three times a
round. `rotateLeftFast` uses two native shifts. Definitions and proofs about
`rotateLeft` are unchanged: the attribute only changes what the compiler
emits, and the equation is checked by the kernel.
-/

@[expose] public section

namespace Crypto.Hash.Internal

/-- `rotateLeft` with native shifts. -/
@[inline] def UInt32.rotateLeftFast (w : UInt32) (n : Nat) : UInt32 :=
  let r := n % 32
  if r = 0 then w else (w <<< r.toUInt32) ||| (w >>> (32 - r).toUInt32)

theorem UInt32.rotateLeft_eq_fast_at (w : UInt32) (n : Nat) :
    UInt32.rotateLeft w n = UInt32.rotateLeftFast w n := by
  simp only [UInt32.rotateLeft, UInt32.rotateLeftFast]
  rw [← BitVec.rotateLeft_mod_eq_rotateLeft]
  have hr : n % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize n % 32 = r at hr ⊢
  apply UInt32.toBitVec_inj.1
  rw [UInt32.toBitVec_ofBitVec, BitVec.rotateLeft_def, Nat.mod_eq_of_lt hr]
  split
  · subst_vars
    rw [BitVec.ushiftRight_eq_zero (by simp), BitVec.or_zero, BitVec.shiftLeft_zero]
  · rename_i h0
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod]
    have h1 : (r.toUInt32.toBitVec.toNat) = r := by simp; omega
    have h2 : ((32 - r).toUInt32.toBitVec.toNat) = 32 - r := by simp; omega
    simp only [h1, h2]
    congr 2 <;> simp <;> omega

@[csimp] theorem UInt32.rotateLeft_eq_fast : @UInt32.rotateLeft = @UInt32.rotateLeftFast := by
  funext w n; exact UInt32.rotateLeft_eq_fast_at w n

end Crypto.Hash.Internal
