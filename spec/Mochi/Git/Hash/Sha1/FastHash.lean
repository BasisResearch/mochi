module

public import Mochi.Git.Hash.Sha1.FastCompress
import all Mochi.Git.Hash.Sha1.SHA1.Core
import all Mochi.Git.Hash.Sha1.Hash.Streaming
import all Mochi.Git.Hash.Sha1.SHA1.Constants
import all Mochi.Git.Hash.Sha1.Proof

/-!
# A native SHA-1 compression for compiled code

Mochi's, using lean-zip's `csimp` technique a second time (after
`Lean/UIntFast.lean`). `compressBlockFast` is `compressBlock` with its rounds
as `roundsFast`; `hashWithFast` is `hashWith` with that compression. The
`csimp` theorem `hashWith_eq_fast` is registered on `hashWith` rather than on
`compressBlock`, because `compressBlock`'s callers are compiled in the copied
`SHA1/Core.lean` before any later file can register anything. The proof
reuses `Proof.lean`: both compressions are `Spec.compress` through `toBitVec`,
and `toBitVec` is injective. About 2.3x faster on 64 MB than the copied loop
with the native `rotateLeft`.
-/

namespace Crypto.Hash.Internal.SHA1

/-- `compressBlock` with the rounds as a tail-recursive loop. -/
public def compressBlockFast (H : Vector UInt32 5) (block : Vector UInt32 16) : Vector UInt32 5 :=
  let W := expandMessageSchedule block
  match roundsFast W 80 0 H[0] H[1] H[2] H[3] H[4] with
  | (a, b, c, d, e) => #v[H[0] + a, H[1] + b, H[2] + c, H[3] + d, H[4] + e]

/-- `hashWith`, compressing with `compressBlockFast`. -/
public def hashWithFast (data : ByteArray) (initialHash : Vector UInt32 5) : Vector UInt32 5 :=
  let process := fun state block => compressBlockFast state (bytesToBlock block)
  let r := Crypto.Hash.Internal.updateBuffered 64 (by decide) process initialHash ByteArray.empty data
    (by decide)
  let padded := r.buffer.padSHA1WithLength (0 + data.size)
  (Crypto.Hash.Internal.updateBuffered 64 (by decide) process r.state ByteArray.empty padded
    (by decide)).state

open Hash.Sha1.Proof in
theorem roundsFast_abs (blk : Vector UInt32 16) : ∀ (k t : Nat) (a b c d e : UInt32), t + k ≤ 80 →
    absT (roundsFast (expandMessageSchedule blk) k t a b c d e)
      = (List.range' t k).foldl (fun (V : Vector Word 5) (t : Nat) =>
          if h : t < 80 then Hash.Sha1.Spec.round (Hash.Sha1.Spec.schedule (blk.map UInt32.toBitVec)) t h V
          else V) (absT (a, b, c, d, e))
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, t, a, b, c, d, e, hk => by
    rw [roundsFast, roundsFast_abs blk k (t + 1) _ _ _ _ _ (by omega), List.range'_succ,
      List.foldl_cons]
    congr 1
    have ht : t < 80 := by omega
    rw [dite_eq_left ht]
    have hs : ((expandMessageSchedule blk)[t]!).toBitVec
        = (Hash.Sha1.Spec.schedule (blk.map UInt32.toBitVec))[t]'ht := by
      rw [getElem!_pos (expandMessageSchedule blk) t ht, ← schedule_abs, Vector.getElem_map]
    simp only [absT, Hash.Sha1.Spec.round, UInt32.toBitVec_add, f_abs, K_abs, hs]
    refine vec5_congr ?_ rfl rfl rfl rfl
    exact swap_last _ _ _

open Hash.Sha1.Proof in
theorem compressBlockFast_abs (H : Vector UInt32 5) (blk : Vector UInt32 16) :
    (compressBlockFast H blk).map UInt32.toBitVec
      = Hash.Sha1.Spec.compress (H.map UInt32.toBitVec) (blk.map UInt32.toBitVec) := by
  unfold compressBlockFast
  dsimp only
  have hfold := roundsFast_abs blk 80 0 H[0] H[1] H[2] H[3] H[4] (by omega)
  generalize roundsFast _ _ _ _ _ _ _ _ = S at hfold ⊢
  have hH : absT (H[0], H[1], H[2], H[3], H[4]) = H.map UInt32.toBitVec := by
    apply Vector.ext; intro i hi
    rw [Vector.getElem_map]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  have hfin : Nat.fold 80 (Hash.Sha1.Spec.round (Hash.Sha1.Spec.schedule (blk.map UInt32.toBitVec)))
      (H.map UInt32.toBitVec) = absT S := by
    rw [hfold, hH, fold_range' (fun (V : Vector Word 5) (t : Nat) =>
        if h : t < 80 then Hash.Sha1.Spec.round (Hash.Sha1.Spec.schedule (blk.map UInt32.toBitVec)) t h V
        else V) 0 80 _
      (fun t h a => by rw [Nat.zero_add, dite_eq_left h])]
  unfold Hash.Sha1.Spec.compress
  rw [hfin]
  apply Vector.ext; intro i hi
  rw [Vector.getElem_map, getElem_ofFn']
  match i, hi with
  | 0, _ => simp [absT]
  | 1, _ => simp [absT]
  | 2, _ => simp [absT]
  | 3, _ => simp [absT]
  | 4, _ => simp [absT]

theorem compressBlockFast_eq : compressBlockFast = compressBlock := by
  funext H blk
  have h := (compressBlockFast_abs H blk).trans (Hash.Sha1.Proof.compressBlock_abs H blk).symm
  apply Vector.ext; intro i hi
  apply UInt32.toBitVec_inj.1
  have := congrArg (fun V : Vector (BitVec 32) 5 => V[i]) h
  simpa only [Vector.getElem_map] using this

/-- The fast loop replaces `hashWith` in compiled code (lean-zip's `csimp`
technique); every proof about `hashWith` still applies. -/
@[csimp] public theorem hashWith_eq_fast : @hashWith = @hashWithFast := by
  funext data initialHash
  simp only [hashWith, hashWithFast, compressBlockFast_eq, Id.run, Context.finalize, Context.update,
    Context.init]

end Crypto.Hash.Internal.SHA1
