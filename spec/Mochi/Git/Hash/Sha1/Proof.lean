module

public import Mochi.Git.Hash.Sha1.Impl
import Mochi.Git.Hash.Sha256.Fast
public import Mochi.Git.Hash.Sha1.SHA1.Core
import all Mochi.Git.Hash.Sha1.SHA1.Core
import all Mochi.Git.Hash.Sha1.SHA1.Constants
import all Mochi.Git.Hash.Sha1.SHA1.Padding
import all Mochi.Git.Hash.Sha1.ByteVector
import all Mochi.Git.Hash.Sha1.SHA1.Primitives
import all Mochi.Git.Hash.Sha1.Lean.UInt
import all Mochi.Git.Hash.Sha1.Hash.Streaming
import all Init.Data.Array.Basic

/-!
# `Hash.Sha1.Proof`: lean-crypto-hash's SHA-1 is the byte-level reference

Mochi's. The copied implementation (`SHA1/Core.lean`, unchanged) streams the
message through `updateBuffered` one byte at a time, runs `for` loops over
`Vector UInt32`, and writes `|||` where FIPS 180-4 writes `⊕` in `Ch` and
`Maj`. This file shows it computes `Hash.Sha1.Impl.sha1`:

* `compressBlock_abs`: one block, through `toBitVec`, is `Spec.compress`
  (the loops become folds, `foldl_attach_sim` and `fold_range'` carry the
  simulation, `or_eq_xor_*` the bitwise identities);
* `absorb_fold`: streaming any byte list compresses exactly the 64-byte
  blocks of buffer ++ input and keeps the rest;
* `hashWith_abs`: with the final padding, that is `Impl.hash`;
* `out_eq`, `hashWith_eq_impl`: the big-endian output bytes.

It imports the upstream modules with `import all` to see their (unexposed)
definitions; it changes none of them.
-/


open Crypto.Hash.Internal.SHA1

namespace Hash.Sha1.Proof
abbrev Word := BitVec 32

/-- `Array.toList_ofFn` goes through `Classical.choice` in v4.34.1 core; this
is the same fact by induction on `Array.ofFn.go`. -/
theorem go_toList {α : Type} {n : Nat} (f : Fin n → α) :
    ∀ i (h : i ≤ n) (acc : Array α),
      (Array.ofFn.go f acc i h).toList = acc.toList ++ ((List.finRange n).drop (n - i)).map f
  | 0, h, acc => by simp [Array.ofFn.go]
  | i + 1, h, acc => by
    rw [Array.ofFn.go, go_toList f i _ _, Array.toList_push, List.append_assoc]
    congr 1
    have hl : n - (i + 1) < (List.finRange n).length := by rw [List.length_finRange]; omega
    rw [List.drop_eq_getElem_cons hl, List.getElem_finRange, List.map_cons, List.singleton_append,
      show n - (i + 1) + 1 = n - i by omega]
    rfl

theorem toList_ofFn' {α : Type} {n : Nat} (f : Fin n → α) :
    (Array.ofFn f).toList = (List.finRange n).map f := by
  rw [Array.ofFn, go_toList, Nat.sub_self, List.drop_zero]
  rfl

/-- `Vector.getElem_ofFn` goes through `Classical.choice` in v4.34.1 core. -/
theorem getElem_ofFn' {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (h : i < n) :
    (Vector.ofFn f)[i] = f ⟨i, h⟩ := by
  show (Array.ofFn f)[i]'(by simpa using h) = f ⟨i, h⟩
  rw [← Array.getElem_toList, List.getElem_of_eq (toList_ofFn' f), List.getElem_map,
    List.getElem_finRange]
  rfl


theorem foldl_sub_sim {β γ : Type} {L : List Nat} (F : β → {x // x ∈ L} → β) (G : γ → Nat → γ)
    (φ : β → γ) (h : ∀ b x hx, φ (F b ⟨x, hx⟩) = G (φ b) x) :
    ∀ (l : List {x // x ∈ L}) b, φ (l.foldl F b) = (l.map Subtype.val).foldl G (φ b)
  | [], _ => rfl
  | ⟨x, hx⟩ :: l, b => by
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, foldl_sub_sim F G φ h l, h]

theorem foldl_attach_sim {β γ : Type} {L : List Nat} (F : β → {x // x ∈ L} → β) (G : γ → Nat → γ)
    (φ : β → γ) (h : ∀ b x hx, φ (F b ⟨x, hx⟩) = G (φ b) x) (b : β) :
    φ (L.attach.foldl F b) = L.foldl G (φ b) := by
  rw [foldl_sub_sim F G φ h, List.attach_map_subtype_val]

theorem fold_range' {α : Type} (G : α → Nat → α) (s : Nat) :
    ∀ n (f : (i : Nat) → i < n → α → α), (∀ i h a, f i h a = G a (s + i)) →
      ∀ a, Nat.fold n f a = (List.range' s n).foldl G a := by
  intro n
  induction n with
  | zero => intro f _ a; simp
  | succ n ih =>
    intro f hf a
    rw [Nat.fold_succ, List.range'_concat, List.foldl_append, ← ih _ (fun i h a => hf i (by omega) a),
      hf, Nat.one_mul]
    rfl

theorem init_loop (w : Vector Word 16) :
    (List.range' 0 16).foldl (fun (V : Vector Word 80) (i : Nat) =>
        if h : i < 16 then V.set i w[i] else V) ((Vector.replicate 80 (0 : UInt32)).map UInt32.toBitVec)
      = Spec.scheduleInit w := by
  have key : ∀ n (hn : n ≤ 16) j (hj : j < 80),
      ((List.range' 0 n).foldl (fun (V : Vector Word 80) (i : Nat) =>
        if h : i < 16 then V.set i w[i] else V) ((Vector.replicate 80 (0 : UInt32)).map UInt32.toBitVec))[j]
        = if h : j < n then w[j]'(Nat.lt_of_lt_of_le h hn) else 0 := by
    intro n
    induction n with
    | zero => intro _ j hj; simp
    | succ n ih =>
      intro hn j hj
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        dite_eq_left (by omega)]
      simp only [Nat.zero_add]
      by_cases hjn : j = n
      · subst hjn; simp
      · rw [Vector.getElem_set_ne _ _ (by omega), ih (by omega) j hj]
        by_cases h1 : j < n
        · rw [dite_eq_left h1, dite_eq_left (by omega)]
        · rw [dite_eq_right h1, dite_eq_right (by omega)]
  apply Vector.ext
  intro j hj
  rw [key 16 (Nat.le_refl _) j hj, Spec.scheduleInit, getElem_ofFn']

theorem schedule_abs (blk : Vector UInt32 16) : (expandMessageSchedule blk).map UInt32.toBitVec =
    Spec.schedule (blk.map UInt32.toBitVec) := by
  unfold expandMessageSchedule
  simp only [Id.run, Std.Rco.forIn'_eq_forIn'_toList, List.forIn'_pure_yield_eq_foldl, pure_bind]
  rw [foldl_attach_sim _ (fun (V : Vector Word 80) (i : Nat) =>
        if h : 16 ≤ i ∧ i < 80 then V.set i ((V[i - 3] ^^^ V[i - 8] ^^^ V[i - 14] ^^^ V[i - 16]).rotateLeft 1) else V)
      (Vector.map UInt32.toBitVec) ?step]
  case step =>
    intro b x hx
    have hx' : x ∈ List.range' 16 64 := by rwa [List.range'_eq_toList_rco]
    rw [List.mem_range'_1] at hx'
    rw [dite_eq_left (by omega), Vector.map_set]
    congr 1
    simp only [Crypto.Hash.Internal.UInt32.rotateLeft, UInt32.toBitVec_xor, Vector.getElem_map]
  rw [← List.range'_eq_toList_rco (m := 16) (n := 64)]
  rw [foldl_attach_sim _ (fun (V : Vector Word 80) (i : Nat) =>
        if h : i < 16 then V.set i (blk.map UInt32.toBitVec)[i] else V)
      (Vector.map UInt32.toBitVec) ?step1]
  case step1 =>
    intro b x hx
    have hx' : x ∈ List.range' 0 16 := by rwa [List.range'_eq_toList_rco]
    rw [List.mem_range'_1] at hx'
    rw [dite_eq_left (by omega), Vector.map_set, Vector.getElem_map]
  rw [← List.range'_eq_toList_rco (m := 0) (n := 16), init_loop, Spec.schedule,
    fold_range' _ 16 64 _ ?step2]
  case step2 =>
    intro i h a
    rw [dite_eq_left (by omega)]
    simp only [Spec.scheduleStep, Nat.add_comm i 16]

/-- `BitVec.getLsbD_allOnes` goes through `Classical.choice` in v4.34.1 core;
at width 32 the kernel decides it. -/
theorem allOnes32 : ∀ i, i < 32 → (BitVec.allOnes 32).getLsbD i = true := by decide

theorem or_eq_xor_ch (x y z : Word) : (x &&& y) ||| (~~~x &&& z) = (x &&& y) ^^^ (~~~x &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  show ((x &&& y) ||| ((BitVec.allOnes 32 ^^^ x) &&& z)).getLsbD i
    = ((x &&& y) ^^^ ((BitVec.allOnes 32 ^^^ x) &&& z)).getLsbD i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and, allOnes32 i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem or_eq_xor_maj (x y z : Word) :
    (x &&& y) ||| (x &&& z) ||| (y &&& z) = (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_and]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem f_abs (t : Nat) (b c d : UInt32) :
    (f t b c d).toBitVec = Spec.f t b.toBitVec c.toBitVec d.toBitVec := by
  unfold f Spec.f Spec.Ch Spec.Parity Spec.Maj
  by_cases h1 : t < 20
  · simp only [h1, show t ≤ 19 by omega, ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_and,
      UInt32.toBitVec_not, or_eq_xor_ch]
  by_cases h2 : t < 40
  · simp only [h1, h2, show ¬ t ≤ 19 by omega, show t ≤ 39 by omega, ↓reduceIte, UInt32.toBitVec_xor]
  by_cases h3 : t < 60
  · simp only [h1, h2, h3, show ¬ t ≤ 19 by omega, show ¬ t ≤ 39 by omega, show t ≤ 59 by omega,
      ↓reduceIte, UInt32.toBitVec_or, UInt32.toBitVec_and, or_eq_xor_maj]
  simp only [h1, h2, h3, show ¬ t ≤ 19 by omega, show ¬ t ≤ 39 by omega, show ¬ t ≤ 59 by omega,
    ↓reduceIte, UInt32.toBitVec_xor]

theorem K_abs (t : Nat) :
    (if t < 20 then K[0] else if t < 40 then K[1] else if t < 60 then K[2] else K[3]).toBitVec
      = Spec.K t := by
  unfold Spec.K
  by_cases h1 : t < 20
  · simp only [h1, show t ≤ 19 by omega, ↓reduceIte]; rfl
  by_cases h2 : t < 40
  · simp only [h1, h2, show ¬ t ≤ 19 by omega, show t ≤ 39 by omega, ↓reduceIte]; rfl
  by_cases h3 : t < 60
  · simp only [h1, h2, h3, show ¬ t ≤ 19 by omega, show ¬ t ≤ 39 by omega, show t ≤ 59 by omega,
      ↓reduceIte]; rfl
  simp only [h1, h2, h3, show ¬ t ≤ 19 by omega, show ¬ t ≤ 39 by omega, show ¬ t ≤ 59 by omega,
    ↓reduceIte]; rfl

theorem vec5_congr {α : Type} {a b c d e a' b' c' d' e' : α} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (he : e = e') : #v[a, b, c, d, e] = #v[a', b', c', d', e'] := by
  subst ha hb hc hd he; rfl

theorem swap_last (a w k : Word) : a + w + k = a + k + w := by
  rw [BitVec.add_assoc, BitVec.add_comm w, ← BitVec.add_assoc]

/-- The abstraction of the working variables. -/
def absT (s : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) : Vector Word 5 :=
  #v[s.1.toBitVec, s.2.1.toBitVec, s.2.2.1.toBitVec, s.2.2.2.1.toBitVec, s.2.2.2.2.toBitVec]

theorem compressBlock_abs (H : Vector UInt32 5) (blk : Vector UInt32 16) :
    (compressBlock H blk).map UInt32.toBitVec = Spec.compress (H.map UInt32.toBitVec) (blk.map UInt32.toBitVec) := by
  unfold compressBlock
  simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl, pure_bind]
  have hfold := foldl_attach_sim (L := List.range' 0 [:80].size)
    (fun (b : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) (x : {x // x ∈ List.range' 0 [:80].size}) =>
      ((Crypto.Hash.Internal.UInt32.rotateLeft b.fst 5 + f x.val b.snd.fst b.snd.snd.fst b.snd.snd.snd.fst +
            b.snd.snd.snd.snd + (expandMessageSchedule blk)[x.val]'(by
              have := x.2; rw [List.mem_range'_1] at this; simp at this; omega) +
          if x.val < 20 then K[0] else if x.val < 40 then K[1] else if x.val < 60 then K[2] else K[3]),
        b.fst, Crypto.Hash.Internal.UInt32.rotateLeft b.snd.fst 30, b.snd.snd.fst, b.snd.snd.snd.fst))
    (fun (V : Vector Word 5) (t : Nat) =>
      if h : t < 80 then Spec.round (Spec.schedule (blk.map UInt32.toBitVec)) t h V else V)
    absT ?step (H[0], H[1], H[2], H[3], H[4])
  case step =>
    intro b x hx
    have hx' : x < 80 := by
      rw [List.mem_range'_1] at hx; simpa using hx
    rw [dite_eq_left hx']
    have hs : ((expandMessageSchedule blk)[x]'(by omega)).toBitVec
        = (Spec.schedule (blk.map UInt32.toBitVec))[x]'hx' := by
      rw [← schedule_abs, Vector.getElem_map]
    simp only [absT, Spec.round, UInt32.toBitVec_add, f_abs, K_abs, hs]
    refine vec5_congr ?_ rfl rfl rfl rfl
    exact swap_last _ _ _
  generalize List.foldl _ _ _ = S at hfold ⊢
  have hH : absT (H[0], H[1], H[2], H[3], H[4]) = H.map UInt32.toBitVec := by
    apply Vector.ext; intro i hi
    rw [Vector.getElem_map]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  have hfin : Nat.fold 80 (Spec.round (Spec.schedule (blk.map UInt32.toBitVec))) (H.map UInt32.toBitVec)
      = absT S := by
    rw [hfold, hH, fold_range' (fun (V : Vector Word 5) (t : Nat) =>
        if h : t < 80 then Spec.round (Spec.schedule (blk.map UInt32.toBitVec)) t h V else V) 0 80 _
      (fun t h a => by rw [Nat.zero_add, dite_eq_left h])]
    rfl
  unfold Spec.compress
  rw [hfin]
  apply Vector.ext; intro i hi
  rw [Vector.getElem_map, getElem_ofFn']
  match i, hi with
  | 0, _ => simp [absT]
  | 1, _ => simp [absT]
  | 2, _ => simp [absT]
  | 3, _ => simp [absT]
  | 4, _ => simp [absT]

theorem toUInt32_toBitVec (b : UInt8) : b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (b.toUInt32.toBitVec).toNat = b.toNat := UInt8.toNat_toUInt32 b
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.toNat_lt (by decide))]

theorem ofUInt8s_abs (b0 b1 b2 b3 : UInt8) :
    (Crypto.Hash.Internal.UInt32.ofUInt8s b0 b1 b2 b3).toBitVec = Sha256.Impl.wordOfBytes b0 b1 b2 b3 := by
  rw [Crypto.Hash.Internal.UInt32.ofUInt8s, Sha256.Impl.wordOfBytes]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, toUInt32_toBitVec]
  simp only [BitVec.or_assoc]
  rfl

theorem getD_bytes (bv : Crypto.ByteVector 64) (k : Nat) (hk : k < 64) :
    bv.get ⟨k, hk⟩ = bv.bytes.data.toList.getD k 0 := by
  have hsz : bv.bytes.data.toList.length = 64 := by rw [Array.length_toList]; exact bv.size_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem bytesToBlock_abs (bv : Crypto.ByteVector 64) :
    (bytesToBlock bv).map UInt32.toBitVec = Sha256.Impl.wordsOfBlock bv.bytes.data.toList := by
  apply Vector.ext; intro i hi
  rw [Vector.getElem_map, bytesToBlock, getElem_ofFn', Sha256.Impl.wordsOfBlock,
    Sha256.Vec.getElem_ofFn]
  simp only
  rw [ofUInt8s_abs, getD_bytes, getD_bytes, getD_bytes, getD_bytes, Nat.mul_comm i 4]

open Crypto.Hash.Internal in
/-- The compression of one 64-byte block, as `Context.update` passes it. -/
abbrev process : Vector UInt32 5 → Crypto.ByteVector 64 → Vector UInt32 5 :=
  fun state block => compressBlock state (bytesToBlock block)

theorem process_abs (st : Vector UInt32 5) (bv : Crypto.ByteVector 64) :
    (process st bv).map UInt32.toBitVec
      = Spec.compress (st.map UInt32.toBitVec) (Sha256.Impl.wordsOfBlock bv.bytes.data.toList) := by
  rw [process, compressBlock_abs, bytesToBlock_abs]

theorem push_toList (buf : ByteArray) (b : UInt8) :
    (buf.push b).data.toList = buf.data.toList ++ [b] := by
  simp [ByteArray.push, Array.toList_push]

open Crypto.Hash.Internal in
theorem absorb_fold (hpos : 0 < 64) : ∀ (l : List UInt8) (r : BlockUpdateResult (Vector UInt32 5) 64),
    (l.foldl (absorbByte 64 hpos process) r).state.map UInt32.toBitVec
        = ((Sha256.Impl.blocks (r.buffer.data.toList ++ l)).map Sha256.Impl.wordsOfBlock).foldl
            Spec.compress (r.state.map UInt32.toBitVec) ∧
      (l.foldl (absorbByte 64 hpos process) r).buffer.data.toList
        = (r.buffer.data.toList ++ l).drop (64 * ((r.buffer.data.toList ++ l).length / 64))
  | [], r => by
    have hlt : r.buffer.data.toList.length < 64 := by
      rw [Array.length_toList]; exact r.buffer_lt
    rw [List.foldl_nil, List.append_nil, Sha256.Impl.blocks_nil_of_lt _ hlt,
      show r.buffer.data.toList.length / 64 = 0 by omega]
    exact ⟨rfl, rfl⟩
  | b :: l, r => by
    have hlt : r.buffer.size < 64 := r.buffer_lt
    rw [List.foldl_cons]
    unfold absorbByte
    split
    · rename_i hpartial
      have ih := absorb_fold hpos l
        { state := r.state, buffer := r.buffer.push b, buffer_lt := by simpa using hpartial }
      simp only [push_toList, List.append_assoc, List.singleton_append] at ih
      exact ih
    · rename_i hfull
      have hsz : r.buffer.size + 1 = 64 := by omega
      have ih := absorb_fold hpos l
        { state := process r.state (Crypto.ByteVector.ofByteArray (r.buffer.push b) (by simp; omega)),
          buffer := ByteArray.empty, buffer_lt := by simp }
      simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append] at ih
      have hlen : (r.buffer.data.toList ++ [b]).length = 64 := by
        rw [List.length_append, Array.length_toList]; simp; omega
      have hA : r.buffer.data.toList ++ b :: l = (r.buffer.data.toList ++ [b]) ++ l := by simp
      rw [hA, Sha256.Impl.blocks_cons _ (by rw [List.length_append, hlen]; omega),
        List.take_left' hlen, List.drop_left' hlen, List.map_cons, List.foldl_cons,
        List.length_append, hlen, show 64 * ((64 + l.length) / 64) = 64 + 64 * (l.length / 64) by omega,
        ← List.drop_drop, List.drop_left' hlen]
      rw [process_abs] at ih
      simp only [Crypto.ByteVector.ofByteArray, push_toList] at ih
      exact ih

theorem blocks_append (T U : List UInt8) (h : T.length % 64 = 0) :
    Sha256.Impl.blocks (T ++ U) = Sha256.Impl.blocks T ++ Sha256.Impl.blocks U := by
  by_cases hT : T.length < 64
  · have : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [List.nil_append, Sha256.Impl.blocks_nil_of_lt ([] : List UInt8) (by simp), List.nil_append]
  · rw [Sha256.Impl.blocks_cons _ (by rw [List.length_append]; omega), Sha256.Impl.blocks_cons _ hT,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      blocks_append (T.drop 64) U (by rw [List.length_drop]; omega), List.cons_append]
termination_by T.length
decreasing_by simp only [List.length_drop]; omega

theorem H0_abs : H0.map UInt32.toBitVec = Spec.H0 := by
  apply Vector.ext; intro i hi
  rw [Vector.getElem_map]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem pad_toList (R : ByteArray) (n : Nat) (hR : R.size = n % 64) :
    (R.padSHA1WithLength n).data.toList
      = R.data.toList ++ ((0x80 :: List.replicate ((119 - n % 64) % 64) 0) ++
          Sha256.Impl.lengthBytes (8 * n)) := by
  rw [ByteArray.padSHA1WithLength]
  simp only [ByteArray.data_append, Array.toList_append, push_toList, Array.toList_replicate,
    toList_ofFn', List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    Sha256.Impl.lengthBytes]
  rw [hR, show (64 - (n % 64 + 9) % 64) % 64 = (119 - n % 64) % 64 by omega, Nat.mul_comm n 8]
  simp only [List.append_assoc, List.cons_append]
  rfl

open Crypto.Hash.Internal in
theorem upd_abs (hp : 0 < 64) (st : Vector UInt32 5) (buf input : ByteArray) (h : buf.size < 64) :
    (updateBuffered 64 hp process st buf input h).state.map UInt32.toBitVec
        = ((Sha256.Impl.blocks (buf.data.toList ++ input.data.toList)).map Sha256.Impl.wordsOfBlock).foldl
            Spec.compress (st.map UInt32.toBitVec) ∧
      (updateBuffered 64 hp process st buf input h).buffer.data.toList
        = (buf.data.toList ++ input.data.toList).drop
            (64 * ((buf.data.toList ++ input.data.toList).length / 64)) := by
  unfold updateBuffered
  rw [← Array.foldl_toList]
  exact absorb_fold hp input.data.toList ⟨st, buf, h⟩

theorem hashWith_abs (msg : ByteArray) :
    (hashWith msg H0).map UInt32.toBitVec = Impl.hash msg.data.toList := by
  simp only [hashWith, Id.run, Context.finalize, Context.update, Context.init]
  rw [(upd_abs _ _ _ _ _).1, (upd_abs _ _ _ _ _).1]
  have hb := (upd_abs Context.update._proof_1 H0 ByteArray.empty msg (by decide)).2
  generalize (Crypto.Hash.Internal.updateBuffered 64 Context.update._proof_1
      (fun state block => compressBlock state (bytesToBlock block)) H0 ByteArray.empty msg _).buffer = R at hb ⊢
  simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append] at hb ⊢
  have hn : msg.data.toList.length = msg.size := Array.length_toList
  have hRs : R.size = (0 + msg.size) % 64 := by
    have := congrArg List.length hb
    rw [Array.length_toList, List.length_drop, hn] at this
    change R.data.size = _; rw [this]; omega
  rw [pad_toList R _ hRs, H0_abs, ← List.foldl_append, ← List.map_append, Impl.hash,
    Sha256.Impl.padBytes, Nat.zero_add, ← hn, hb]
  generalize msg.data.toList = D
  generalize (128 :: List.replicate ((119 - D.length % 64) % 64) (0 : UInt8) ++
    Sha256.Impl.lengthBytes (8 * D.length)) = S
  conv => rhs; rw [← List.take_append_drop (64 * (D.length / 64)) D, List.append_assoc,
    blocks_append _ _ (by rw [List.length_take]; omega), Hash.Sha256.Fast.blocks_take_multiple]

theorem toUInt8_shift (w : UInt32) (k : Nat) (hk : k < 32) :
    (w >>> k.toUInt32).toUInt8 = UInt8.ofNat (w.toBitVec >>> k).toNat := by
  apply UInt8.toNat.inj
  rw [UInt32.toNat_toUInt8, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, UInt32.toNat_shiftRight]
  have : k.toUInt32.toNat % 32 = k := by
    have h2 : k.toUInt32.toNat = k := by
      rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [h2]; omega
  rw [this]; rfl

theorem vget {α : Type} {n : Nat} (V : Vector α n) (i : Fin n) : V.get i = V[i.1] := rfl

theorem out_eq (V : Vector UInt32 5) :
    (Crypto.ByteVector.ofUInt32BE V).toByteArray.data.toList
      = (List.finRange 5).flatMap fun i => Sha256.Impl.bytesOfWord (V.map UInt32.toBitVec)[i] := by
  simp only [Crypto.ByteVector.ofUInt32BE, Crypto.ByteVector.ofVector, Crypto.ByteVector.toByteArray,
    Vector.toArray_ofFn, toList_ofFn', List.finRange_succ, List.finRange_zero, List.map_cons,
    List.map_nil, List.flatMap_cons, Sha256.Impl.bytesOfWord]
  simp (disch := decide) only [toUInt8_shift]
  simp only [Fin.getElem_fin, Vector.getElem_map, vget, Fin.val_succ, Fin.val_zero,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul]
  rfl

/-- The copied implementation computes the byte-level reference. -/
public theorem hashWith_eq_impl (msg : ByteArray) :
    (Crypto.ByteVector.ofUInt32BE (hashWith msg H0)).toByteArray.data.toList = Impl.sha1 msg.data.toList := by
  rw [out_eq, hashWith_abs, Impl.sha1]

end Hash.Sha1.Proof
