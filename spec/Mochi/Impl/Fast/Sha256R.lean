import Mochi.Impl.Fast.ReplayHash

/-! The same SHA-256 rounds with eight scalar arguments. The original vector
round constructs an eight-element array on each of 64 rounds per block.
Only the final state needs an array. No hash or security assumption is used. -/
namespace Mochi.Impl.Fast.Sha256R
open Hash.Sha256 Hash.Sha256.Fast Mochi.Impl

-- Inline literal rotations into the scalar loop. Calling the original word
-- helpers across modules would retain four function calls on every round.
@[inline] def big0 (x : Word) : Word :=
  ((x >>> 2) ||| (x <<< 30)) ^^^ ((x >>> 13) ||| (x <<< 19)) ^^^ ((x >>> 22) ||| (x <<< 10))
@[inline] def big1 (x : Word) : Word :=
  ((x >>> 6) ||| (x <<< 26)) ^^^ ((x >>> 11) ||| (x <<< 21)) ^^^ ((x >>> 25) ||| (x <<< 7))
@[inline] def choose (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
@[inline] def majority (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

theorem big0_eq (x : Word) : big0 x = «Σ0» x := rfl
theorem big1_eq (x : Word) : big1 x = «Σ1» x := rfl
theorem choose_eq (x y z : Word) : choose x y z = Ch x y z := rfl
theorem majority_eq (x y z : Word) : majority x y z = Maj x y z := rfl

def rounds (sched : Vector Word 64) : (m : Nat) → m ≤ 64 →
    Word → Word → Word → Word → Word → Word → Word → Word → St
  | 0, _, a, b, c, d, e, f, g, h => #v[a,b,c,d,e,f,g,h]
  | m + 1, hm, a, b, c, d, e, f, g, h =>
    let t := 64 - (m + 1)
    have ht : t < 64 := by omega
    let T1 := h + big1 e + choose e f g + K[t] + sched[t]
    let T2 := big0 a + majority a b c
    rounds sched m (by omega) (T1 + T2) a b c (d + T1) e f g

theorem fold_first {α : Type} (m : Nat) (f : (i : Nat) → i < m + 1 → α → α) (a : α) :
    Nat.fold (m + 1) f a =
      Nat.fold m (fun i _ => f (i + 1) (by omega)) (f 0 (by omega) a) := by
  rw [Nat.fold_congr (Nat.add_comm m 1) f a, Nat.fold_add]
  simp only [Nat.fold_succ, Nat.fold_zero]
  have he : (fun (i : Nat) (_ : i < m) => f (1 + i) (by omega)) =
      (fun i (_ : i < m) => f (i + 1) (by omega)) := by
    funext i hi s
    simp only [Nat.add_comm 1 i]
  rw [he]

theorem rounds_eq (sched : Vector Word 64) (m : Nat) (hm : m ≤ 64)
    (a b c d e f g h : Word) :
    rounds sched m hm a b c d e f g h =
      Nat.fold m (fun i _ => round sched (64 - m + i) (by omega)) (#v[a,b,c,d,e,f,g,h] : St) := by
  induction m generalizing a b c d e f g h with
  | zero => rfl
  | succ m ih =>
    rw [rounds, ih, fold_first]
    have he : (fun (i : Nat) (_ : i < m) (s : St) => round sched (64 - m + i) (by omega) s) =
        (fun i (_ : i < m) s => round sched (64 - (m + 1) + (i + 1)) (by omega) s) := by
      funext i hi s
      have he : 64 - m + i = 64 - (m + 1) + (i + 1) := by omega
      simp only [he]
    rw [he]
    rfl

theorem state_eta (H : St) : (#v[H[0],H[1],H[2],H[3],H[4],H[5],H[6],H[7]] : St) = H := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

def compressR (H : St) (w : Vector Word 16) : St :=
  let final := rounds (schedule w) 64 (by omega) H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]
  Vec.ofFn fun i : Fin 8 => H[i.1] + final[i.1]

theorem compressR_eq (H : St) (w : Vector Word 16) : compressR H w = compress H w := by
  unfold compressR compress
  rw [rounds_eq, state_eta]
  have he : (fun (i : Nat) (_ : i < 64) => round (schedule w) (64 - 64 + i) (by omega)) =
      round (schedule w) := by
    funext i hi s
    have hi' : 64 - 64 + i = i := by omega
    simp only [hi']
  rw [he]

def hashFrom (P : ByteArray) : St → Nat → Nat → St
  | H, 0, _ => H
  | H, m + 1, off => hashFrom P (compressR H (wordsAt P off)) m (off + 64)

theorem hashFrom_eq (P : ByteArray) (m : Nat) (H : St) (off : Nat) :
    hashFrom P H m off = Fast.hashFrom P H m off := by
  induction m generalizing H off with
  | zero => rfl
  | succ m ih => simp only [hashFrom, Fast.hashFrom, compressR_eq, ih]

def sha256 (msg : ByteArray) : ByteArray :=
  let P := padBytes msg
  squeeze (hashFrom P H0 (P.size / 64) 0)

theorem sha256_eq (msg : ByteArray) : sha256 msg = Fast.sha256 msg := by
  simp only [sha256, Fast.sha256, Fast.hashAll, hashFrom_eq]

def objHash (b : ByteArray) : Cli.Hash := (sha256 b).toList

theorem objHash_eq (b : ByteArray) : objHash b = objHashB b := by
  rw [objHash, sha256_eq]
  simp only [objHashB, Hash.Sha256.sha256, Hash.Sha256.Digest.toList, BA.toList_eq]

def put (B : ObjectBuilder) (b : ByteArray) : Option ObjectBuilder :=
  let h := objHash b
  match B.cache[h]? with
  | some prior => if eqB prior b then some B else none
  | none => some ⟨⟨(h,b)::B.objects.objs⟩,B.cache.insert h b⟩

theorem put_eq (B : ObjectBuilder) (b : ByteArray) : put B b = B.put b := by
  simp only [put, ObjectBuilder.put, objHash_eq]
  rfl

def build (bs : List ByteArray) : Option FObjs :=
  (bs.foldlM put ⟨{},{}⟩).map (·.objects)

theorem build_eq (bs : List ByteArray) : build bs = buildObjectsHash bs := by
  have he : put = ObjectBuilder.put := funext fun B => funext fun b => put_eq B b
  simp only [build, he, buildObjectsHash]

#print axioms rounds_eq
#print axioms compressR_eq
#print axioms sha256_eq
#print axioms objHash_eq
#print axioms build_eq
end Mochi.Impl.Fast.Sha256R
