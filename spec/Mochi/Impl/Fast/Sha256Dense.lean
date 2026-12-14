import Mochi.Impl.Fast.Sha256R
import Init.Data.Vector.OfFn

/-! The same client hash, constructing its fixed vectors directly as arrays.
The reference Hash library and its stricter axiom ceiling are unchanged.
No global compiler replacement is installed by this module. -/
namespace Mochi.Impl.Fast.Sha256Dense
open Hash.Sha256 Hash.Sha256.Fast Mochi.Impl

@[inline] def ofFn {α : Type} {n : Nat} (f : Fin n → α) : Vector α n :=
  Vector.ofFn f

theorem ofFn_eq {α : Type} {n : Nat} (f : Fin n → α) : ofFn f = Vec.ofFn f := by
  apply Vector.ext
  intro i hi
  simp only [ofFn, Vector.getElem_ofFn, Vec.getElem_ofFn]

@[inline] def small0 (x : Word) : Word :=
  ((x >>> 7) ||| (x <<< 25)) ^^^ ((x >>> 18) ||| (x <<< 14)) ^^^ (x >>> 3)

@[inline] def small1 (x : Word) : Word :=
  ((x >>> 17) ||| (x <<< 15)) ^^^ ((x >>> 19) ||| (x <<< 13)) ^^^ (x >>> 10)

theorem small0_eq (x : Word) : small0 x = σ0 x := rfl
theorem small1_eq (x : Word) : small1 x = σ1 x := rfl

def wordsAt (bs : ByteArray) (off : Nat) : Vector Word 16 :=
  ofFn fun i : Fin 16 => wordAt bs off i.1

theorem wordsAt_eq (bs : ByteArray) (off : Nat) : wordsAt bs off = Fast.wordsAt bs off := by
  simp only [wordsAt, Fast.wordsAt, ofFn_eq]

def scheduleInit (w : Vector Word 16) : Vector Word 64 :=
  w.append (Vector.replicate 48 0)

theorem scheduleInit_eq (w : Vector Word 16) : scheduleInit w = Fast.scheduleInit w := by
  apply Vector.ext
  intro i hi
  rw [Fast.scheduleInit, Vec.getElem_ofFn]
  by_cases h : i < 16
  · rw [dite_eq_left h]
    exact Vector.getElem_append_left (xs := w) (ys := Vector.replicate 48 0) h
  · rw [dite_eq_right h]
    exact (Vector.getElem_append_right (xs := w) (ys := Vector.replicate 48 0)
      (by omega) (by omega)).trans (Vector.getElem_replicate ..)

@[inline] def scheduleStep (i : Nat) (hi : i < 48) (acc : Vector Word 64) : Vector Word 64 :=
  have h2 : i + 16 - 2 < 64 := by omega
  have h7 : i + 16 - 7 < 64 := by omega
  have h15 : i + 16 - 15 < 64 := by omega
  have h16 : i + 16 - 16 < 64 := by omega
  acc.set (i + 16)
    (small1 acc[i + 16 - 2] + acc[i + 16 - 7] + small0 acc[i + 16 - 15] + acc[i + 16 - 16])
    (by omega)

theorem scheduleStep_eq (i : Nat) (hi : i < 48) (acc : Vector Word 64) :
    scheduleStep i hi acc = Fast.scheduleStep i hi acc := by
  simp only [scheduleStep, Fast.scheduleStep, small0_eq, small1_eq]

def schedule (w : Vector Word 16) : Vector Word 64 :=
  Nat.fold 48 scheduleStep (scheduleInit w)

theorem schedule_eq (w : Vector Word 16) : schedule w = Fast.schedule w := by
  have he : scheduleStep = Fast.scheduleStep := by
    funext i hi acc
    exact scheduleStep_eq i hi acc
  simp only [schedule, Fast.schedule, he, scheduleInit_eq]

@[inline] def addState (H final : St) : St :=
  #v[H[0] + final[0], H[1] + final[1], H[2] + final[2], H[3] + final[3],
     H[4] + final[4], H[5] + final[5], H[6] + final[6], H[7] + final[7]]

theorem addState_eq (H final : St) : addState H final = Vec.ofFn (fun i : Fin 8 => H[i.1] + final[i.1]) := by
  apply Vector.ext
  intro i hi
  simp only [Vec.getElem_ofFn]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

def compress (H : St) (w : Vector Word 16) : St :=
  addState H (Sha256R.rounds (schedule w) 64 (by omega) H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7])

theorem compress_eq (H : St) (w : Vector Word 16) : compress H w = Sha256R.compressR H w := by
  calc
    _ = addState H (Sha256R.rounds (Fast.schedule w) 64 (by omega)
        H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]) :=
      congrArg (fun t => addState H (Sha256R.rounds t 64 (by omega)
        H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7])) (schedule_eq w)
    _ = _ := addState_eq H _

def hashFrom (P : ByteArray) : St → Nat → Nat → St
  | H, 0, _ => H
  | H, m + 1, off => hashFrom P (compress H (wordsAt P off)) m (off + 64)

theorem hashFrom_eq (P : ByteArray) (m : Nat) (H : St) (off : Nat) :
    hashFrom P H m off = Sha256R.hashFrom P H m off := by
  induction m generalizing H off with
  | zero => rfl
  | succ m ih => simp only [hashFrom, Sha256R.hashFrom, wordsAt_eq, compress_eq, ih]

def sha256 (msg : ByteArray) : ByteArray :=
  let P := padBytes msg
  squeeze (hashFrom P H0 (P.size / 64) 0)

theorem sha256_eq (msg : ByteArray) : sha256 msg = Sha256R.sha256 msg := by
  simp only [sha256, Sha256R.sha256, hashFrom_eq]

def objHash (b : ByteArray) : Cli.Hash := (sha256 b).toList

theorem objHash_eq (b : ByteArray) : objHash b = Sha256R.objHash b := by
  simp only [objHash, Sha256R.objHash, sha256_eq]

def put (B : ObjectBuilder) (b : ByteArray) : Option ObjectBuilder :=
  let h := objHash b
  match B.cache[h]? with
  | some prior => if eqB prior b then some B else none
  | none => some ⟨⟨(h,b)::B.objects.objs⟩,B.cache.insert h b⟩

theorem put_eq (B : ObjectBuilder) (b : ByteArray) : put B b = Sha256R.put B b := by
  simp only [put, Sha256R.put, objHash_eq]
  rfl

def build (bs : List ByteArray) : Option FObjs :=
  (bs.foldlM put ⟨{},{}⟩).map (·.objects)

theorem build_eq (bs : List ByteArray) : build bs = Sha256R.build bs := by
  have he : put = Sha256R.put := funext fun B => funext fun b => put_eq B b
  simp only [build, Sha256R.build, he]

#print axioms ofFn_eq
#print axioms schedule_eq
#print axioms compress_eq
#print axioms sha256_eq
#print axioms build_eq
end Mochi.Impl.Fast.Sha256Dense
