import Mochi.Disk.BootLocs

namespace Mochi.Disk
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Codec

/-- Fold a covered prefix in place, without allocating a second object file. -/
@[inline] def prefixFold {α : Type} (b : ByteArray) (n : Nat) (f : α → UInt8 → α) (a : α) : α :=
  b.foldl f a 0 (min n b.size)

theorem prefixFold_loop {α : Type} (f : α → UInt8 → α) (b : ByteArray)
    (stop : Nat) (hb : stop ≤ b.size) :
    ∀ i j a, j+i = stop →
      ByteArray.foldlM.loop (m := Id) (fun a x => pure (f a x)) b stop hb i j a =
        ((b.toList.drop j).take i).foldl f a
  | 0, j, a, _ => by
    unfold ByteArray.foldlM.loop
    split <;> simp only [List.take_zero,List.foldl_nil] <;> rfl
  | i+1, j, a, h => by
    unfold ByteArray.foldlM.loop
    have hj : j < stop := by omega
    have hjb : j < b.size := Nat.lt_of_lt_of_le hj hb
    simp only [hj,↓reduceDIte]
    rw [BA.drop_cons b hjb,List.take_succ_cons,List.foldl_cons]
    exact prefixFold_loop f b stop hb i (j+1) _ (by omega)

theorem prefixFold_eq {α : Type} (b : ByteArray) (n : Nat) (f : α → UInt8 → α) (a : α) :
    prefixFold b n f a = (b.extract 0 n).foldl f a := by
  rw [Mochi.Impl.Fast.foldl_eq]
  unfold prefixFold
  simp only [ByteArray.foldl,ByteArray.foldlM,Nat.min_le_right,↓reduceDIte,Nat.sub_zero]
  rw [prefixFold_loop f b (min n b.size) (Nat.min_le_right _ _) _ 0 a (by omega)]
  simp only [Id.run,List.drop_zero,BA.toList_extract,Nat.sub_zero]
  congr 1
  simp

/-- Separate from the writer-table stamp: this advances at every successful
boot and binds the exact canonical locator/index payload to its store prefixes. -/
structure BootIndexStamp where
  objLen : Nat
  objH : Nat
  logLen : Nat
  logH : Nat
  dataH : Nat
  deriving Repr, DecidableEq

def bootIndexStampC : Codec BootIndexStamp :=
  Codec.iso (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat
    (Codec.prod Codec.nat Codec.nat))))
    (fun (a,b,c,d,e) => ⟨a,b,c,d,e⟩)
    (fun s => (s.objLen,s.objH,s.logLen,s.logH,s.dataH)) (fun _ => rfl)

def bootIndexStampB : BCodec bootIndexStampC :=
  BCodec.iso (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
    (BCodec.prod BCodec.nat BCodec.nat)))) _ _ _

def bootIndexDataC : Codec (List (Hash × Nat × Nat) × List (Nat × Nat × Nat)) :=
  Codec.prod (Codec.list locC) (Codec.list ixC)

def bootIndexDataB : BCodec bootIndexDataC :=
  BCodec.prod (BCodec.list (BCodec.prod BCodec.bytes (BCodec.prod BCodec.nat BCodec.nat)))
    (BCodec.list (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat BCodec.nat)))

theorem bootIndexStamp_roundtrip (s : BootIndexStamp) :
    bootIndexStampB.decode (bootIndexStampB.enc s ByteArray.empty) = some s := by
  rw [BCodec.decode_eq,bootIndexStampB.enc_ok]
  simp only [ByteArray.toList_empty,List.nil_append]
  exact Codec.decode_encode _ _

theorem bootIndexData_roundtrip (s : List (Hash × Nat × Nat) × List (Nat × Nat × Nat)) :
    bootIndexDataB.decode (bootIndexDataB.enc s ByteArray.empty) = some s := by
  rw [BCodec.decode_eq,bootIndexDataB.enc_ok]
  simp only [ByteArray.toList_empty,List.nil_append]
  exact Codec.decode_encode _ _

/-- Bound the canonical text index and its streaming header state to an
exact store prefix. The checksum-framed stamp is published last. -/
structure BootTextStamp where
  objLen : Nat
  objH : Nat
  logLen : Nat
  logH : Nat
  dataH : Nat
  changes : Nat
  count : Nat
  sorted : Bool
  prev : Option Nat
  deriving Repr, DecidableEq

def bootTextStampC : Codec BootTextStamp :=
  Codec.iso
    (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat
      (Codec.prod Codec.nat (Codec.prod Codec.nat (Codec.prod Codec.nat
        (Codec.prod Codec.bool (Codec.option Codec.nat)))))))))
    (fun (a,b,c,d,e,f,g,h,i) => ⟨a,b,c,d,e,f,g,h,i⟩)
    (fun s => (s.objLen,s.objH,s.logLen,s.logH,s.dataH,s.changes,s.count,s.sorted,s.prev))
    (fun _ => rfl)

def bootTextStampB : BCodec bootTextStampC :=
  BCodec.iso
    (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
      (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
        (BCodec.prod BCodec.bool (BCodec.option BCodec.nat))))))))) _ _ _

theorem bootTextStamp_roundtrip (s : BootTextStamp) :
    bootTextStampB.decode (bootTextStampB.enc s ByteArray.empty) = some s := by
  rw [BCodec.decode_eq,bootTextStampB.enc_ok]
  simp only [ByteArray.toList_empty,List.nil_append]
  exact Codec.decode_encode _ _

/-- A cache is only a proposal. An exact comparison with the original builder
establishes the returned value without assumptions about the proposal's origin,
checksums, store health, or prefix identity. -/
def checkedMemo {α : Type} [DecidableEq α] (canonical : α) (candidate : Option α) : α × Bool :=
  match candidate with
  | none => (canonical,false)
  | some cached => if cached = canonical then (cached,true) else (canonical,false)

theorem checkedMemo_eq {α : Type} [DecidableEq α]
    (canonical : α) (candidate : Option α) :
    (checkedMemo canonical candidate).1 = canonical := by
  cases candidate with
  | none => rfl
  | some cached =>
    simp only [checkedMemo]
    split
    · next h => exact h
    · rfl

theorem checkedMemo_hit {α : Type} [DecidableEq α]
    (canonical : α) (candidate : Option α)
    (h : (checkedMemo canonical candidate).2 = true) :
    candidate = some canonical := by
  cases candidate with
  | none => cases h
  | some cached =>
    simp only [checkedMemo] at h
    split at h
    · next he => exact congrArg some he
    · cases h

/-- The boot's locator/index selection equals the original builder on every
input, including unresolved stores and arbitrarily corrupt cache proposals. -/
theorem checkedLocsIx_eq (ob lb : ByteArray)
    (candidate : Option (List (Hash × Nat × Nat) × List (Nat × Nat × Nat))) :
    (checkedMemo (locsIx ob lb) candidate).1 = locsIx ob lb :=
  checkedMemo_eq _ _

#print axioms checkedMemo_eq
#print axioms checkedMemo_hit
#print axioms checkedLocsIx_eq

#print axioms prefixFold_eq
#print axioms bootTextStamp_roundtrip
#print axioms locsIxMemo_eq
#print axioms bootIndexStamp_roundtrip
#print axioms bootIndexData_roundtrip
end Mochi.Disk
