import Mochi.Disk.TextSpansDirect
import Mochi.Disk.BootTexts
import Mochi.Disk.Guard

/-! Exact streaming verification of a saved text index. At most one object's
numeric rows are encoded. A hit neither constructs the complete canonical
index nor writes it back. Checksums are rejection hints, not certificates. -/
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Fast

/-- Check each canonical chunk in place and recompute the header state. -/
def checkTextBody (raw : ByteArray) (get : Nat → List (Nat × Nat × Nat)) :
    List Nat → Nat → Nat → Bool × Option Nat → Option (Nat × (Bool × Option Nat))
  | [], off, count, scan => if off = raw.size then some (count,scan) else none
  | c::cs, off, count, scan =>
    let rows := get c
    let cells := ixCells rows
    let chunk := cellsBA cells.toArray
    if cells.all (· < 256^8) && count+cells.length < 256^8 then
      if raw.extract off (off+chunk.size) = chunk then
        checkTextBody raw get cs (off+chunk.size) (count+cells.length)
          (rows.foldl textOrderStep scan)
      else none
    else none

theorem cellsBA_size (cs : List Nat) : (cellsBA cs.toArray).size = 8*cs.length := by
  rw [cellsBA_eq]
  simp only [List.toList_toArray,cellsB,← BA.length_toList,BA.toList_toByteArray,bodyT_length]

theorem extract_then_drop (raw chunk : ByteArray) (off : Nat)
    (h : raw.extract off (off+chunk.size) = chunk) :
    raw.toList.drop off = chunk.toList ++ raw.toList.drop (off+chunk.size) := by
  have he := congrArg ByteArray.toList h
  rw [BA.toList_extract] at he
  have hd : (raw.toList.drop off).drop chunk.size = raw.toList.drop (off+chunk.size) := by
    rw [List.drop_drop]
  have ht : (raw.toList.drop off).take chunk.size = chunk.toList := by
    simpa only [Nat.add_sub_cancel_left] using he
  rw [← hd,← ht,List.take_append_drop]

/-- Successful validation certifies every byte and both header accumulators. -/
theorem checkTextBody_sound (raw : ByteArray) (get : Nat → List (Nat × Nat × Nat))
    (cs : List Nat) (off count : Nat) (scan : Bool × Option Nat) (out : Nat × (Bool × Option Nat))
    (h : checkTextBody raw get cs off count scan = some out) :
    raw.toList.drop off = bodyT (ixCells (cs.flatMap get)) ∧
      out.1 = count+(ixCells (cs.flatMap get)).length ∧
      out.2 = (cs.flatMap get).foldl textOrderStep scan := by
  induction cs generalizing off count scan with
  | nil =>
    simp only [checkTextBody] at h
    split at h
    · next he =>
      cases h
      simp [he,bodyT,ixCells]
    · cases h
  | cons c cs ih =>
    simp only [checkTextBody] at h
    split at h
    · split at h
      · next he =>
        obtain ⟨hb,hc,hs⟩ := ih _ _ _ h
        refine ⟨?_,?_,?_⟩
        · rw [extract_then_drop raw _ off he,hb]
          simp only [cellsBA_eq,cellsB,BA.toList_toByteArray,
            List.flatMap_cons,ixCells_append,bodyT,List.flatMap_append]
        · simpa only [List.flatMap_cons,ixCells_append,List.length_append,Nat.add_assoc] using hc
        · simpa only [List.flatMap_cons,List.foldl_append] using hs
      · cases h
    · cases h

/-- Check the body and exact header. The stamp's sorted/prev fields are not
trusted, even when the auxiliary file checksum has been recomputed. -/
def verifyTextBytes (raw : ByteArray) (get : Nat → List (Nat × Nat × Nat)) (cs : List Nat) :
    Option (Nat × (Bool × Option Nat)) := do
  let out ← checkTextBody raw get cs 16 0 (true,none)
  if raw.extract 0 16 = hdrB (if out.2.1 then tabMagicS else tabMagic) out.1 then
    some out else none

theorem verifyTextBytes_sound (raw : ByteArray) (get : Nat → List (Nat × Nat × Nat))
    (cs : List Nat) (out : Nat × (Bool × Option Nat))
    (h : verifyTextBytes raw get cs = some out) :
    raw = encIx (cs.flatMap get) ∧
      out.1 = (ixCells (cs.flatMap get)).length ∧
      out.2 = (cs.flatMap get).foldl textOrderStep (true,none) := by
  unfold verifyTextBytes at h
  cases hb : checkTextBody raw get cs 16 0 (true,none) with
  | none => simp [hb] at h
  | some result =>
    simp only [hb,bind,Option.bind] at h
    by_cases hh : raw.extract 0 16 = hdrB (if result.2.1 then tabMagicS else tabMagic) result.1
    · rw [if_pos hh] at h
      cases h
      obtain ⟨hbody,hcount,hscan⟩ := checkTextBody_sound raw get cs 16 0 (true,none) out hb
      simp only [Nat.zero_add] at hcount
      refine ⟨?_,hcount,hscan⟩
      apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
      have hhead := congrArg ByteArray.toList hh
      rw [BA.toList_extract] at hhead
      simp only [List.drop_zero,Nat.sub_zero] at hhead
      rw [hcount,hscan,textOrderScan_eq] at hhead
      rw [← List.take_append_drop 16 raw.toList,hhead,hbody]
      simp only [hdrB,encIx,encTM,BA.toList_toByteArray]
    · rw [if_neg hh] at h
      cases h

/-- A cheap verified hit; otherwise select the original builder. -/
def checkedTextBytes (D : RdTables) (candidate : Option ByteArray) : ByteArray :=
  match candidate with
  | some raw => if (verifyTextBytes raw (checkedTextSpans D) D.small.storeOrder.toList).isSome
      then raw else encIx (textSpanRows D)
  | none => encIx (textSpanRows D)

theorem checkedTextBytes_eq (D : RdTables) (candidate : Option ByteArray) :
    checkedTextBytes D candidate = encIx (textSpanRows D) := by
  cases candidate with
  | none => rfl
  | some raw =>
    simp only [checkedTextBytes]
    split
    · next h =>
      cases hv : verifyTextBytes raw (checkedTextSpans D) D.small.storeOrder.toList with
      | none => simp [hv] at h
      | some out => exact (verifyTextBytes_sound _ _ _ out hv).1
    · rfl

#print axioms checkTextBody_sound
#print axioms verifyTextBytes_sound
#print axioms checkedTextBytes_eq
end Mochi.Disk
