import Mochi.Impl.Fast.CkptB
import Mochi.Impl.Fast.Cli
import Mochi.Impl.Fast.ReplayB
import Mochi.Crash.Wal

/-!
# C16-R-load: loading the store from `ByteArray`s

The store's object file is read at boot as a `List UInt8` (32 bytes of memory per
byte of file) and split into frames that are lists again: on Cove (a 277 MB
`.mochi/objects`) the boot peaks at 20.5 GB before the daemon's own copies
(board C16-R-load, C31-G7). Here the same reads on the bytes as they come from
the file, with frames as slices:

* `unframeB`, `readFramesB`: `unframe`, `readFrames` at a position
  (`unframeB_eq`, `readFramesB_eq`).
* `framesB`, `validB`: `frames`, and whether recovery would keep the file as it
  is (`Crash.valid c = c`, which re-encodes every frame: `validB_iff`).
* `FObjs.putB`: `FObjs.put` on the object's bytes (`putB_eq`).
* `FState.loadB`: `FState.load` (`loadB_eq`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Codec

/-! ## Bytes -/

theorem toByteArray_toList (b : ByteArray) : b.toList.toByteArray = b := by
  apply ByteArray.ext
  rw [← Array.toList_inj, ← BA.toList_eq, ← BA.toList_eq, toList_toByteArray]

theorem ByteArray.eq_iff_toList {a b : ByteArray} : a = b ↔ a.toList = b.toList := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply ByteArray.ext
    rw [← Array.toList_inj, ← BA.toList_eq, ← BA.toList_eq, h]

/-- Byte equality without lists or boxed arrays (`ByteArray.beq`, compiled as `memcmp`). -/
def eqB (a b : ByteArray) : Bool := ByteArray.beq a b

theorem eqB_iff (a b : ByteArray) : eqB a b = true ↔ a.toList = b.toList := by
  unfold eqB ByteArray.beq
  rw [beq_iff_eq, BA.toList_eq, BA.toList_eq, Array.toList_inj]

/-! ## Frames -/

/-- `unframe` at position `i`: the payload and the position after the frame. -/
def unframeB (arr : ByteArray) (i : Nat) : Option (ByteArray × Nat) :=
  match BCodec.decNatB arr i with
  | none => none
  | some (n, j) =>
    let p := arr.extract j (j + n)
    if (arr.extract (j + n) (j + n + 8)).toList = checksumB p then some (p, j + n + 8) else none

theorem decNatB_drop (arr : ByteArray) (i : Nat) (hi : i ≤ arr.size) :
    BCodec.decNatB arr i = (decNat (arr.toList.drop i)).map (fun p => (p.1, arr.size - p.2.length)) ∧
      ∀ p, decNat (arr.toList.drop i) = some p → p.2 <:+ arr.toList :=
  BCodec.nat.dec_ok arr i hi

/-- **`unframeB` is `unframe` on the bytes from `i`.** -/
theorem unframeB_eq (arr : ByteArray) (i : Nat) (hi : i ≤ arr.size) :
    (unframeB arr i).map (fun pk => (pk.1.toList, arr.toList.drop pk.2)) = unframe (arr.toList.drop i) := by
  obtain ⟨h1, h2⟩ := decNatB_drop arr i hi
  unfold unframeB unframe
  rw [h1]
  cases hd : decNat (arr.toList.drop i) with
  | none => rfl
  | some nr =>
    obtain ⟨n, r⟩ := nr
    have hdr := BA.drop_pos (h2 _ hd)
    simp only [Option.map_some]
    have e1 : (arr.extract (arr.size - r.length) (arr.size - r.length + n)).toList = r.take n := by
      rw [BA.toList_extract, hdr]; congr 1; omega
    have e2 : (arr.extract (arr.size - r.length + n) (arr.size - r.length + n + 8)).toList =
        (r.drop n).take 8 := by
      rw [BA.toList_extract, ← List.drop_drop, hdr]; congr 1; omega
    rw [e2, checksumB_eq, e1]
    by_cases hc : (r.drop n).take 8 = checksum (r.take n)
    · have hl : n + 8 ≤ r.length := by
        have := congrArg List.length hc
        rw [checksum_length, List.length_take, List.length_drop] at this
        omega
      simp only [hc, ↓reduceIte, Option.map_some, e1, hl, and_self]
      congr 2
      rw [show arr.size - r.length + n + 8 = (arr.size - r.length) + (n + 8) by omega,
        ← List.drop_drop, hdr]
    · simp only [hc, ↓reduceIte, Option.map_none, and_false]

theorem unframeB_lt {arr : ByteArray} {i : Nat} {p : ByteArray} {k : Nat} (h : unframeB arr i = some (p, k)) :
    i < k ∧ k ≤ arr.size := by
  have hi : i < arr.size := by
    refine Classical.byContradiction fun hn => ?_
    unfold unframeB at h
    rw [BCodec.decNatB] at h
    simp [show ¬ i < arr.size from hn] at h
  obtain ⟨h1, h2⟩ := decNatB_drop arr i (Nat.le_of_lt hi)
  unfold unframeB at h
  rw [h1] at h
  cases hd : decNat (arr.toList.drop i) with
  | none => rw [hd] at h; cases h
  | some nr =>
    obtain ⟨n, r⟩ := nr
    rw [hd] at h
    simp only [Option.map_some] at h
    have hlt := decNat_length hd
    simp only [List.length_drop, BA.length_toList] at hlt
    have hdr := BA.drop_pos (h2 _ hd)
    split at h
    · rename_i hc
      cases h
      have hl : ((arr.extract (arr.size - r.length + n) (arr.size - r.length + n + 8)).toList).length = 8 := by
        rw [hc, checksumB_eq, checksum_length]
      rw [BA.length_toList, ByteArray.size_extract] at hl
      omega
    · cases h

/-- `readFrames` from position `i`: the payloads, and the position of the unread rest. -/
def readFramesB (arr : ByteArray) (i : Nat) : List ByteArray × Nat :=
  match h : unframeB arr i with
  | some (p, k) =>
    have := unframeB_lt h
    let (ps, t) := readFramesB arr k
    (p :: ps, t)
  | none => ([], i)
termination_by arr.size - i

/-- **`readFramesB` is `readFrames` on the bytes from `i`**: the same payloads, and the
position of the same unread rest. -/
theorem readFramesB_eq (arr : ByteArray) (i : Nat) (hi : i ≤ arr.size) :
    ((readFramesB arr i).1.map ByteArray.toList, arr.toList.drop (readFramesB arr i).2) =
      readFrames (arr.toList.drop i) ∧ (readFramesB arr i).2 ≤ arr.size := by
  rw [readFramesB]
  split
  · rename_i p k h
    obtain ⟨hk1, hk2⟩ := unframeB_lt h
    have hu := unframeB_eq arr i hi
    rw [h] at hu
    simp only [Option.map_some] at hu
    obtain ⟨ih, hle⟩ := readFramesB_eq arr k hk2
    rw [readFrames_some hu.symm]
    refine ⟨?_, hle⟩
    rw [← ih]
    rfl
  · rename_i h
    have hu := unframeB_eq arr i hi
    rw [h] at hu
    rw [readFrames_none hu.symm]
    exact ⟨rfl, hi⟩
termination_by arr.size - i
decreasing_by omega

/-! ## Recovery's check -/

/-- `frames`. -/
def framesB (ps : List ByteArray) : ByteArray := ps.foldl (fun acc p => acc ++ frameB p) ByteArray.empty

theorem framesB_go (ps : List ByteArray) (acc : ByteArray) :
    (ps.foldl (fun acc p => acc ++ frameB p) acc).toList = acc.toList ++ frames (ps.map ByteArray.toList) := by
  induction ps generalizing acc with
  | nil => simp [frames]
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, BA.toList_append, frameB_eq, List.map_cons, frames, List.flatMap_cons,
      List.append_assoc]

theorem framesB_toList (ps : List ByteArray) : (framesB ps).toList = frames (ps.map ByteArray.toList) := by
  unfold framesB
  rw [framesB_go]
  simp [BA.toList_eq]

/-- Whether recovery keeps the file as it is (`Crash.valid c = c`): its frames
re-encoded are its bytes. One byte array, no lists. -/
def validB (c : ByteArray) : Bool := eqB (framesB (readFramesB c 0).1) c

theorem validB_iff (c : ByteArray) : validB c = true ↔ Crash.valid c.toList = c.toList := by
  unfold validB Crash.valid
  rw [eqB_iff, framesB_toList]
  have := (readFramesB_eq c 0 (Nat.zero_le _)).1
  rw [List.drop_zero] at this
  rw [← this]

/-! ## Objects -/

/-- `objHash` on the object's bytes. -/
def objHashB (b : ByteArray) : Cli.Hash := (Hash.Sha256.sha256 b).toList

theorem objHashB_eq (b : ByteArray) : objHashB b = objHash b.toList := by
  unfold objHashB objHash
  rw [toByteArray_toList]

/-- `FObjs.put` on the object's bytes (kept as they are). -/
def FObjs.putB (b : ByteArray) (s : FObjs) : Option (Cli.Hash × FObjs) :=
  let h := objHashB b
  match s.get h with
  | some b' => if eqB b' b then some (h, s) else none
  | none => some (h, ⟨(h, b) :: s.objs⟩)

theorem FObjs.putB_eq (b : ByteArray) (s : FObjs) : FObjs.putB b s = FObjs.put b.toList s := by
  unfold FObjs.putB FObjs.put
  simp only [objHashB_eq]
  cases s.get (objHash b.toList) with
  | none => simp [toByteArray_toList]
  | some b' =>
    simp only
    by_cases h : b'.toList = b.toList
    · simp [h, (eqB_iff b' b).2 h]
    · have : eqB b' b = false := by
        cases he : eqB b' b with
        | false => rfl
        | true => exact absurd ((eqB_iff b' b).1 he) h
      simp [h, this]

/-! ## Loading -/

/-- `FState.load` on the files' bytes: object frames are slices, never lists. -/
def FState.loadB (ob lb : ByteArray) : Except String FState := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) {}
    | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  rs.foldlM FState.replay { (default : FState) with objs := os }

/-- The objects' frames: `readFrames` on the list, from the slices. -/
theorem objs_frames (ob : ByteArray) :
    (readFrames ob.toList).1 = (readFramesB ob 0).1.map ByteArray.toList ∧
      ((readFrames ob.toList).2.isEmpty = ((readFramesB ob 0).2 == ob.size)) := by
  obtain ⟨h, hle⟩ := readFramesB_eq ob 0 (Nat.zero_le _)
  rw [List.drop_zero] at h
  rw [← h]
  refine ⟨rfl, ?_⟩
  simp only [List.isEmpty_iff, List.drop_eq_nil_iff, BA.length_toList]
  cases hb : ((readFramesB ob 0).2 == ob.size) with
  | true => simp at hb; simp [hb]
  | false => simp at hb; simp; omega

theorem foldl_putB (objs : List ByteArray) :
    objs.foldlM (fun s b => (FObjs.putB b s).map (·.2)) ({} : FObjs) =
      (objs.map ByteArray.toList).foldlM (fun s b => (FObjs.put b s).map (·.2)) {} := by
  simp only [List.foldlM_map, FObjs.putB_eq]

/-- **`FState.loadB` is `FState.load` on the files' bytes.** -/
theorem loadB_eq (ob lb : ByteArray) : FState.loadB ob lb = FState.load ob.toList lb.toList := by
  unfold FState.loadB FState.load
  obtain ⟨h1, h2⟩ := objs_frames ob
  rcases hr : readFramesB ob 0 with ⟨objs, oend⟩
  rcases hl : readFrames ob.toList with ⟨objsL, otail⟩
  rw [hr, hl] at h1 h2
  simp only at h1 h2
  subst h1
  dsimp only
  rw [← h2, foldl_putB]
  rfl

end Mochi.Impl.Fast
