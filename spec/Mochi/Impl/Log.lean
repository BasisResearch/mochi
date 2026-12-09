import Mochi.Impl.Hash

/-!
# The changeset log (WAL framing)

The log is an append-only list of records. On disk each record is a frame:
its length, its payload, and an 8-byte checksum of the payload. Reading
stops at the first frame that does not check out. Theorems:

* `readLog_frames`: reading back what was written gives the records.
* `readLog_append`: frames written before some trailing bytes are always
  recovered, whatever those bytes are (a crash cannot corrupt an earlier,
  completely written record).
* `readLog_torn`: a torn final frame (any strict prefix of a frame) is
  dropped, and nothing else is.

There is no crash model yet (M4/T10); these are the pure halves of the WAL
recovery argument.
-/

namespace Mochi.Impl

open Codec

/-- One frame: length, payload, checksum. -/
def frame (p : Bytes) : Bytes := encNat p.length ++ p ++ checksum p

def frames (ps : List Bytes) : Bytes := ps.flatMap frame

/-- Read one frame off the front. -/
def unframe (b : Bytes) : Option (Bytes × Bytes) :=
  match decNat b with
  | none => none
  | some (n, r) =>
    if n + 8 ≤ r.length ∧ (r.drop n).take 8 = checksum (r.take n) then
      some (r.take n, r.drop (n + 8))
    else none

/-- `unframe` without the length test: the checksum comparison implies it, and
`r.length` walks the whole rest of the file, which made reading a store
quadratic (a 290 MB objects file took longer than its import). Compiled code
runs this one (`unframe_fast`). -/
def unframeFast (b : Bytes) : Option (Bytes × Bytes) :=
  match decNat b with
  | none => none
  | some (n, r) =>
    if (r.drop n).take 8 = checksum (r.take n) then some (r.take n, r.drop (n + 8)) else none

@[csimp] theorem unframe_fast : @unframe = @unframeFast := by
  funext b
  unfold unframe unframeFast
  split
  · rfl
  · rename_i n r _
    by_cases he : (r.drop n).take 8 = checksum (r.take n)
    · have hl : ((r.drop n).take 8).length = 8 := by rw [he, checksum_length]
      simp only [List.length_take, List.length_drop] at hl
      have : n + 8 ≤ r.length := by omega
      simp [he, this]
    · simp [he]

theorem decNat_length : ∀ {b r : Bytes} {n : Nat}, decNat b = some (n, r) → r.length < b.length
  | [], _, _, h => by cases h
  | x :: b, r, n, h => by
    unfold decNat at h
    split at h
    · cases h; simp
    · obtain ⟨⟨m, r'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have := decNat_length h'
      simp; omega

theorem unframe_length {b p r : Bytes} (h : unframe b = some (p, r)) : r.length < b.length := by
  unfold unframe at h
  cases hd : decNat b with
  | none => simp [hd] at h
  | some nr =>
    obtain ⟨n, r'⟩ := nr
    simp only [hd] at h
    split at h
    · cases h
      have := decNat_length hd
      simp; omega
    · cases h

/-- Read frames until one fails; returns the payloads and the unread rest. -/
def readFrames (b : Bytes) : List Bytes × Bytes :=
  match h : unframe b with
  | some (p, r) =>
    have := unframe_length h
    let (ps, t) := readFrames r
    (p :: ps, t)
  | none => ([], b)
termination_by b.length

def readLog (b : Bytes) : List Bytes := (readFrames b).1

theorem unframe_frame (p rest : Bytes) : unframe (frame p ++ rest) = some (p, rest) := by
  unfold unframe frame
  have hc := checksum_length p
  rw [List.append_assoc, List.append_assoc, decNat_encNat]
  simp only
  have h1 : (p ++ (checksum p ++ rest)).take p.length = p := by simp
  have h2 : ((p ++ (checksum p ++ rest)).drop p.length).take 8 = checksum p := by
    simp [hc]
  have h3 : (p ++ (checksum p ++ rest)).drop (p.length + 8) = rest := by
    rw [← List.drop_drop]; simp [← hc]
  split
  · rw [h1, h3]
  · rename_i hn
    exact absurd ⟨by simp [hc], by rw [h2, h1]⟩ hn

theorem readFrames_cons (p rest : Bytes) :
    readFrames (frame p ++ rest) = (p :: (readFrames rest).1, (readFrames rest).2) := by
  rw [readFrames]
  split
  · rename_i q r h
    rw [unframe_frame] at h
    cases h
    rfl
  · rename_i h
    rw [unframe_frame] at h
    cases h

theorem readFrames_append (ps : List Bytes) (t : Bytes) :
    readFrames (frames ps ++ t) = (ps ++ (readFrames t).1, (readFrames t).2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show readFrames ((frame p ++ frames ps) ++ t) = _
    rw [List.append_assoc, readFrames_cons, ih]
    rfl

theorem readLog_append (ps : List Bytes) (t : Bytes) :
    readLog (frames ps ++ t) = ps ++ readLog t := by
  unfold readLog; rw [readFrames_append]

theorem readFrames_nil : readFrames [] = ([], []) := by
  rw [readFrames]
  split
  · rename_i h; simp [unframe, decNat] at h
  · rfl

theorem readLog_frames (ps : List Bytes) : readLog (frames ps) = ps := by
  have := readLog_append ps []
  rw [List.append_nil] at this
  rw [this]; simp [readLog, readFrames_nil]

/-- A strict prefix of a frame does not parse as a frame. -/
theorem decNat_take_encNat (n : Nat) {k : Nat} (hk : k < (encNat n).length) :
    decNat ((encNat n).take k) = none := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    unfold encNat at hk ⊢
    by_cases h : n < 128
    · simp only [h, ↓reduceIte, List.length_singleton] at hk ⊢
      have : k = 0 := by omega
      subst this; rfl
    · simp only [h, ↓reduceIte, List.length_cons] at hk ⊢
      cases k with
      | zero => rfl
      | succ k =>
        have hb : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by simp; omega
        have hn : ¬ n % 128 + 128 < 128 := by omega
        simp only [List.take_succ_cons, decNat, hb, hn, ↓reduceIte]
        rw [ih (n / 128) (by omega) (by omega)]
        rfl

theorem unframe_torn (p : Bytes) {k : Nat} (hk : k < (frame p).length) :
    unframe ((frame p).take k) = none := by
  unfold unframe
  unfold frame at hk ⊢
  rw [List.append_assoc] at hk ⊢
  have hc := checksum_length p
  by_cases he : k < (encNat p.length).length
  · rw [List.take_append_of_le_length (Nat.le_of_lt he), decNat_take_encNat _ he]
  · rw [List.take_append, List.take_of_length_le (by omega), decNat_encNat]
    simp only
    split
    · rename_i hy
      have h1 := hy.1
      simp only [List.length_take, List.length_append, hc] at h1 hk
      omega
    · rfl

theorem readFrames_none {b : Bytes} (h : unframe b = none) : readFrames b = ([], b) := by
  rw [readFrames]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rfl

theorem readLog_torn (ps : List Bytes) (p : Bytes) {k : Nat} (hk : k < (frame p).length) :
    readLog (frames ps ++ (frame p).take k) = ps := by
  rw [readLog_append]
  simp [readLog, readFrames_none (unframe_torn p hk)]

/-! ## Records -/


/-- A log record: a change object entered the store (by hash), or a change
landed on main. -/
inductive Record (H : Type) where
  | submit (h : H)
  | land (c : Nat)
  deriving DecidableEq, Repr

def Record.codec {H} (ch : Codec H) : Codec (Record H) where
  enc
    | .submit h => 0 :: ch.enc h
    | .land c => 1 :: encNat c
  dec
    | 0 :: r => (ch.dec r).map fun (h, r) => (.submit h, r)
    | 1 :: r => (decNat r).map fun (c, r) => (.land c, r)
    | _ => none
  dec_enc rc rest := by cases rc <;> simp [ch.dec_enc, decNat_encNat]

/-- Encode records as frames. -/
def writeRecords {H} (ch : Codec H) (rs : List (Record H)) : Bytes :=
  frames (rs.map (Record.codec ch).enc)

/-- Decode a log file: the records of its valid frames, and whether the file
ends cleanly (no torn or corrupt tail). -/
def readRecords {H} (ch : Codec H) (b : Bytes) : Option (List (Record H)) × Bool :=
  let (ps, t) := readFrames b
  (ps.mapM (Record.codec ch).decode, t.isEmpty)

theorem mapM_decode {α} (c : Codec α) (l : List α) : (l.map c.enc).mapM c.decode = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, c.decode_encode, ih]

theorem readRecords_write {H} (ch : Codec H) (rs : List (Record H)) :
    readRecords ch (writeRecords ch rs) = (some rs, true) := by
  unfold readRecords writeRecords
  have := readFrames_append (rs.map (Record.codec ch).enc) []
  rw [List.append_nil, readFrames_nil] at this
  rw [this]
  simp only [List.append_nil]
  rw [mapM_decode]
  rfl

theorem readRecords_append {H} (ch : Codec H) (rs rs' : List (Record H)) :
    readRecords ch (writeRecords ch rs ++ writeRecords ch rs') = (some (rs ++ rs'), true) := by
  have : writeRecords ch rs ++ writeRecords ch rs' = writeRecords ch (rs ++ rs') := by
    simp [writeRecords, frames, List.flatMap_append]
  rw [this, readRecords_write]

end Mochi.Impl
