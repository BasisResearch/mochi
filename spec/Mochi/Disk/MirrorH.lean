import Mochi.Disk.Mirror
import Mochi.Impl.Hash

/-!
# C27-T-D1: checksums on the mirror sync

Each reply also carries the SHA-256 of its suffix and a hash of the server's
whole file up to its committed size (`fileHash`). The client accepts only when
both match what it computes over the bytes it got and the copy they make
(`syncTakeH_some`), so damage after transfer, in the reply or in the copy on
disk, is refused too.

`fileHash` chains SHA-256 over 1 MiB chunks, then hashes the chain value, the
partial last chunk and the length. Whole chunks never change in a file that
only grows, so each side keeps the chain value at its last whole chunk
(`HState`) and resumes from there (`resume_eq`): a sync hashes only the new
bytes and at most one partial chunk.
-/

namespace Mochi.Disk

open Mochi.Impl

/-- Chunk size. -/
def CH : Nat := 1 <<< 20

def sha (b : ByteArray) : ByteArray := Hash.Sha256.sha256 b |>.toByteArray

/-- Chunk `i` of `b`. -/
def blk (b : ByteArray) (i : Nat) : ByteArray := b.extract (CH * i) (CH * (i + 1))

/-- The chain over a list of chunks. -/
def chainL (c : ByteArray) (xs : List ByteArray) : ByteArray := xs.foldl (fun c x => sha (c ++ x)) c

/-- Chunks `lo .. hi-1` of `b`. -/
def chunks (b : ByteArray) (lo hi : Nat) : List ByteArray := (List.range' lo (hi - lo)).map (blk b)

def zero32 : ByteArray := (List.replicate 32 (0 : UInt8)).toByteArray

/-- **The whole-file hash.** -/
def fileHash (b : ByteArray) : ByteArray :=
  let m := b.size / CH
  sha (chainL zero32 (chunks b 0 m) ++ b.extract (CH * m) b.size ++ (u64s b.size).toByteArray)

/-- What a side keeps: `k` whole chunks hashed, chain value `c`. -/
structure HState where
  k : Nat
  c : ByteArray

/-- Correct for a file: `c` is the chain of its first `k` chunks, which it holds. -/
def HState.Ok (h : HState) (b : ByteArray) : Prop := CH * h.k ≤ b.size ∧ h.c = chainL zero32 (chunks b 0 h.k)

/-- Chunk `i` of the file, read from `rest`, the file's bytes from chunk `k` on. -/
def blkR (rest : ByteArray) (k i : Nat) : ByteArray := rest.extract (CH * i - CH * k) (CH * (i + 1) - CH * k)

/-- **Resume**: the file hash and the new state, from a state and the bytes from
its chunk `k` to the end of the file (`total` bytes in all). -/
def resume (h : HState) (rest : ByteArray) : ByteArray × HState :=
  let total := CH * h.k + rest.size
  let m := total / CH
  let c := chainL h.c ((List.range' h.k (m - h.k)).map (blkR rest h.k))
  (sha (c ++ rest.extract (CH * m - CH * h.k) rest.size ++ (u64s total).toByteArray), ⟨m, c⟩)

theorem eqBA {a b : ByteArray} (h : a.toList = b.toList) : a = b :=
  Mochi.Impl.Fast.ByteArray.eq_iff_toList.2 h

theorem chainL_append (c : ByteArray) (xs ys : List ByteArray) :
    chainL c (xs ++ ys) = chainL (chainL c xs) ys := by
  unfold chainL; rw [List.foldl_append]

theorem chunks_split (b : ByteArray) {k m : Nat} (hk : k ≤ m) :
    chunks b 0 m = chunks b 0 k ++ chunks b k m := by
  unfold chunks
  rw [← List.map_append]; congr 1
  rw [show m - 0 = k + (m - k) by omega, ← List.range'_append]; simp

theorem blkR_eq {b rest : ByteArray} {k i : Nat} (hr : rest.toList = b.toList.drop (CH * k)) (hi : k ≤ i) :
    blkR rest k i = blk b i := by
  apply eqBA
  unfold blkR blk
  rw [BA.toList_extract, BA.toList_extract, hr, List.drop_drop]
  have h1 : CH * k ≤ CH * i := Nat.mul_le_mul_left _ hi
  have h3 : CH * (i + 1) = CH * i + CH := Nat.mul_succ CH i
  rw [show CH * k + (CH * i - CH * k) = CH * i by omega, show CH * (i + 1) - CH * k - (CH * i - CH * k) = CH * (i + 1) - CH * i by omega]

/-- **Resuming gives the whole-file hash**, and a state correct for the file. -/
theorem resume_eq {b rest : ByteArray} {h : HState} (ho : h.Ok b) (hr : rest.toList = b.toList.drop (CH * h.k)) :
    (resume h rest).1 = fileHash b ∧ (resume h rest).2.Ok b := by
  have hsz : rest.size = b.size - CH * h.k := by
    have := congrArg List.length hr; simp at this; omega
  have htot : CH * h.k + rest.size = b.size := by have := ho.1; omega
  have hkm : h.k ≤ b.size / CH := by
    have := ho.1; unfold CH at *; exact (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; exact this)
  have hch : chainL h.c ((List.range' h.k (b.size / CH - h.k)).map (blkR rest h.k)) =
      chainL zero32 (chunks b 0 (b.size / CH)) := by
    rw [chunks_split b hkm, chainL_append, ← ho.2]
    unfold chunks
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'] at hi
    exact blkR_eq hr (by omega)
  have hmle : CH * (b.size / CH) ≤ b.size := Nat.mul_div_le b.size CH
  have hext : rest.extract (CH * (b.size / CH) - CH * h.k) rest.size = b.extract (CH * (b.size / CH)) b.size := by
    apply eqBA
    rw [BA.toList_extract, BA.toList_extract, hr, List.drop_drop]
    have : CH * h.k ≤ CH * (b.size / CH) := Nat.mul_le_mul_left _ hkm
    rw [show CH * h.k + (CH * (b.size / CH) - CH * h.k) = CH * (b.size / CH) by omega, hsz,
      show b.size - CH * h.k - (CH * (b.size / CH) - CH * h.k) = b.size - CH * (b.size / CH) by omega]
  unfold resume fileHash
  simp only [htot]
  refine ⟨?_, hmle, ?_⟩
  · rw [hch, hext]
  · simp only; rw [hch]

/-! ## The reply with hashes -/

/-- **The server's reply**: header, tail, SHA-256 of the suffix, the file hash, suffix. -/
def syncReplyH (srv : ByteArray) (n : Nat) : ByteArray :=
  (u64s srv.size ++ u64s n).toByteArray ++ tailOf srv n ++ sha (srv.extract n srv.size) ++ fileHash srv ++
    srv.extract n srv.size

/-- **The client's check**: `n`, the tail `tl` and the state `h` of its copy, and
its copy's bytes from chunk `h.k` on (`own`). `some (suffix, new state)` only
when the header, tail, suffix hash and the resumed file hash all agree. -/
def syncTakeH (n : Nat) (tl : ByteArray) (h : HState) (own : ByteArray) (r : ByteArray) :
    Option (ByteArray × HState) :=
  let total := rdU64 r 0
  let t := tl.size
  if 16 ≤ r.size ∧ rdU64 r 8 = n ∧ n ≤ total ∧ (r.extract 16 (16 + t)).toList = tl.toList ∧
      r.size = 16 + t + 64 + (total - n) then
    let s := r.extract (16 + t + 64) r.size
    let (fh, h') := resume h (own ++ s)
    if (sha s).toList = (r.extract (16 + t) (16 + t + 32)).toList ∧
        fh.toList = (r.extract (16 + t + 32) (16 + t + 64)).toList then some (s, h') else none
  else none

/-- **Accepted only when the hashes match**: the suffix's SHA-256 is the one the
reply carries, and the copy it makes has the reply's file hash (for a state
correct for the copy). -/
theorem syncTakeH_some {n : Nat} {tl r s own loc : ByteArray} {h h' : HState}
    (ho : h.Ok loc) (hown : own.toList = loc.toList.drop (CH * h.k))
    (hs : syncTakeH n tl h own r = some (s, h')) :
    (sha s).toList = (r.extract (16 + tl.size) (16 + tl.size + 32)).toList ∧
    (fileHash (loc ++ s)).toList = (r.extract (16 + tl.size + 32) (16 + tl.size + 64)).toList ∧
    h'.Ok (loc ++ s) := by
  unfold syncTakeH at hs
  simp only at hs
  split at hs
  · rename_i hc
    split at hs
    · rename_i hh
      cases hs
      have ho' : h.Ok (loc ++ r.extract (16 + tl.size + 64) r.size) :=
        ⟨by have := ho.1; simp [ByteArray.size_append]; omega, by
          rw [ho.2]; unfold chunks; congr 1; apply List.map_congr_left; intro i hi
          rw [List.mem_range'] at hi
          apply eqBA; unfold blk; rw [BA.toList_extract, BA.toList_extract, BA.toList_append, List.drop_append_of_le_length]
          · rw [List.take_append_of_le_length]
            simp only [BA.length_toList, List.length_drop]
            have := ho.1
            have : CH * (i + 1) ≤ CH * h.k := Nat.mul_le_mul_left _ (by omega)
            omega
          · have := ho.1; have : CH * i ≤ CH * h.k := Nat.mul_le_mul_left _ (by omega); simp; omega⟩
      have hr2 : (own ++ r.extract (16 + tl.size + 64) r.size).toList =
          (loc ++ r.extract (16 + tl.size + 64) r.size).toList.drop (CH * h.k) := by
        rw [BA.toList_append, BA.toList_append, hown, List.drop_append_of_le_length (by have := ho.1; simp; omega)]
      have hres := resume_eq ho' hr2
      refine ⟨hh.1, ?_, ?_⟩
      · rw [← hres.1]; exact hh.2
      · exact hres.2
    · cases hs
  · cases hs

theorem sha_size (b : ByteArray) : (sha b).size = 32 := by
  unfold sha; exact (Hash.Sha256.sha256 b).size_eq

theorem syncReplyH_toList (srv : ByteArray) (n : Nat) :
    (syncReplyH srv n).toList = u64s srv.size ++ u64s n ++ (tailOf srv n).toList ++
      ((sha (srv.extract n srv.size)).toList ++ (fileHash srv).toList) ++ srv.toList.drop n := by
  unfold syncReplyH
  simp only [BA.toList_append, BA.toList_toByteArray, BA.toList_extract]
  rw [List.take_of_length_le (l := srv.toList.drop n) (by simp)]
  simp [List.append_assoc]

theorem ext_mid {r : ByteArray} {P Q R : List UInt8} (h : r.toList = P ++ Q ++ R) :
    (r.extract P.length (P.length + Q.length)).toList = Q := by
  rw [BA.toList_extract, h, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]

theorem ext_end {r : ByteArray} {P Q : List UInt8} (h : r.toList = P ++ Q) :
    (r.extract P.length r.size).toList = Q := by
  rw [BA.toList_extract, h, List.drop_left, List.take_of_length_le]
  rw [← BA.length_toList, h]; simp

/-- **An honest reply over an intact copy is accepted**, and the copy plus the
suffix is the server's file. -/
theorem syncH_ok {srv loc own : ByteArray} {n : Nat} {h : HState} (hn : n ≤ srv.size) (hb : srv.size < 256 ^ 8)
    (hloc : loc.toList = srv.toList.take n) (ho : h.Ok loc) (hown : own.toList = loc.toList.drop (CH * h.k)) :
    ∃ s h', syncTakeH n (tailOf loc n) h own (syncReplyH srv n) = some (s, h') ∧ (loc ++ s).toList = srv.toList := by
  have hls : loc.size = n := by
    have := congrArg List.length hloc
    simp only [BA.length_toList, List.length_take] at this; omega
  have htl : (tailOf loc n).toList = (tailOf srv n).toList := by
    unfold tailOf
    rw [BA.toList_extract, BA.toList_extract, hloc, List.drop_take, List.take_take]
    congr 1; omega
  have hts : (tailOf loc n).size = (tailOf srv n).size := by
    rw [← BA.length_toList, ← BA.length_toList, htl]
  have hr := syncReplyH_toList srv n
  have hss := sha_size (srv.extract n srv.size)
  have hfs : (fileHash srv).size = 32 := by unfold fileHash; exact sha_size _
  have hnb : n < 256 ^ 8 := by omega
  -- names for the pieces
  generalize hA : u64s srv.size ++ u64s n = A at hr
  have hAl : A.length = 16 := by rw [← hA]; simp [u64s_length]
  generalize hT : (tailOf srv n).toList = T at hr
  have hTl : T.length = (tailOf loc n).size := by rw [← hT, hts]; simp
  generalize hS : (sha (srv.extract n srv.size)).toList = S at hr
  have hSl : S.length = 32 := by rw [← hS]; simp [hss]
  generalize hF : (fileHash srv).toList = F at hr
  have hFl : F.length = 32 := by rw [← hF]; simp [hfs]
  generalize hD : srv.toList.drop n = D at hr
  have hDl : D.length = srv.size - n := by rw [← hD]; simp
  have h0 : rdU64 (syncReplyH srv n) 0 = srv.size := by
    have := rdU64_of (pre := []) (post := u64s n ++ T ++ (S ++ F) ++ D) (v := srv.size)
      (by rw [hr, ← hA]; simp [List.append_assoc])
    simpa [Nat.mod_eq_of_lt hb] using this
  have h8 : rdU64 (syncReplyH srv n) 8 = n := by
    have := rdU64_of (pre := u64s srv.size) (post := T ++ (S ++ F) ++ D) (v := n)
      (by rw [hr, ← hA]; simp [List.append_assoc])
    rw [u64s_length, Nat.mod_eq_of_lt hnb] at this; exact this
  have hsz : (syncReplyH srv n).size = 16 + (tailOf loc n).size + 64 + (srv.size - n) := by
    rw [← BA.length_toList, hr]; simp [hAl, hTl, hSl, hFl, hDl]; omega
  have eT : ((syncReplyH srv n).extract 16 (16 + (tailOf loc n).size)).toList = T := by
    have := ext_mid (P := A) (Q := T) (R := S ++ F ++ D) (by rw [hr]; simp [List.append_assoc])
    rwa [hAl, hTl] at this
  have eS : ((syncReplyH srv n).extract (16 + (tailOf loc n).size) (16 + (tailOf loc n).size + 32)).toList = S := by
    have := ext_mid (P := A ++ T) (Q := S) (R := F ++ D) (by rw [hr]; simp [List.append_assoc])
    rwa [List.length_append, hAl, hTl, hSl] at this
  have eF : ((syncReplyH srv n).extract (16 + (tailOf loc n).size + 32) (16 + (tailOf loc n).size + 64)).toList = F := by
    have := ext_mid (P := A ++ T ++ S) (Q := F) (R := D) (by rw [hr]; simp [List.append_assoc])
    rwa [List.length_append, List.length_append, hAl, hTl, hSl, hFl, Nat.add_assoc _ 32 32] at this
  have eD : ((syncReplyH srv n).extract (16 + (tailOf loc n).size + 64) (syncReplyH srv n).size).toList = D := by
    have := ext_end (P := A ++ T ++ S ++ F) (Q := D) (by rw [hr]; simp [List.append_assoc])
    rwa [List.length_append, List.length_append, List.length_append, hAl, hTl, hSl, hFl,
      show 16 + (tailOf loc n).size + 32 + 32 = 16 + (tailOf loc n).size + 64 by omega] at this
  generalize hs : (syncReplyH srv n).extract (16 + (tailOf loc n).size + 64) (syncReplyH srv n).size = s at eD
  have hfull : (loc ++ s).toList = srv.toList := by
    rw [BA.toList_append, eD, hloc, ← hD, List.take_append_drop]
  -- the resumed hash over the copy plus the suffix is the server's file hash
  have ho' : h.Ok srv := by
    refine ⟨by have := ho.1; omega, ?_⟩
    rw [ho.2]; unfold chunks
    refine congrArg (chainL zero32) (List.map_congr_left fun i hi => ?_)
    rw [List.mem_range'] at hi
    have hle : CH * (i + 1) ≤ CH * h.k := Nat.mul_le_mul_left _ (by omega)
    have h1 := ho.1
    apply eqBA; unfold blk; rw [BA.toList_extract, BA.toList_extract, hloc, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega)]
  have hr2 : (own ++ s).toList = srv.toList.drop (CH * h.k) := by
    rw [← hfull, BA.toList_append, BA.toList_append, hown, List.drop_append_of_le_length (by have := ho.1; simp; omega)]
  have hres := resume_eq ho' hr2
  refine ⟨s, (resume h (own ++ s)).2, ?_, hfull⟩
  unfold syncTakeH
  simp only
  rw [if_pos ⟨by omega, h8, by rw [h0]; exact hn, by rw [eT, htl, hT], by rw [hsz, h0]⟩]
  rw [hs]
  have hsx : s = srv.extract n srv.size :=
    eqBA (by rw [eD, ← hD, BA.toList_extract, List.take_of_length_le (by simp)])
  have c1 : (sha s).toList = ((syncReplyH srv n).extract (16 + (tailOf loc n).size)
      (16 + (tailOf loc n).size + 32)).toList := by rw [eS, ← hS, hsx]
  have c2 : (resume h (own ++ s)).1.toList = ((syncReplyH srv n).extract (16 + (tailOf loc n).size + 32)
      (16 + (tailOf loc n).size + 64)).toList := by rw [eF, ← hF, hres.1]
  generalize resume h (own ++ s) = q at c2 ⊢
  obtain ⟨fh, h'⟩ := q
  simp only at c2 ⊢
  rw [if_pos ⟨c1, c2⟩]

/-! ## The server's side, through the mapping, with a kept state -/

/-- The reply read through the mapping up to `lim`, resuming the server's kept
hash state `st` (correct for the file's first `lim` bytes); also the new state. -/
def syncReplyHM (m : Mmap) (lim n : Nat) (st : HState) : ByteArray × HState :=
  let (fh, st') := resume st (m.slice (CH * st.k) (lim - CH * st.k))
  let suf := m.slice n (lim - n)
  ((u64s lim ++ u64s n).toByteArray ++ m.slice (n - tailN) (n - (n - tailN)) ++ sha suf ++ fh ++ suf, st')

theorem syncReplyHM_eq {m : Mmap} {lim n : Nat} {st : HState} (hl : lim ≤ m.model.size) (hn : n ≤ lim)
    (ho : st.Ok (m.model.extract 0 lim)) :
    (syncReplyHM m lim n st).1 = syncReplyH (m.model.extract 0 lim) n ∧
    (syncReplyHM m lim n st).2.Ok (m.model.extract 0 lim) := by
  have hs : (m.model.extract 0 lim).size = lim := by simp [ByteArray.size_extract]; omega
  have hk := ho.1
  rw [hs] at hk
  have hr : (m.slice (CH * st.k) (lim - CH * st.k)).toList = (m.model.extract 0 lim).toList.drop (CH * st.k) := by
    unfold Mmap.slice
    rw [BA.toList_extract, BA.toList_extract, List.drop_take]
    congr 1; omega
  have hres := resume_eq ho hr
  have hsuf : m.slice n (lim - n) = (m.model.extract 0 lim).extract n (m.model.extract 0 lim).size := by
    apply eqBA; unfold Mmap.slice
    rw [BA.toList_extract, BA.toList_extract, BA.toList_extract, hs, List.drop_take, List.take_take]
    congr 1; omega
  have htl : m.slice (n - tailN) (n - (n - tailN)) = tailOf (m.model.extract 0 lim) n := by
    apply eqBA; unfold Mmap.slice tailOf
    rw [BA.toList_extract, BA.toList_extract, BA.toList_extract, List.drop_take, List.take_take]
    congr 1; omega
  unfold syncReplyHM
  generalize hq : resume st (m.slice (CH * st.k) (lim - CH * st.k)) = q at hres
  obtain ⟨fh, st'⟩ := q
  simp only at hres ⊢
  refine ⟨?_, hres.2⟩
  unfold syncReplyH
  rw [hsuf, htl, hres.1]; simp only [hs]

end Mochi.Disk
