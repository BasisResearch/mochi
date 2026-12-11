import Mochi.Disk.IxFmt
import Mochi.Disk.Mmap

/-!
# C27-T-D1: a workspace's local mapped copy of the store, synced incrementally

The store's files (`.mochi/objects`, `.mochi/log`) only grow, so a local copy
is a prefix of the server's, and syncing it means fetching the bytes after its
end. The client sends its size `n` and keeps its last `tailN` bytes; the server
replies with its size, `n`, its own bytes `[n - tailN, n)` and its bytes from
`n` on. The client takes the suffix only when the reply is for its `n`, the
server's file is at least that long and the tails agree (a copy that is not a
prefix any more, e.g. a store restored from elsewhere, is then fetched whole).

* `syncReply srv n`: the server's reply (`syncReply_toList`: its bytes).
* `syncTake n tl r`: the client's check, `some` suffix or `none`.
* `sync_ok`: for a copy that is `srv`'s first `n` bytes, the check passes and
  the copy followed by the suffix is exactly `srv`.
* `sync_grow`: whatever reply passes the check, the copy only grows: what it
  held stays its first `n` bytes.

The tables over the copy are then extended per sync by the M7/M8 writers
(`ixWith_extend`, `nextBase_getD`), so every proved read over the copy is the
read over the server's files at the time of the reply.
-/

namespace Mochi.Disk

open Mochi.Impl

/-- How many bytes before the copy's end are compared. -/
def tailN : Nat := 64

/-- The `tailN` bytes before `n` (fewer near the start). -/
def tailOf (b : ByteArray) (n : Nat) : ByteArray := b.extract (n - tailN) n

/-- **The server's reply** to a copy of size `n` (`n` at most its size). -/
def syncReply (srv : ByteArray) (n : Nat) : ByteArray :=
  (u64s srv.size ++ u64s n).toByteArray ++ tailOf srv n ++ srv.extract n srv.size

/-- **The client's check**: the suffix to append, or `none` (fetch whole). -/
def syncTake (n : Nat) (tl : ByteArray) (r : ByteArray) : Option ByteArray :=
  let total := rdU64 r 0
  if 16 ≤ r.size ∧ rdU64 r 8 = n ∧ n ≤ total ∧ (r.extract 16 (16 + tl.size)).toList = tl.toList ∧
      r.size = 16 + tl.size + (total - n) then
    some (r.extract (16 + tl.size) r.size)
  else none

theorem syncReply_toList (srv : ByteArray) (n : Nat) :
    (syncReply srv n).toList = u64s srv.size ++ u64s n ++ (tailOf srv n).toList ++ (srv.toList.drop n) := by
  unfold syncReply
  simp only [BA.toList_append, BA.toList_toByteArray, BA.toList_extract]
  rw [List.take_of_length_le (by simp)]

theorem tailOf_size {b : ByteArray} {n : Nat} (hn : n ≤ b.size) : (tailOf b n).size = n - (n - tailN) := by
  unfold tailOf; simp [ByteArray.size_extract]; omega

/-- **Sync is exact**: a copy that is the server's first `n` bytes, with its own
tail, passes the check, and the copy followed by the suffix is the server's file. -/
theorem sync_ok {srv loc : ByteArray} {n : Nat} (hn : n ≤ srv.size) (hb : srv.size < 256 ^ 8)
    (hloc : loc.toList = srv.toList.take n) :
    ∃ s, syncTake n (tailOf loc n) (syncReply srv n) = some s ∧ (loc ++ s).toList = srv.toList := by
  have hls : loc.size = n := by
    have := congrArg List.length hloc
    simp only [BA.length_toList, List.length_take] at this; omega
  have htl : (tailOf loc n).toList = (tailOf srv n).toList := by
    unfold tailOf
    rw [BA.toList_extract, BA.toList_extract, hloc, List.drop_take, List.take_take]
    congr 1; omega
  have hts : (tailOf loc n).size = (tailOf srv n).size := by
    rw [← BA.length_toList, ← BA.length_toList, htl]
  have hT := tailOf_size hn
  have hr := syncReply_toList srv n
  have h0 : rdU64 (syncReply srv n) 0 = srv.size := by
    have := rdU64_of (pre := []) (post := u64s n ++ (tailOf srv n).toList ++ srv.toList.drop n) (v := srv.size)
      (by rw [hr]; simp [List.append_assoc])
    simpa [Nat.mod_eq_of_lt hb] using this
  have hnb : n < 256 ^ 8 := by omega
  have h8 : rdU64 (syncReply srv n) 8 = n := by
    have := rdU64_of (pre := u64s srv.size) (post := (tailOf srv n).toList ++ srv.toList.drop n) (v := n)
      (by rw [hr]; simp [List.append_assoc])
    rw [u64s_length, Nat.mod_eq_of_lt hnb] at this; exact this
  have hsz : (syncReply srv n).size = 16 + (tailOf srv n).size + (srv.size - n) := by
    rw [← BA.length_toList, hr]; simp [u64s_length]; omega
  refine ⟨(syncReply srv n).extract (16 + (tailOf loc n).size) (syncReply srv n).size, ?_, ?_⟩
  · unfold syncTake
    simp only
    rw [if_pos]
    refine ⟨by omega, h8, by rw [h0]; exact hn, ?_, by rw [hsz, h0, hts]⟩
    rw [BA.toList_extract, hr, hts, htl]
    have : u64s srv.size ++ u64s n ++ (tailOf srv n).toList ++ srv.toList.drop n =
        (u64s srv.size ++ u64s n) ++ ((tailOf srv n).toList ++ srv.toList.drop n) := by simp [List.append_assoc]
    rw [this, List.drop_left' (by simp [u64s_length]), show 16 + (tailOf srv n).size - 16 = (tailOf srv n).toList.length by simp,
      List.take_left]
  · rw [BA.toList_append, BA.toList_extract, hr, hts, hloc, hsz]
    have : u64s srv.size ++ u64s n ++ (tailOf srv n).toList ++ srv.toList.drop n =
        (u64s srv.size ++ u64s n ++ (tailOf srv n).toList) ++ srv.toList.drop n := rfl
    rw [this, List.drop_left' (by simp [u64s_length]; omega),
      show 16 + (tailOf srv n).size + (srv.size - n) - (16 + (tailOf srv n).size) = srv.size - n by omega,
      List.take_of_length_le (l := List.drop n srv.toList) (by simp), List.take_append_drop]

/-- **The copy only grows**: whatever passes the check is appended. -/
theorem sync_grow {loc tl r s : ByteArray} {n : Nat} (h : syncTake n tl r = some s) :
    (loc ++ s).toList.take loc.size = loc.toList := by
  rw [BA.toList_append, List.take_left' (by simp)]

/-- And a passing reply's suffix has exactly the length the server announced. -/
theorem sync_size {tl r s : ByteArray} {n : Nat} (h : syncTake n tl r = some s) :
    s.size = rdU64 r 0 - n := by
  unfold syncTake at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    simp [ByteArray.size_extract]; omega
  · cases h

/-! ## The server's side, through the mapping

The daemon answers from a mapping of the file, up to `lim`: the size of the
file at its last committed (fsynced) landing, so a copy never holds bytes that
recovery could cut. -/

/-- The reply, read through the mapping: two slices copied out. -/
def syncReplyM (m : Mmap) (lim n : Nat) : ByteArray :=
  (u64s lim ++ u64s n).toByteArray ++ m.slice (n - tailN) (n - (n - tailN)) ++ m.slice n (lim - n)

theorem syncReplyM_eq {m : Mmap} {lim n : Nat} (hl : lim ≤ m.model.size) (hn : n ≤ lim) :
    syncReplyM m lim n = syncReply (m.model.extract 0 lim) n := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  unfold syncReplyM syncReply tailOf Mmap.slice
  have hs : (m.model.extract 0 lim).size = lim := by simp [ByteArray.size_extract]; omega
  simp only [BA.toList_append, BA.toList_toByteArray, BA.toList_extract, hs]
  simp only [List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take]
  congr 2
  · congr 1; omega
  · congr 1; omega

/-- The route: `GET /api/mirror?file=objects&from=N` (or `file=log`). -/
def mirrorParse (target : String) : Option (String × Nat) :=
  match target.splitOn "?" with
  | ["/api/mirror", q] =>
    let kv := (q.splitOn "&").filterMap fun p => match p.splitOn "=" with
      | [k, v] => some (k, v)
      | _ => none
    match kv.lookup "file", (kv.lookup "from").bind String.toNat? with
    | some f, some n => if f == "objects" || f == "log" then some (f, n) else none
    | _, _ => none
  | _ => none

#guard mirrorParse "/api/mirror?file=objects&from=12" == some ("objects", 12)
#guard mirrorParse "/api/mirror?from=0&file=log" == some ("log", 0)
#guard mirrorParse "/api/mirror?file=../token&from=0" == none
#guard mirrorParse "/api/mirror?file=log" == none

end Mochi.Disk
