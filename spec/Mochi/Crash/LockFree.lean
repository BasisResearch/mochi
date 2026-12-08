import Mochi.Crash.Wal
import Mochi.Impl.Proof.CliIO

/-!
# Reading the store while another process holds its lock

`mochid serve` holds the store lock for its whole life, so a local `mochi`
command on the daemon's store cannot run the store protocol's boot (which may
repair, so it needs the lock). A command that only prints instead reads the
files without the lock, in this order: the log (`l1`), the objects (`o`), the
marker `dirty` (`m`), the log again (`l2`). It uses what it read only if the
marker was absent, the two log reads are equal, and the log has no torn tail;
otherwise it reads again, and after a while gives up with a message.

Why the order makes the read consistent (the writer is `walNext`'s serve loop,
or a boot's recovery; both keep the marker present while the files may be
unclean):

* The objects are read after the log, and a batch's records are appended only
  after its objects are durable, and objects of a batch with records are never
  truncated. So `o` holds the object of every record in `l1`. A torn or extra
  tail of `o` (a batch in flight) is dropped or unused (`valid o`).
* `m` absent after `l1` means no batch whose records `l1` could show in part
  was still in flight: each batch begun before was acknowledged (its records
  whole) or repaired (its records truncated). `l2 = l1` read after `m` rules out
  the repaired case: a truncation would make the log shorter than `l1`, and
  the writer appends only after a new marker.

That argument is about concurrent executions; it is checked by brute force in
`tools/lockfree_check.py`, which interleaves the reader's four reads with
every step of the writer (appends torn at every byte, failed appends and
`fsync`s, repairs, recoveries) and checks that every accepted read is a quiet
state of the store: whole acknowledged batches, with every record's object.
Its variants (no marker read, no second log read, objects read before the
log) each accept a read that is not.

Proved here: an accepted read is a clean store, exactly what the locked boot's
fast path would report for files holding these bytes (`lockFree_clean`). So a
read-only command run on it prints what the locked command prints on such a
store (`runProc`'s `make` is the same function in both cases).
-/

namespace Mochi.Crash

open Mochi.Impl (frames readFrames)
open Mochi.Impl.Cli (readFrames_frames)

/-- A lock-free read of the store: `l1` the log, then `o` the objects, then `m`
the marker read, then `l2` the log again. -/
def lockFree (l1 o : Bytes) (m : Ret) (l2 : Bytes) : Option (Bytes × Bytes) :=
  match m with
  | .enoent => if l1 = l2 ∧ valid l1 = l1 then some (valid o, l1) else none
  | _ => none

theorem valid_valid (c : Bytes) : valid (valid c) = valid c := by
  simp [valid, readFrames_frames]

/-- **A lock-free read is a clean store**: the boot's fast path (no marker, no
torn tail) reports it unchanged. -/
theorem lockFree_clean {l1 o l2 co cl : Bytes} {m : Ret} (h : lockFree l1 o m l2 = some (co, cl)) :
    fastOK (some co) (some cl) .enoent = some (co, cl) := by
  unfold lockFree at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [fastOK, valid_valid, hc.2]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The read is accepted only with the marker absent and the log unchanged. -/
theorem lockFree_quiet {l1 o l2 co cl : Bytes} {m : Ret} (h : lockFree l1 o m l2 = some (co, cl)) :
    m = .enoent ∧ l1 = l2 ∧ cl = l1 ∧ co = valid o := by
  unfold lockFree at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, hc.1, h.2.symm, h.1.symm⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! Brute-force evidence on frames: a torn log, a present marker or a moved log
are refused; a torn objects tail is dropped. -/

#guard lockFree (frames [[1], [2]]) (frames [[7]] ++ [5, 0]) .enoent (frames [[1], [2]]) ==
  some (frames [[7]], frames [[1], [2]])
#guard lockFree (frames [[1]] ++ [3]) [] .enoent (frames [[1]] ++ [3]) == none
#guard lockFree (frames [[1]]) [] (.data []) (frames [[1]]) == none
#guard lockFree (frames [[1]]) [] .enoent (frames [[1], [2]]) == none
#guard lockFree [] [] .enoent [] == some ([], [])

end Mochi.Crash
