import Mochi.Remote.PullB
import Mochi.Remote.RespB
import Mochi.Foot.After
import Mochi.Crash.WalArray

/-!
Full-history pull with bounded request size and array-only validation.
The short request carries the objects length and hash. The answer carries
its full log, so the client can check the *exact* log prefix locally before
applying the old suffix. No log-hash injectivity assumption is introduced.
`exchange_eq` is the old `pullReply`, including its refusal on divergence.
`apply_eq` preserves `pullApply`'s frames, load errors, batch and messages.
-/
namespace Mochi.Remote.PullClientB
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Crash.ArrayWal

abbrev notPrefix : String :=
  "the local store has changes the remote does not (it is not a prefix of the remote's); clone again\n"

/-- The bounded request uses the existing pull codec with an empty log. -/
def request (o : ByteArray) : ByteArray :=
  (encodeReq (.pull o.size (objHashB o) [])).toByteArray

/-- The existing empty-log request returns the full log for exact client-side prefix checking. -/
def answer (n : Nat) (h : Bytes) (co cl : ByteArray) : PullB.Answer :=
  if decide (n ≤ co.size) && objHashB (PullB.takeBytes co n) == h then
    .store (PullB.suffix co n) cl
  else .fail notPrefix

/-- Do the old log-prefix check before exposing a suffix to the old client. -/
def finish (ll : ByteArray) : RespB → RespB
  | .store so sl =>
    if decide (ll.size ≤ sl.size) && eqB ll (PullB.takeBytes sl ll.size) then
      .store so (PullB.suffix sl ll.size)
    else .fail notPrefix
  | r => r

def toRespB : PullB.Answer → RespB
  | .store o l => .store o l
  | .fail m => .fail m

theorem prefix_eq (ll sl : ByteArray) :
    (decide (ll.size ≤ sl.size) && eqB ll (PullB.takeBytes sl ll.size)) =
      ll.toList.isPrefixOf sl.toList := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, eqB_iff, PullB.takeBytes_eq, ← BA.length_toList]
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := congrArg List.length h
    simp only [List.length_take, BA.length_toList] at this
    simp only [BA.length_toList]
    omega

/-- The complete new exchange is *exactly* the old pull reply, unconditionally. -/
theorem exchange_eq (n : Nat) (h : Bytes) (ll co cl : ByteArray) :
    (finish ll (toRespB (answer n h co cl))).toResp =
      pullReply n h ll.toList co.toList cl.toList := by
  by_cases hc : (decide (n ≤ co.size) && objHashB (PullB.takeBytes co n) == h) = true <;>
    by_cases hp : ll.toList.isPrefixOf cl.toList = true <;>
    simp only [objHashB_eq, PullB.takeBytes_eq] at hc <;>
    simp [answer, objHashB_eq, PullB.takeBytes_eq, hc, toRespB, finish, prefix_eq, hp,
      RespB.toResp, pullReply, PullB.suffix_eq, BA.length_toList]

/-- The existing server answers this short request without any protocol change. -/
theorem answer_eq_empty (n : Nat) (h : Bytes) (co cl : ByteArray) :
    (toRespB (answer n h co cl)).toResp = pullReply n h [] co.toList cl.toList := by
  by_cases hc : (decide (n ≤ co.size) && objHashB (PullB.takeBytes co n) == h) = true <;>
    simp only [objHashB_eq, PullB.takeBytes_eq] at hc <;>
    simp [answer, toRespB, RespB.toResp, pullReply, objHashB_eq, PullB.takeBytes_eq,
      PullB.suffix_eq, BA.length_toList, hc]

/-- Only load success/errors matter here; `bootScan_sim` proves their equality. -/
def checkLoad (o l : ByteArray) : Except String Unit := (Mochi.Foot.bootScan o l).map fun _ => ()

theorem checkLoad_eq (o l : ByteArray) :
    checkLoad o l = (FState.load o.toList l.toList).map (fun _ => ()) := by
  have h := Mochi.Foot.bootScan_sim o l
  rw [loadB_eq] at h
  unfold checkLoad
  cases hs : Mochi.Foot.bootScan o l <;> cases hl : FState.load o.toList l.toList <;>
    simp only [hs, hl, Mochi.Foot.SimE] at h
  all_goals first | contradiction | (cases h; rfl) | rfl

/-- Empty-sided concatenations share the input array, preserving the same bytes. -/
def appendShared (a b : ByteArray) : ByteArray :=
  if a.isEmpty then b else if b.isEmpty then a else a ++ b

theorem appendShared_eq (a b : ByteArray) : appendShared a b = a ++ b := by
  apply BA.toList_inj
  simp only [appendShared, BA.toList_append]
  split
  · rename_i h
    have he : a.toList = [] := by
      have : a.size = 0 := by simpa [ByteArray.isEmpty] using h
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    simp [he]
  · split
    · rename_i h
      have he : b.toList = [] := by
        have : b.size = 0 := by simpa [ByteArray.isEmpty] using h
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      simp [he]
    · exact BA.toList_append a b

/-- The old client check, retaining frame bytes as arrays and no loaded state. -/
def apply (lo ll : ByteArray) : RespB → Option BatchB × List Action
  | .store so sl =>
    if so.isEmpty && sl.isEmpty then (none, [say "already up to date\n"])
    else if h : validStream so && validStream sl then
      match checkLoad (appendShared lo so) (appendShared ll sl) with
      | .ok _ =>
        let rs := (readFramesB sl 0).1
        have ok : validStream so = true ∧ validStream sl = true := by
          simpa only [Bool.and_eq_true] using h
        (some ⟨so, sl, (validB_iff so).mp (by simpa only [validStream_eq] using ok.1),
          (validB_iff sl).mp (by simpa only [validStream_eq] using ok.2)⟩,
          [say s!"pulled {rs.length} records\n"])
      | .error e => (none, [.err s!"refusing the remote's store: {e}\n", .exit exitFailed])
    else (none, [.err "refusing the remote's store: torn frames\n", .exit exitFailed])
  | .fail m => (none, [.err m, .exit exitFailed])
  | .acts _ => (none, [.err "unexpected reply from the remote\n", .exit exitFailed])

def erase (p : Option BatchB × List Action) : Option Mochi.Crash.Batch × List Action :=
  (p.1.map BatchB.toBatch, p.2)

theorem isEmpty_eq (b : ByteArray) : b.isEmpty = b.toList.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp [ByteArray.isEmpty, List.isEmpty_iff, ← List.length_eq_zero_iff, BA.length_toList]

/-- Every accepted batch and every rejection/message is the existing `pullApply`. -/
theorem apply_eq (lo ll : ByteArray) (r : RespB) :
    erase (apply lo ll r) = pullApply lo.toList ll.toList r.toResp := by
  cases r with
  | store so sl =>
    simp only [apply, pullApply, RespB.toResp, isEmpty_eq]
    split
    · rfl
    · simp only [Bool.and_eq_true, validStream_eq, validB_iff]
      split
      · rw [appendShared_eq, appendShared_eq, checkLoad_eq, BA.toList_append, BA.toList_append]
        cases FState.load (lo.toList ++ so.toList) (ll.toList ++ sl.toList) <;>
          simp [Except.map, erase, BatchB.toBatch, readLog, readFrames_eq, ← List.length_map (f := ByteArray.toList)]
      · rfl
  | fail m => rfl
  | acts ms => rfl

end Mochi.Remote.PullClientB

namespace Mochi.Remote.PullClientB
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Crash.ArrayWal

/-- Check upgrades using the reply already decoded by the caller. Large store
replies need only one decode rather than allocating their payload a second time. -/
def upgradeDecoded (arr : ByteArray) (r : Option RespB) : Bool :=
  if h : 0 < arr.size then
    if arr[0] = version then
      match r with
      | some (.fail m) => isUpgradeMsg version.toNat m
      | _ => false
    else decide (version < arr[0])
  else false

theorem upgradeDecoded_eq (arr : ByteArray) :
    upgradeDecoded arr (decodeRespB arr) = upgradeNeededB arr := rfl

/-- Keep the unchanged-store guard even though the shell holds the lock. -/
def make (co cl : ByteArray) (r : RespB) (co' cl' : ByteArray) :
    Option BatchB × List Action :=
  if eqB co' co && eqB cl' cl then apply co cl r
  else (none, [.err "the local store changed during the pull; nothing was changed\n", .exit exitFailed])

theorem make_eq (co cl co' cl' : ByteArray) (r : RespB) :
    erase (make co cl r co' cl') = pullMake co.toList cl.toList r.toResp co'.toList cl'.toList := by
  simp only [make, pullMake, Bool.and_eq_true, eqB_iff]
  split
  · exact apply_eq co cl r
  · rfl

/-- Finish the unchanged-store check before validation, returning only lengths.
The shell can release its second read before the combined-store scan. -/
def checkedStore (co cl co' cl' : ByteArray) : Except (List Action) (Nat × Nat) :=
  if eqB co' co && eqB cl' cl then .ok (co'.size, cl'.size)
  else .error [.err "the local store changed during the pull; nothing was changed\n", .exit exitFailed]

def makeChecked (co cl : ByteArray) (r : RespB) (co' cl' : ByteArray) :
    Option BatchB × List Action :=
  match checkedStore co cl co' cl' with
  | .ok _ => apply co cl r
  | .error msgs => (none, msgs)

/-- Splitting the guard and validation preserves the complete old check. -/
theorem makeChecked_eq (co cl co' cl' : ByteArray) (r : RespB) :
    erase (makeChecked co cl r co' cl') = pullMake co.toList cl.toList r.toResp co'.toList cl'.toList := by
  rw [← make_eq]
  by_cases h : (eqB co' co && eqB cl' cl) = true <;>
    simp [makeChecked, checkedStore, make, h]

theorem checkedStore_sizes {co cl co' cl' : ByteArray} {n m : Nat}
    (h : checkedStore co cl co' cl' = .ok (n, m)) : n = co'.size ∧ m = cl'.size := by
  unfold checkedStore at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The new transport and validation together produce the original checked batch. -/
theorem exchange_apply_eq (lo ll co cl : ByteArray) :
    erase (apply lo ll (finish ll (toRespB (answer lo.size (objHashB lo) co cl)))) =
      pullApply lo.toList ll.toList (pullReply lo.size (objHashB lo) ll.toList co.toList cl.toList) := by
  rw [apply_eq, exchange_eq]

theorem request_eq (o : ByteArray) : request o =
    (encodeReq (.pull o.toList.length (objHash o.toList) [])).toByteArray := by
  simp only [request, BA.length_toList, objHashB_eq]

#print axioms exchange_eq
#print axioms checkLoad_eq
#print axioms apply_eq
#print axioms make_eq
#print axioms makeChecked_eq
#print axioms exchange_apply_eq
end Mochi.Remote.PullClientB
