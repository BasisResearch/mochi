import Mochi.Hot.BootFlatOrders
import Mochi.Impl.Fast.Proof.CliIOF

/-! The flags fold does not read the replay log. Accumulate its records in
reverse and install the chronological log once, after the last record. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli

def bootLog (p : Boot) (log : List (Record Cli.Hash)) : Boot :=
  ({p.1 with log := log}, p.2)

theorem headCleanOrders_log (st : FState) (log : List (Record Cli.Hash))
    (memo : FlatOrders) (p : Path) :
    headCleanOrders {st with log := log} memo p = headCleanOrders st memo p := by
  cases p <;> rfl

theorem badKeysOrders_log (st : FState) (log : List (Record Cli.Hash))
    (ps : List Path) (memo : FlatOrders) :
    badKeysOrders {st with log := log} ps memo = badKeysOrders st ps memo := by
  induction ps generalizing memo with
  | nil => rfl
  | cons p ps ih => simp only [badKeysOrders, headCleanOrders_log, ih]

theorem lastRowOrders_log (anc : Bool) (st : FState) (log : List (Record Cli.Hash))
    (X : HotL) (k : Nat) (memo : FlatOrders) :
    lastRowOrders anc {st with log := log} X k memo = lastRowOrders anc st X k memo := by
  unfold lastRowOrders
  simp only [badKeysOrders_log]
  rfl

theorem bootOrderState_log (cache : Std.HashMap Cli.Hash ByteArray) (st : FState)
    (hs : st.SnapsHave) (memo : FlatOrders) (r : Record Cli.Hash)
    (log : List (Record Cli.Hash)) :
    bootOrderState cache {st with log := log} hs memo r =
      (bootOrderState cache st hs memo r).map
        (fun q => ({q.1 with log := log ++ [r]}, q.2)) := by
  cases r with
  | submit hash =>
    simp only [bootOrderState]
    cases ho : cache[hash]?.bind cobjB.decode with
    | none => rfl
    | some o =>
      simp only
      rw [FState.submit_log]
      cases hnext : st.submit o <;> rfl
  | land cid =>
    simp only [bootOrderState]
    rw [FState.landShared_eq cid st hs,
      FState.landShared_eq cid {st with log := log} hs, FState.land_log]
    cases hnext : st.land cid <;> rfl

theorem bootOrderStep_log (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatOrders) (r : Record Cli.Hash)
    (log : List (Record Cli.Hash)) :
    bootOrderStep anc cache (bootLog p log) hs memo r =
      (bootOrderStep anc cache p hs memo r).map
        (fun q => (bootLog q.1 (log ++ [r]), q.2)) := by
  simp only [bootOrderStep, bootLog, bootOrderState_log]
  cases hn : bootOrderState cache p.1 hs memo r with
  | error e => rfl
  | ok result =>
    obtain ⟨st, saved⟩ := result
    cases r <;> simp only [Except.map, bind, Except.bind, pure, Except.pure,
      lastRowOrders_log] <;> rfl

theorem bootLog_twice (p : Boot) (a b : List (Record Cli.Hash)) :
    bootLog (bootLog p a) b = bootLog p b := rfl

theorem bootLog_own (p : Boot) : bootLog p p.1.log = p := by
  cases p; rfl

def bootOrdersLinearGo (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatOrders) → memo.OK p.1.env →
        List (Record Cli.Hash) → Except String Boot
  | [], p, _, _, _, rev => .ok (bootLog p rev.reverse)
  | r :: rs, p, hs, memo, hm, rev =>
    match h : bootOrderStep anc cache (bootLog p []) hs memo r with
    | .error e => .error e
    | .ok (q, out) => bootOrdersLinearGo anc cache rs q
        (bootOrderStep_snapsHave anc cache (p := bootLog p []) hs memo r h) out
        (bootOrderStep_ok anc cache (bootLog p []) hs memo hm r h) (r :: rev)

theorem bootOrdersLinearGo_eq (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) (rev : List (Record Cli.Hash)) :
    bootOrdersLinearGo anc cache rs p hs memo hm rev =
      bootOrdersFold anc cache rs (bootLog p rev.reverse) hs memo hm := by
  induction rs generalizing p memo rev with
  | nil => rfl
  | cons r rs ih =>
    have hl := bootOrderStep_log anc cache (bootLog p []) hs memo r rev.reverse
    simp only [bootLog_twice] at hl
    unfold bootOrdersLinearGo
    split
    · next e hn =>
      rw [hn] at hl
      simp only [Except.map] at hl
      simp only [bootOrdersFold]
      split
      · next err hb => rw [hb] at hl; cases hl; rfl
      · next next saved hb => rw [hb] at hl; cases hl
    · next q out hn =>
      rw [hn] at hl
      simp only [Except.map] at hl
      simp only [bootOrdersFold]
      split
      · next err hb => rw [hb] at hl; cases hl
      · next next saved hb =>
        rw [hb] at hl
        cases hl
        simpa only [List.reverse_cons] using ih q _ out _ (r :: rev)

def bootOrdersLinear (anc : Bool) (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave)
    (memo : FlatOrders) (hm : memo.OK p.1.env) : Except String Boot :=
  bootOrdersLinearGo anc cache rs p hs memo hm p.1.log.reverse

@[csimp] theorem bootOrdersFold_eq_linear : @bootOrdersFold = @bootOrdersLinear := by
  funext anc cache rs p hs memo hm
  rcases p with ⟨st, rest⟩
  cases st
  simp only [bootOrdersLinear, bootOrdersLinearGo_eq, List.reverse_reverse]
  rfl

#print axioms bootOrderStep_log
#print axioms bootOrdersLinearGo_eq
#print axioms bootOrdersFold_eq_linear


def loadRowsOrdersB (anc : Bool) (ob lb : ByteArray) :
    Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, endPos) := readFramesB ob 0
  unless endPos == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootOrdersFold anc (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
    {} (FlatOrders.empty_ok _)
  pure (st, rows.toList)

theorem loadRowsOrdersB_shared_eq (ob lb : ByteArray) :
    loadRowsOrdersB false ob lb = loadRowsSharedB ob lb := by
  simp only [loadRowsOrdersB, loadRowsSharedB, bootOrdersFold_shared_eq]
  rfl

theorem loadRowsOrdersB_anc_eq (ob lb : ByteArray) :
    loadRowsOrdersB true ob lb = loadRowsAncB ob lb := by
  have he (os : FObjs) (rs : List (Record Cli.Hash)) :=
    bootOrdersFold_anc_eq (objectHashCache os.objs) rs
      ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os)
      {} (FlatOrders.empty_ok _) {}
  simp only [loadRowsOrdersB, loadRowsAncB, he]
  rfl

def loadRowsOrdersSharedB := loadRowsOrdersB false

def loadRowsOrdersAncB := loadRowsOrdersB true

@[csimp] theorem loadRowsTreeB_eq_orders : @loadRowsTreeB = @loadRowsOrdersSharedB := by
  funext ob lb
  exact (loadRowsTreeB_eq ob lb).trans (loadRowsOrdersB_shared_eq ob lb).symm

@[csimp] theorem loadRowsAncB_eq_orders : @loadRowsAncB = @loadRowsOrdersAncB := by
  funext ob lb
  exact (loadRowsOrdersB_anc_eq ob lb).symm

#print axioms headCleanOrders_eq
#print axioms headCleanOrders_ok
#print axioms badKeysOrders_eq
#print axioms badKeysOrders_ok
#print axioms ordersAfterSubmit_ok
#print axioms lastRowOrders_eq
#print axioms lastRowOrders_ok
#print axioms bootOrderState_eq
#print axioms bootOrderState_eq_own
#print axioms bootOrderState_ok
#print axioms lastRowCachedA_value
#print axioms bootOrderStep_state
#print axioms bootOrderStep_ok
#print axioms bootOrderStep_eq
#print axioms bootOrdersFold_shared_eq
#print axioms bootOrdersFold_anc_eq
#print axioms loadRowsOrdersB_shared_eq
#print axioms loadRowsOrdersB_anc_eq
#print axioms loadRowsTreeB_eq_orders
#print axioms loadRowsAncB_eq_orders
end Mochi.Impl.Agent
