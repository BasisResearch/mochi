import Mochi.Remote.ReplanDelta
import Mochi.Impl.Fast.FrameCheck

/-! Validate canonical frames once in byte arrays, then retain their decoded
bodies. Do not reconstruct a framed List UInt8 solely to compare it. -/
namespace Mochi.Remote.BatchShared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

@[noinline] def prepend (b rest : Bytes) : Bytes :=
  if rest.isEmpty then b else b ++ rest

theorem prepend_eq (b rest : Bytes) : prepend b rest = b ++ rest := by
  cases rest <;> simp [prepend]

def collect (f : String) (acts : List Action) : Bytes :=
  acts.foldr (fun a rest => match a with
    | .append g b => if g = f then prepend b rest else rest
    | _ => rest) []

theorem collect_eq (f : String) (acts : List Action) : collect f acts =
    (acts.filterMap fun a => match a with
      | .append g b => if g = f then some b else none
      | _ => none).flatten := by
  induction acts with
  | nil => rfl
  | cons a acts ih =>
    cases a <;> simp only [collect, List.foldr_cons, List.filterMap_cons,
      List.flatten_cons, List.flatten_nil, prepend_eq] at ih ⊢ <;> try exact ih
    split <;> simp_all only [List.flatten_cons, prepend_eq]

@[noinline] def parse (b : Bytes) : Option (List Bytes) :=
  let arr := b.toByteArray
  let parts := (readFramesB arr 0).1
  if chunksEqual arr (fun p => framesB [p]) 0 parts then
    some (parts.map ByteArray.toList)
  else none

theorem parse_eq (b : Bytes) :
    parse b = if Crash.valid b = b then some (readLog b) else none := by
  have hp : (readFramesB b.toByteArray 0).1.map ByteArray.toList = readLog b := by
    have h := congrArg Prod.fst (readFramesB_eq b.toByteArray 0 (Nat.zero_le _)).1
    simpa only [List.drop_zero, BA.toList_toByteArray, readLog] using h
  have hc : chunksEqual b.toByteArray (fun p => framesB [p]) 0 (readFramesB b.toByteArray 0).1 =
      validB b.toByteArray := (congrFun validB_eq_parts b.toByteArray).symm
  have hv : validB b.toByteArray = true ↔ Crash.valid b = b := by
    simpa only [BA.toList_toByteArray] using validB_iff b.toByteArray
  unfold parse
  simp only [hc, hp]
  split
  · next h => simp only [if_pos (hv.1 h)]
  · next h => simp only [if_neg (fun e => h (hv.2 e))]

def batchOf (acts : List Action) : Option Crash.Batch × List Action :=
  let x := collect objFile acts
  let y := collect logFile acts
  let msgs := acts.filter fun a => match a with | .append .. => false | _ => true
  if x.isEmpty ∧ y.isEmpty then (none, msgs) else
  match parse x, parse y with
  | some xs, some ys => (some ⟨xs,ys⟩,msgs)
  | _, _ => (none,[.err "internal error: an append is not whole frames\n"])

theorem result_eq (x y : Bytes) (msgs : List Action) :
    (if x.isEmpty ∧ y.isEmpty then (none,msgs) else
      match (if Crash.valid x = x then some (readLog x) else none),
          (if Crash.valid y = y then some (readLog y) else none) with
      | some xs, some ys => (some (⟨xs,ys⟩ : Crash.Batch),msgs)
      | _, _ => (none,[.err "internal error: an append is not whole frames\n"])) =
    (if x.isEmpty ∧ y.isEmpty then (none,msgs) else
      if Crash.valid x = x ∧ Crash.valid y = y then (some ⟨readLog x,readLog y⟩,msgs)
      else (none,[.err "internal error: an append is not whole frames\n"])) := by
  by_cases he : x.isEmpty ∧ y.isEmpty
  · simp only [if_pos he]
  · simp only [if_neg he]
    by_cases hx : Crash.valid x = x <;> by_cases hy : Crash.valid y = y <;> simp [hx,hy]

theorem batchOf_eq (acts : List Action) : batchOf acts = Crash.batchOf acts := by
  unfold batchOf Crash.batchOf
  simp only [collect_eq, parse_eq]
  exact result_eq _ _ _

def actsPlan (acts : List Action) : Plan :=
  let (b,msgs) := batchOf acts
  ⟨b,msgs.filter serverSide,.acts (msgs.filter clientSide)⟩

theorem actsPlan_eq (acts : List Action) : actsPlan acts = ReplanMemo.actsPlan acts := by
  simp only [actsPlan, ReplanMemo.actsPlan, batchOf_eq]

def fromActs (r : ReplanDelta.Result (List Action)) : ReplanDelta.Result Plan :=
  (actsPlan r.1,r.2)

theorem fromActs_eq (r : ReplanDelta.Result (List Action)) : fromActs r = ReplanDelta.fromActs r := by
  simp only [fromActs, ReplanDelta.fromActs, actsPlan_eq]

@[csimp] theorem actsPlan_compiler : @ReplanMemo.actsPlan = @actsPlan := by
  funext acts; exact (actsPlan_eq acts).symm

@[csimp] theorem fromActs_compiler : @ReplanDelta.fromActs = @fromActs := by
  funext r; exact (fromActs_eq r).symm

end Mochi.Remote.BatchShared
