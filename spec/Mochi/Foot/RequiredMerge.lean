import Mochi.Foot.ReplyRead
import Mochi.Foot.LandRead
import Mochi.Remote.CheckedMerge
import Mochi.Impl.Agent.Workspaces
import Mochi.Foot.KeyPrefix

/-! Mandatory admission for implicit merges of a pinned Lean tree. The receipt
is the checked driver's complete result, bound to every current head, rather
than the optional head header. The normal planner and all old statements stay
unchanged. The checker/receipt producer belongs to the existing trusted shell.
-/
namespace Mochi.Foot.RequiredMerge
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge.Json

def marker (tops : List Tree.Op) : Bool :=
  (liveFiles tops (lenientTree tops)).any (fun (_,p) => p == ["spec", "pinned"])

def pinnedAt (R : Rd) (fr : List Nat) : Bool :=
  marker (ReplyRd.view R none).tree ||
    fr.any (fun n => marker (ReplyRd.view R (some n)).tree)

def pinned (R : Rd) : Bool := pinnedAt R (frontierRd R)

def pinnedState (st : FState) : Bool :=
  marker (ReplyRd.ofView st.headView).tree ||
    st.frontier.any (fun n => marker (ReplyRd.ofView (st.changeView n)).tree)

theorem pinned_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) :
    pinned R = pinnedState st := by
  simp only [pinned, pinnedAt, pinnedState, frontierRd_eq h, ReplyRd.view_eq h I]

def publisher : ACmd → Bool
  | .wsNew _ none _ | .refresh .. | .claim .. | .release .. => true
  | _ => false

/-- Old head-based workspaces can submit edits on every head directly. A
head-only receipt cannot certify these edits; use a numbered checkout. -/
def legacyHead (cmd : ACmd) (base : Bytes) : Bool :=
  match cmd, Base.parse base with
  | .land .., some (.head _) | .resolve .., some (.head _) => true
  | _, _ => false

def mayPublish (cmd : ACmd) : Bool :=
  match cmd with | .land .. | .resolve .. => true | _ => publisher cmd

def multi (fr : List Nat) : Bool := match fr with | _ :: _ :: _ => true | _ => false

def requiredAt (R : Rd) (cmd : ACmd) (fr : List Nat) : Bool :=
  publisher cmd && multi fr && pinnedAt R fr

def required (R : Rd) (cmd : ACmd) : Bool := requiredAt R cmd (frontierRd R)

def requiredState (st : FState) (cmd : ACmd) : Bool :=
  publisher cmd && multi st.frontier && pinnedState st

theorem required_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (cmd : ACmd) :
    required R cmd = requiredState st cmd := by
  simp only [required, requiredAt, requiredState, frontierRd_eq h, pinnedAt, pinnedState,
    ReplyRd.view_eq h I]

theorem requiredAt_eq (R : Rd) (cmd : ACmd) (fr : List Nat) (h : fr = frontierRd R) :
    requiredAt R cmd fr = required R cmd := by simp [required,h]

theorem cached_frontier (cache : KeyCache) (R : Rd) (h : cache.Valid R) :
    cachedFrontier cache R = frontierRd R := by
  rw [cachedFrontier_eq cache R h]
  rfl

def field := Workspaces.field

def boolField (j : J) (k : String) : Bool :=
  match field j k with | some (.bool true) => true | _ => false

def emptyField (j : J) (k : String) : Bool :=
  match field j k with | some (.arr []) => true | _ => false

def clean (j : J) : Bool := boolField j "ok" && boolField j "meaning_exact" &&
  ["statements_changed", "spec_defs_changed", "approved_changed", "meaning_changed"].all (emptyField j)

def nums : J → Option (List Nat)
  | .arr xs => xs.mapM fun x => match x with | .num n => some n | _ => none
  | _ => none

def checkedAt (checks : List J) (n : Nat) : Bool := checks.any fun c =>
  (match field c "at" with | some (.num m) => m == n | _ => false) &&
    (match field c "verdict" with | some v => clean v | _ => false)

/-- All current parents are checked, so a new theorem on one branch is pinned
too. The independent baseline is additional; it never substitutes for parents. -/
def receiptHeads (bs : ByteArray) : Option (List Nat) := do
  if bs.size > 4 * 1024 * 1024 then none else do
  let text ← String.fromUTF8? bs
  let j ← Mochi.Forge.Json.parse text.trimAscii.toString.toList
  let some (.num 2) := field j "mochi_joined_check" | none
  let heads ← (field j "heads").bind nums
  let some (.num baseline) := field j "baseline" | none
  let some (.arr checks) := field j "checks" | none
  if baseline == 0 || !checkedAt checks baseline || !heads.all (checkedAt checks) then none
  else some heads

def message : String :=
  "refused: publishing this merge needs a clean joined-tree statement check for every current head; nothing written. Run tools/checked_refresh.py with a checked numbered baseline (a head header alone is insufficient).\n"

def refusal (need : Bool) (fr : List Nat) (evidence : ByteArray) : Option Resp :=
  if !need then none else
  if receiptHeads evidence == some fr then none else some (.fail message)

def guard (need : Bool) (fr : List Nat) (evidence : ByteArray) (p : Plan) : Plan :=
  match refusal need fr evidence with
  | none => p
  | some r => ⟨none,[],r⟩

def legacyMessage : String :=
  "refused: a legacy head-based workspace bypasses the pinned-tree merge check; use a numbered checkout; nothing written.\n"

def readRefusal (R : Rd) (cmd : ACmd) (base : Bytes) (fr : List Nat)
    (evidence : ByteArray) : Option Resp :=
  if legacyHead cmd base && pinnedAt R fr then some (.fail legacyMessage)
  else refusal (requiredAt R cmd fr) fr evidence

def stateRefusal (st : FState) (cmd : ACmd) (base : Bytes)
    (evidence : ByteArray) : Option Resp :=
  if legacyHead cmd base && pinnedState st then some (.fail legacyMessage)
  else refusal (requiredState st cmd) st.frontier evidence

theorem readRefusal_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (cmd : ACmd) (base : Bytes) (evidence : ByteArray) :
    readRefusal R cmd base (frontierRd R) evidence = stateRefusal st cmd base evidence := by
  simp only [readRefusal, stateRefusal, requiredAt, requiredState, frontierRd_eq h,
    pinnedAt, pinnedState, ReplyRd.view_eq h I]
  rfl

def admitted (r : Option Resp) (p : Plan) : Plan :=
  match r with | none => p | some reason => ⟨none,[],reason⟩

theorem admitted_eq_old (r : Option Resp) (p : Plan) (h : r = none) :
    admitted r p = p := by simp [admitted,h]

theorem admitted_refusal (reason : Resp) (p : Plan) :
    admitted (some reason) p = ⟨none,[],reason⟩ := rfl

theorem guard_eq_old (need : Bool) (fr : List Nat) (evidence : ByteArray) (p : Plan)
    (h : refusal need fr evidence = none) : guard need fr evidence p = p := by simp [guard,h]

theorem guard_not_required (fr : List Nat) (evidence : ByteArray) (p : Plan) :
    guard false fr evidence p = p := rfl

theorem guard_checked (fr : List Nat) (evidence : ByteArray) (p : Plan)
    (h : receiptHeads evidence = some fr) : guard true fr evidence p = p := by
  simp [guard,refusal,h]

theorem guard_unchecked (fr : List Nat) (evidence : ByteArray) (p : Plan)
    (h : receiptHeads evidence ≠ some fr) :
    guard true fr evidence p = ⟨none,[],.fail message⟩ := by simp [guard,refusal,h]

def requestGuard (R : Rd) (req : ReqB) (p : Plan) : Plan := match req with
  | .agent cmd inp => admitted (readRefusal R cmd inp.base.toList (frontierRd R) inp.wsFacts) p
  | _ => p

theorem requestGuard_eq_old (R : Rd) (req : ReqB) (p : Plan)
    (h : ∀ cmd inp, req = .agent cmd inp → readRefusal R cmd inp.base.toList (frontierRd R) inp.wsFacts = none) :
    requestGuard R req p = p := by
  cases req with
  | agent cmd inp => exact admitted_eq_old _ _ (h cmd inp rfl)
  | other r => rfl

/-- Low-level direct publication cannot use a head-only receipt to certify
an arbitrary submitted change. Keep submitting snapshots, then use land/resolve. -/
def coreRefusal (R : Rd) (cmd : Cmd) (evidence : ByteArray) : Option Resp :=
  match cmd with
  | .mergeHeads .. => refusal (multi (frontierRd R) && pinned R) (frontierRd R) evidence
  | .merge .. | .snapshot _ none .. => if pinned R then some (.fail
      "refused: direct publication bypasses the pinned-tree statement gate; use the checked agent workflow; nothing written.\n") else none
  | _ => none

def corePublisher : Cmd → Bool
  | .mergeHeads .. | .merge .. | .snapshot _ none .. => true
  | _ => false

#print axioms pinned_eq
#print axioms required_eq
#print axioms guard_eq_old
#print axioms guard_not_required
#print axioms guard_checked
#print axioms guard_unchecked
#print axioms requestGuard_eq_old
#print axioms readRefusal_eq
#print axioms admitted_eq_old
#print axioms admitted_refusal
end Mochi.Foot.RequiredMerge
