import Mochi.Hot.DeclReadsV

/-! Test-only call site compiled before the indexed reader's compiler equality.
This retains the old native reader for a forced timing comparison. -/
namespace C27LandBaseline
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json
@[noinline, nospecialize] def reads (v : FView) (c : Change R)
    (span : List String → List Nat → List Nat) : List (Nat × String) :=
  declReadsV v c span

theorem reads_eq (v : FView) (c : Change R)
    (span : List String → List Nat → List Nat) :
    reads v c span = declReadsV v c span := rfl
@[noinline, nospecialize] def reply (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  landReplyOfOV inp json ws dir cid extra dropped retry rep

theorem reply_eq : @reply = @landReplyOfOV := rfl
end C27LandBaseline
