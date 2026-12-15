import Mochi.Remote.VerifiedProject

/-! Operational C27-G provenance selection. A saved origin does not prove
Twin: the existing provenance premise is explicit in the theorem below. -/
namespace Mochi.Foot.LocalLandPolicy
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

 def verifiedOrigin (origin : String) : Bool :=
  ["https://mochi.kirancodes.me", "https://mochi.kirancodes.me/",
   "https://mochi.kirancodes.me/cove", "https://mochi.kirancodes.me/cove/"].contains
    origin.trimAscii.toString

 def select (override : Option String) (origin : String) : Bool :=
  match override with
  | some "0" => false
  | some "1" => true
  | _ => verifiedOrigin origin

 def gated (override : Option String) (origin : String) (now : Nat) (req : Req) (S : Snap) : Plan :=
  planOnG (select override origin) now req S

 theorem gated_eq (hF : NoCollisionF) (hR : NoCollisionR) {S : Snap} (h : SnapOK S)
    (override : Option String) (origin : String)
    (hp : select override origin = true → ∃ rd, Twin ⟨S.o,S.l⟩ rd)
    (now : Nat) (req : Req) :
    gated override origin now req S = planOnG false now req S := by
  rw [gated,planOnG_eq hF hR _ h hp,
    planOnG_eq hF hR false h (fun hf => by cases hf)]

#print axioms gated_eq
end Mochi.Foot.LocalLandPolicy
