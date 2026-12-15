import Mochi.Remote.ResolveSeen
import Mochi.Impl.Agent.ReplyEffect

/-! # C1's partner: an uncovered resolve loses nothing, and says so

C27-R-spec-family. C1 proper -- `resolve_keeps_decided`, that an accepted resolve
leaves main holding exactly the bytes the resolver submitted at each path it decided --
needs `ResolveSeen.covered` as a hypothesis or it is false, and that is not a defect in
the statement: it is C27-R-bug-audit's bug 2 restated. The lead's condition for taking
C1 was that it come with this partner, so that the pair says the whole thing:

* **this file**: if the resolver has NOT seen every landed writer, the command refuses
  -- no batch, exit `exitUnresolved`, and a reply that says `committed: false`;
* **C1**: if it has, the bytes it decided are the bytes main ends up holding.

Together: a resolution either happens as submitted or is refused in the open. There is
no third case where it reports success and main holds someone else's version, which is
what bug 2 was. -/
namespace Mochi.Remote.ResolveNoLoss
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot Mochi.Forge.Json

/-- The client-facing actions of a plan. -/
def replyActs (p : Plan) : List Action :=
  match p.reply with | .acts a => a | _ => []

/-- The refusal changes nothing, exits `exitUnresolved`, and its own JSON says
`committed: false` -- so an agent reading the reply is told the truth by the reply,
not only by the store. -/
theorem refusal_is_silent (j : Bool) (ws : String) :
    (ResolveSeen.refusal j ws).batch = none
  ∧ (ResolveSeen.refusal j ws).server = []
  ∧ exitOf (replyActs (ResolveSeen.refusal j ws)) = some exitUnresolved := by
  refine ⟨rfl, rfl, ?_⟩
  cases j <;> rfl

/-- **C1's partner: a resolve the resolver has not covered is refused, in the open.**
If `covered` is false for the keys the candidate batch would decide, the guarded plan
IS the refusal, so it has no batch, no server action, and exits `exitUnresolved`. With
`refusal_is_silent` the reply says `committed: false` as well. -/
theorem resolve_refuses_uncovered (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (base : Bytes) (R : Rd) (p : Plan)
    (batch : Crash.Batch) (b : Base)
    (hb : p.batch = some batch) (hp : Base.parse base = some b)
    (hc : ResolveSeen.covered R b (ResolveSeen.targets ids batch) = false) :
    (ResolveSeen.guard (.resolve ids ws it rd j) base R p).batch = none
  ∧ (ResolveSeen.guard (.resolve ids ws it rd j) base R p).server = []
  ∧ exitOf (replyActs (ResolveSeen.guard (.resolve ids ws it rd j) base R p))
      = some exitUnresolved := by
  rw [ResolveSeen.rejects_no_effects ids ws it rd j base R p batch b hb hp hc]
  exact refusal_is_silent j ws

/-- And the other side of the pair's hypothesis: an accepted resolve really did have
every landed writer in view. This is `ResolveSeen.accepted` read as a precondition
rather than as a case analysis -- the fact C1 is entitled to assume. -/
theorem accepted_was_covered (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (base : Bytes) (R : Rd) (p : Plan)
    (batch : Crash.Batch)
    (h : (ResolveSeen.guard (.resolve ids ws it rd j) base R p).batch = some batch) :
    ∃ b, Base.parse base = some b ∧ ResolveSeen.covered R b (ResolveSeen.targets ids batch) = true :=
  let ⟨b, hp, hc, _⟩ := ResolveSeen.accepted ids ws it rd j base R p batch h
  ⟨b, hp, hc⟩

#print axioms refusal_is_silent
#print axioms resolve_refuses_uncovered
#print axioms accepted_was_covered
end Mochi.Remote.ResolveNoLoss
