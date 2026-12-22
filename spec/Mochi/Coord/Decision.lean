import Mochi.Coord.Protocol
import Mochi.Coord.Resolution
import Mochi.Foot.ConflictsDrops
import Mochi.Remote.LoadedFlags
import Mochi.Foot.RetryKeys
import Mochi.Remote.ReqB

namespace Mochi.Coord
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge.Json Mochi.Foot Mochi.Remote
open Mochi.Impl.Agent.Workspaces (numF strF field)

theorem joint_covered {items : List Item} {ids : List String}
    (h : (joint items).any (Claims.expand items ids).contains = true) :
    joint items ⊆ groupIds items ids := by
  simp only [groupIds,h, ↓reduceIte]
  exact fun _ hx => Claims.expand_includes _ _ (List.mem_append_right _ hx)

/-- Recover a lost reply even when the conflict has grown since the grant.
Resize only the single matching live lease. Never absorb another claimant. -/
def resized (s : Claims.State) (l : Claims.Lease) (ids : List String) : Claims.State :=
  { s with leases := s.leases.map fun x =>
    if x.token == l.token then { x with ids := ids } else x }

theorem resized_generation (s : Claims.State) (l : Claims.Lease) (ids : List String) :
    (resized s l ids).generation = s.generation := rfl

private def controlReply (epoch : Nat) (q : Request) (ids : List String) (s : Claims.State) (now : Nat) : Reply :=
  let hits := Claims.holders s now ids
  let holder := (hits.find? (·.owner != q.ws)).orElse (fun _ => hits.head?)
  let s := match hits with
    | [l] => if l.owner == q.ws && (q.op == "renew" || q.op == "claim") && l.ids.all ids.contains
        then resized s l ids else s
    | _ => s
  let busy := fun (msg : String) => reply q (if holder.isSome then "contended" else "expired") 6 msg ids ids holder
  let granted := fun (p : Claims.State × Claims.Lease) =>
    reply q "claimed" 0 s!"{p.2.owner} holds {" ".intercalate p.2.ids} until {p.2.expires}"
      p.2.ids ids (some p.2) [("token",.num p.2.token)] (some p.1)
  match q.op with
  | "claim" => match Claims.claim s now q.ttl q.ws ids epoch with
    | .ok p => granted p
    | .error e => if holder.isSome then busy e else failure q e
  | "release" | "renew" =>
    let token := q.token.getD 0
    if !(s.leases.any fun l => l.token == token && q.ids.all l.ids.contains) then
      busy "no matching lease for these ids"
    else if q.op == "release" then
      match Claims.release s now q.ws token with
      | .ok t => reply q "released" 0 "claim released" ids ids none [("token",.num token)] (some t)
      | .error e => busy e
    else match Claims.checkResolve s now q.ws q.token ids with
      | .error e => busy e
      | .ok () => match Claims.renewFor s now q.ttl q.ws token ids with
        | .ok p => granted p
        | .error e => busy e
  | "status" =>
    let other := holder.any fun l => l.owner != q.ws
    let msg := holder.elim "unclaimed" fun l => s!"claimed by {l.owner} until {l.expires}"
    reply q (if other then "contended" else "open") (if other then 6 else 0) msg ids ids holder
  | _ => failure q "unknown coordination command"

def leaseReply (epoch : Nat) (q : Request) (ids : List String) (s : Claims.State) (now : Nat) : Option Reply :=
  if q.op = "resolve" then
    match Claims.checkResolve s now q.ws q.token ids with
    | .ok () => none
    | .error e =>
      let holder := Claims.blocker s now ids
      some (reply q (if holder.isSome then "contended" else "expired") 6 e ids ids holder)
  else if (q.op = "claim" ∨ q.op = "renew") ∧ (Claims.holders s now ids).length > 1 then
    -- Two formerly independent groups have joined. No partial holder can
    -- extend the obstruction, even on recovery of a lost claim response.
    let hs := Claims.holders s now ids
    let holder := (hs.find? (·.owner != q.ws)).orElse (fun _ => hs.head?)
    some (reply q "contended" 6 "linked claims must be released or expire" ids ids holder)
  else some (controlReply epoch q ids s now)

theorem admitted_iff (epoch : Nat) (q : Request) (ids : List String) (s : Claims.State) (now : Nat) :
    leaseReply epoch q ids s now = none ↔
      q.op = "resolve" ∧ Claims.checkResolve s now q.ws q.token ids = .ok () := by
  unfold leaseReply
  split
  · cases h : Claims.checkResolve s now q.ws q.token ids <;> simp_all
  · split <;> simp_all

theorem admitted_owner {epoch now : Nat} {q : Request} {ids : List String} {s : Claims.State}
    (h : leaseReply epoch q ids s now = none) {l : Claims.Lease}
    (hl : l ∈ Claims.live s now) {id : String} (hx : id ∈ l.ids) (hi : id ∈ ids) :
    l.owner = q.ws ∧ some l.token = q.token :=
  Claims.resolve_authorized ((admitted_iff _ _ _ _ _).mp h).2 hl hx hi

#print axioms admitted_owner

/-- Retain the old replay number as evidence only. A lost acknowledgement
must not bypass current-head verification or rewrite workspace metadata. -/
def exactRetry (R : Rd) (keys : KeyCache) (q : Request) (intent : String) (inp : InputB) : Option Nat :=
  match Base.parse inp.base.toList with
  | none => none
  | some b =>
    let it := (if intent.isEmpty then "" else intent ++ "; ") ++ "resolve " ++ " ".intercalate q.ids
    (RetryRd.findKeys keys R q.ws it b inp.files).join

/-- `inspect` on ids that are still open. It only reads the lease state, so it
is answered before the lease kernel. There is no resolution to compare yet. -/
def inspectOpen (q : Request) (ids : List String) (s : Claims.State) (now : Nat) : Reply :=
  let hits := Claims.holders s now ids
  let holder := (hits.find? (·.owner != q.ws)).orElse (fun _ => hits.head?)
  reply q "open" 6 "not resolved yet, nothing to inspect" ids ids holder

/-- Only an admitted original resolve can reach a store continuation. -/
def decideOn (q : Request) (intent : String) (inp : InputB) (R : Rd) (keys : KeyCache)
    (rows : List (ChangeId × List Flag)) (s : Claims.State) (now : Nat) (events : String) :
    Option Reply := Id.run do
  unless validWsName q.ws && !q.ids.isEmpty && q.ids.all validId do
    return some (reply q "unknown" 1 "unknown conflict or invalid workspace" q.ids)
  -- A live claim was checked at this exact main prefix. A polling peer
  -- needs no second conflict scan until the writer publishes another head.
  if q.op == "status" then
    if let some l := (Claims.live s now).find? (fun l => l.since == R.main.size && q.ids.all l.ids.contains) then
      return leaseReply R.main.size q l.ids s now
  let R := ResolveRoots.memoRoot {} R
  let .ok items := ConflictsDrops.items keys R rows | return some (failure q "cannot read conflicts")
  let closed := q.ids.filter fun id => !isOpen items id
  if !closed.isEmpty then
    let rs := receipts R events
    if let some id := closed.find? (fun id => !(items.any (·.id == id)) && !(rs.any (·.ids.contains id))) then
      return some (reply q "unknown" 1 s!"unknown conflict {id} (see mochi conflicts)" q.ids
        (q.ids.filter (isOpen items)))
    let replay := if q.op == "resolve" && closed == q.ids then exactRetry R keys q intent inp else none
    return some (already R items rs events q closed replay)
  let ids := groupIds items q.ids
  -- An inode may conflict again before its old lease would expire.
  -- Compare receipt positions, never wall clocks or change-id order.
  let s := if s.leases.isEmpty then s else
    let rs := receipts R events
    {s with leases := (Claims.live s now).filterMap fun l =>
      let newer := R.main.toList.drop l.since
      let left := l.ids.filter fun id => isOpen items id &&
        !(rs.any fun r => newer.contains r.change && r.ids.contains id)
      if left.isEmpty then none else some {l with ids := left}}
  if q.op == "inspect" then return some (inspectOpen q ids s now)
  return leaseReply R.main.size q ids s now

def loaded (q : Request) (intent : String) (inp : InputB) (st : FState)
    (s : Claims.State) (now : Nat) (events : String) : Option Reply :=
  let R := LoadedFlags.reader st
  let keys := makeKeys R.obj R.storeOrder.toList
  let rows := LoadedFlags.withFallback st fun _ => bootRows (storeOf st) (mainOf st)
  decideOn q intent inp R keys rows s now events


/-- Two different workspaces cannot both be admitted for a live claim,
including a claim on just one member of a newly expanded group. -/
theorem exclusive {epoch now : Nat} {a b : Request} {xs ys : List String} {s : Claims.State}
    (ha : leaseReply epoch a xs s now = none) (hb : leaseReply epoch b ys s now = none)
    {l : Claims.Lease} (hl : l ∈ Claims.live s now) {id : String}
    (hx : id ∈ l.ids) (ix : id ∈ xs) (iy : id ∈ ys) :
    a.ws = b.ws ∧ a.token = b.token := by
  obtain ⟨oa, ta⟩ := admitted_owner ha hl hx ix
  obtain ⟨ob, tb⟩ := admitted_owner hb hl hx iy
  exact ⟨oa.symm.trans ob, ta.symm.trans tb⟩

/-- Progress at a quiescent writer. Once the clock reaches all outstanding
deadlines, a request for any valid expanded group obtains a new generation
and its resolver passes the admission gate on the same snapshot. -/
theorem progress (s : Claims.State) (epoch now ttl : Nat) (ws : String) (ids : List String)
    (valid : Claims.validGroup ws ids = true) (duration : 0 < ttl ∧ ttl ≤ 3600)
    (dead : ∀ a ∈ s.leases, a.expires ≤ now) :
    ∃ next l, Claims.claim s now ttl ws ids epoch = .ok (next, l) ∧
      l.token = s.generation + 1 ∧ l.expires ≤ now + 3600 ∧
      leaseReply epoch {op := "resolve", ws, ids, token := some l.token} ids next now = none := by
  have nil : Claims.live s now = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [Nat.not_lt_of_le (dead a ha)]
  have hit : (ids.eraseDups.any ids.contains) = true := by
    cases ids with
    | nil => simp [Claims.validGroup] at valid
    | cons x xs =>
      exact List.any_eq_true.mpr ⟨x, List.mem_eraseDups.mpr List.mem_cons_self, by simp⟩
  unfold Claims.claim
  rw [ite_eq_right (by omega), ite_eq_right (by simp [valid])]
  unfold Claims.blocker
  rw [nil]
  refine ⟨_,_,rfl,rfl,by dsimp; omega,?_⟩
  rw [admitted_iff]
  simp [Claims.checkResolve, Claims.holders, Claims.live, duration.1]
  exact hit

#print axioms exclusive
#print axioms progress
end Mochi.Coord
