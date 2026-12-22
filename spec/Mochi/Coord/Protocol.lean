import Mochi.Coord.Claims
import Mochi.Impl.Agent.Workspaces
import Mochi.Impl.Agent.ReplyEffect
import Mochi.Remote.PlanChild

/-! Reserved, non-item first id on the authenticated v4 agent endpoint. The
empty input has no base and old resolvers cannot accept the reserved id. -/
namespace Mochi.Coord
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json

structure Request where
  op : String
  ids : List String
  ws : String
  ttl : Nat := 300
  token : Option Nat := none
  json : Bool := false
  timeout : Nat := 300
  deriving Repr

def marker := "@mochi-coord-v1"

def validId (id : String) : Bool :=
  (id.startsWith "L" || id.startsWith "F") &&
  ((id.drop 1).toString.toNat?).any fun n => toString n == (id.drop 1).toString

def control (q : Request) : ACmd :=
  .resolve (marker :: q.op :: toString q.ttl :: q.ids) q.ws "" [] q.json

def request (cmd : ACmd) (token : Option Nat) : Option Request :=
  match cmd with
  | .resolve (v :: op :: ttl :: ids) w _ _ j =>
    if v == marker then some ⟨(if op == "resolve" then "invalid" else op),ids,wsId w,ttl.toNat?.getD 0,token,j,0⟩
    else some ⟨"resolve",v :: op :: ttl :: ids,wsId w,0,token,j,0⟩
  | .resolve ids w _ _ j => some ⟨"resolve",ids,wsId w,0,token,j,0⟩
  | _ => none

def leaseParam (token : Nat) := "mochi-lease=" ++ toString token

def targetToken (target : String) : Option Nat :=
  let params := (((target.splitOn "?").drop 1).headD "").splitOn "&"
  match params.filter (·.startsWith "mochi-lease=") with
  | [] => none
  | [v] => some (((v.drop "mochi-lease=".length).toString.toNat?).getD 0)
  | _ => some 0

def parseCli (args : List String) : Option Request := do
  let "conflict" :: op :: rest := args | none
  guard (["claim","renew","release","status","wait","inspect"].contains op)
  let rec go (q : Request) : List String → Option Request
    | [] => if validWsName (wsId q.ws) && !q.ws.isEmpty && !q.ids.isEmpty then
        some { q with ids := q.ids.reverse.eraseDups } else none
    | "--workspace" :: w :: r => go { q with ws := w } r
    | "--ttl" :: n :: r => n.toNat?.bind fun k => go { q with ttl := k } r
    | "--timeout" :: n :: r => n.toNat?.bind fun k => go { q with timeout := k } r
    | "--json" :: r => go { q with json := true } r
    | id :: r => if validId id then go { q with ids := id :: q.ids } r else none
  go { op, ws := "", ids := [] } rest

def usage := "usage: mochi conflict claim|renew|release|status|wait|inspect ID... --workspace WS [--ttl SECONDS] [--timeout SECONDS] [--remote URL] [--json]\n"

/-- A coordination reply cannot represent workspace writes or store effects.
Only an explicit lease decision can replace the sidecar. -/
structure Reply where
  body : String
  code : Nat
  state : Option String := none
  deriving Repr

def Reply.actions (r : Reply) : List Action := [say (r.body ++ "\n"), .exit r.code]

theorem no_effect (r : Reply) : NoEffect r.actions := by
  simp [Reply.actions, say, NoEffect, appendsOf, writesOf, rmtreesOf, eventsOf]

def codec : Codec (Option Reply) :=
  Codec.option (Codec.iso (Codec.prod Codec.string (Codec.prod Codec.nat (Codec.option Codec.string)))
    (fun x => ⟨x.1,x.2.1,x.2.2⟩) (fun r => (r.body,r.code,r.state)) (fun _ => rfl))

theorem round_trip (r : Option Reply) : codec.decode (codec.enc r) = some r :=
  Codec.decode_encode codec r

def number (n : Option Nat) : J := n.elim .null J.num
def strings (ids : List String) : J := .arr (ids.map J.str)

def reply (q : Request) (status : String) (code : Nat) (msg : String)
    (ids : List String := []) (remaining : List String := []) (lease : Option Claims.Lease := none)
    (extra : List (String × J) := []) (state : Option Claims.State := none) : Reply :=
  let fields := [("ok",J.bool (code == 0)), ("status",.str status), ("exit",.num code),
    ("committed",.bool false), ("change",.null), ("wrote",.arr []), ("removed",.arr []),
    ("ids",strings ids), ("remaining",strings remaining), ("open",strings remaining),
    ("owner",lease.elim .null fun l => .str l.owner), ("expires_at",number (lease.map (·.expires))),
    ("message",.str msg)] ++ (if code == 1 then [("error",.str msg)] else []) ++ extra
  let body := if q.json then String.ofList (J.obj fields).enc else
    status ++ ": " ++ msg ++ (if remaining.isEmpty then "" else "\nremaining: " ++ " ".intercalate remaining)
  ⟨body,code,state.map Claims.encode⟩

def failure (q : Request) (msg : String) := reply q "error" 1 msg q.ids

#guard (parseCli ["conflict","inspect","L3","--workspace","w"]).any fun q => q.op == "inspect" && q.ids == ["L3"]
#guard targetToken "/api?mochi-lease=42" == some 42
#guard targetToken "/api?mochi-lease=x" == some 0
#guard targetToken "/api" == none
#print axioms no_effect
#print axioms round_trip
end Mochi.Coord
