import Mochi.Remote.ReqDecB
import Mochi.Remote.WireB
import Mochi.Remote.PlanB

/-!
# A request routed and decoded from a byte-array body (C27-S3)

`Http.route` reads a protocol request's body only to carry it, and
`Http.render` reads only its first byte (the version, `replyVersion`). So the
daemon routes on the head with no body (`routeB`), keeps the body's first byte
for the reply, and decodes the body in place (`reqOfB`, `decodeReqB`).
`reqOfB_eq`: the request it reads is `Http.reqOf (Http.route h body)`'s.
`renderB_take`: the reply rendered for the one-byte route is the reply for the
whole body.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent

/-- The body's first byte, without the body as a list. -/
theorem first_byte (body : ByteArray) : (body.extract 0 1).toList = body.toList.take 1 := by
  rw [BA.toList_extract]; rfl

/-- The route of a request, the body kept as its first byte. -/
def routeB (h : Http.Head) (body : ByteArray) : Http.Route :=
  match Http.route h [] with
  | .proto _ w => .proto ((body.extract 0 1).toList) w
  | rt => rt

theorem route_body (h : Http.Head) (b : Bytes) :
    Http.route h b = match Http.route h [] with
      | .proto _ w => .proto b w
      | rt => rt := by
  unfold Http.route
  by_cases a : h.chunked = true
  · simp only [a, ↓reduceIte]; rfl
  · simp only [a, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : h.method = "POST" ∧ (h.target.splitOn "?").headD "" = "/api/v1"
    · rw [if_pos c1, if_pos c1]
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : h.method = "POST" ∧ (h.target.splitOn "?").headD "" = "/api/v1/read"
      · rw [if_pos c2, if_pos c2]
      · rw [if_neg c2, if_neg c2]
        split <;> (try rfl) <;> (split <;> rfl)

/-- `readOnly` without building the request's lists. -/
def readOnlyB : ReqB → Bool
  | .agent .. => false
  | .other r => Http.readOnly r

theorem readOnlyB_eq (r : ReqB) : readOnlyB r = Http.readOnly r.toReq := by
  cases r <;> rfl

theorem refuseReq_take (b : Bytes) : refuseReq (b.take 1) = refuseReq b := by
  cases b <;> rfl

/-- `Http.reqOf` with the body decoded in place. -/
def reqOfB (h : Http.Head) (body : ByteArray) : Option (Except String ReqB) :=
  match Http.route h [] with
  | .proto _ w => some <| match decodeReqB body with
    | none => .error (refuseReq ((body.extract 0 1).toList))
    | some r => if w || readOnlyB r then .ok r else .error "this endpoint only reads; use /api/v1\n"
  | .forge q => some (.ok (.other (.forge q)))
  | .now .. => none

/-- **The request read in place is the request.** -/
theorem reqOfB_eq (h : Http.Head) (body : ByteArray) :
    (reqOfB h body).map (fun e => e.map ReqB.toReq) = Http.reqOf (Http.route h body.toList) := by
  rw [route_body]
  unfold reqOfB
  generalize Http.route h [] = rt0
  cases rt0 with
  | proto _ w =>
    simp only [Http.reqOf, Option.map_some]
    have e := decodeReqB_eq body
    cases hd : decodeReqB body with
    | none =>
      rw [hd] at e; rw [← e]
      simp only [Option.map_none, first_byte, refuseReq_take]
      rfl
    | some r =>
      rw [hd] at e; rw [← e]
      simp only [Option.map_some, readOnlyB_eq]
      split <;> rfl
  | forge q => rfl
  | now c t b => rfl

theorem renderB_take (b : Bytes) (w : Bool) (r : Resp) :
    renderB (.proto (b.take 1) w) r = renderB (.proto b w) r := by
  cases b <;> rfl

theorem routeB_eq (h : Http.Head) (body : ByteArray) :
    routeB h body = match Http.route h body.toList with
      | .proto b w => .proto (b.take 1) w
      | rt => rt := by
  unfold routeB
  rw [route_body h body.toList, first_byte]
  cases Http.route h [] <;> rfl

theorem replyVersion_take (b : Bytes) : replyVersion (b.take 1) = replyVersion b := by
  cases b <;> rfl

/-- `workspace new`'s bytes read only the body's version byte. -/
theorem wsNewOnB_take (now : Nat) (b : Bytes) (w : Bool) (req : Req) (S : SnapB) :
    wsNewOnB now (.proto (b.take 1) w) req S = wsNewOnB now (.proto b w) req S := by
  cases b with
  | nil => rfl
  | cons x xs =>
    unfold wsNewOnB
    generalize S.st = e
    cases e with
    | error m =>
      cases req with
      | agent c inp =>
        cases c <;> try rfl
        rename_i n o j
        cases o <;> rfl
      | _ => rfl
    | ok st =>
      cases req with
      | agent c inp =>
        cases c <;> try rfl
        rename_i n o j
        cases o <;> rfl
      | _ => rfl

end Mochi.Remote
