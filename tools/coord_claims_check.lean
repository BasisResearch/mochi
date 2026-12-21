import Mochi.Coord.Liveness

/-! From spec/: lake env lean --run ../tools/coord_claims_check.lean -/

open Mochi.Coord.Claims Mochi.Impl.Agent

private def landing (id : String) (links : List String) (isOpen := true) : Item :=
  ⟨id, isOpen, .obj [("open_by", .arr (links.map .str))], []⟩

private def requireTrue (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

private def rejects (r : Except String α) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

private def check : Except String Unit := do
  -- Reverse order forces a revisit. Closed items and independent stale items stay out.
  let items := [landing "L1" ["F1", "F2"], landing "L2" ["F2", "F3", "stale"],
    landing "L3" ["stale"], landing "L4" ["F1", "F4"] false]
  let ids := expand items ["F3"]
  requireTrue (ids.length == 5 && ["F1", "F2", "F3", "L1", "L2"].all ids.contains) "closure"
  requireTrue (expand items ["L3"] == ["L3"]) "stale marker"
  let s : State := default
  requireTrue (s.generation == 0 && s.leases.isEmpty) "initial table"
  requireTrue (rejects (claim s 10 0 "a" ids) && rejects (claim s 10 3601 "a" ids)) "bounds"
  requireTrue (rejects (claim s 10 1 "a" []) && rejects (claim s 10 1 "a" ["F01"]) &&
    rejects (claim s 10 1 "a\nb" ids)) "invalid claim"
  checkResolve s 10 "a" none ids
  let (s, a) ← claim s 10 20 "a" ids 100
  requireTrue (a.token == 1 && a.expires == 30 && a.since == 100) "initial claim"
  let (retry, again) ← claim s 15 3600 "a" (ids.reverse ++ ["F3"]) 101
  requireTrue (retry == s && again == a) "lost reply"
  requireTrue (rejects (claim s 15 50 "a" ["F2"]) &&
    rejects (claim s 15 50 "b" ["F2", "L3"])) "overlap"
  requireTrue ((blocker s 15 ["L3"]).isNone) "no partial grant"
  let (s, b) ← claim s 15 3600 "b" ["L3"]
  requireTrue ((← parse (encode s)) == s) "roundtrip"
  requireTrue (rejects (release s 16 "b" a.token) && rejects (renew s 16 10 "b" a.token) &&
    rejects (renew s 16 0 "b" b.token)) "foreign token or invalid renewal"
  requireTrue (rejects (checkResolve s 16 "a" none ids) &&
    rejects (checkResolve s 16 "b" (some a.token) ids)) "missing token or wrong owner"
  checkResolve s 16 "a" (some a.token) (expand items ["L1"])
  let merged := expand (landing "L3" ["F1", "stale"] :: items) ["L3"]
  requireTrue (rejects (checkResolve s 16 "b" (some b.token) merged) &&
    rejects (checkResolve s 16 "a" (some a.token) merged)) "two overlapping leases"
  -- Every second before expiry both partial holders try to keep a
  -- merged group locked. None of these retries may extend either lease.
  for t in [16:30] do
    for l in [a,b] do
      for op in ["claim","renew","resolve"] do
        let q : Mochi.Coord.Request := { op, ids := merged, ws := l.owner, token := some l.token }
        let some r := Mochi.Coord.leaseReply 101 q merged s t | throw "split admission"
        requireTrue (r.code == 6 && r.state.isNone) "merged lease extension"
  let q : Mochi.Coord.Request := {op := "resolve", ids := merged, ws := b.owner, token := some b.token}
  requireTrue ((Mochi.Coord.leaseReply 101 q merged s 30).isNone) "surviving owner blocked"
  -- Renewing an unrelated member of a wider claim must not pin its
  -- blocked component. Both full expansions include the other holder.
  let (x, u) ← claim default 10 10 "x" ["L1","L2"]
  let (x, v) ← claim x 10 10 "y" ["L3","L4"]
  for (l, subset) in [(u,["L1"]), (v,["L4"])] do
    let q : Mochi.Coord.Request := {op := "renew", ids := subset, ws := l.owner, token := some l.token}
    for checked in [subset,subset ++ ["L2","L3"]] do
      let some r := Mochi.Coord.leaseReply 0 q checked x 19 | throw "partial renewal"
      requireTrue (r.code == 6 && r.state.isNone) "hidden renewal"
    let some out := Mochi.Coord.leaseReply 0 {q with op := "release"} subset x 19 | throw "release"
    requireTrue (out.code == 0 && out.state.isSome) "release of split lease"
  requireTrue (holders x 20 ["L2","L3"] == []) "group still pinned"
  let (s, updated) ← renew s 19 20 "a" a.token
  requireTrue (updated == { a with expires := 39 } && live s 38 == [updated, b]) "renew"
  requireTrue (live s 39 == [b] && rejects (renew s 39 20 "a" a.token) &&
    rejects (release s 39 "a" a.token) &&
    rejects (checkResolve s 39 "a" (some a.token) ids)) "exact expiry"
  let (s, replacement) ← claim s 39 1 "a" ids
  requireTrue (replacement.token == 3 && rejects (release s 39 "a" a.token) &&
    rejects (checkResolve s 39 "a" (some a.token) ids)) "same workspace stale worker"
  let s ← release s 39 "b" b.token
  requireTrue (s.leases == [replacement]) "release preserves other lease"
  let s ← release s 39 "a" replacement.token
  let s ← parse (encode s)
  let (_, fresh) ← claim s 39 10 "b" ids
  requireTrue (fresh.token == 4) "generation survives empty table"
  for raw in ["", "mochi-claims 1 1 1\n", "mochi-claims 1 1 1\na 1 40 100 F1",
      "mochi-claims 1 1 1\na 2 40 100 F1\n", "mochi-claims 1 2 2\na 1 40 100 F1\nb 1 40 100 F2\n",
      "mochi-claims 1 2 2\na 1 40 100 F1\nb 2 40 100 F1\n"] do
    requireTrue (rejects (parse raw)) "invalid sidecar"

def main : IO Unit :=
  match check with
  | .ok () => IO.println "coord claims: ok"
  | .error msg => throw (IO.userError msg)
