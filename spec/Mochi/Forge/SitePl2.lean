import Mochi.Forge.SitePl

/-!
# C16-R-scale: a delete that leaves the other lines alone

`placeA` (`Forge/SitePl.lean`) runs a delete as a map over the whole state that builds a new pair
for every line; on a long history (kitty, 4,000 landings) the cold build spends most of its time
allocating and freeing them. `placeB` returns the other lines unchanged, so the map writes in
place (`placeB_eq`: it is `placeA`). The chain, the placements and the answers are copied over it,
each proved equal to the one it copies (`serveSitePB_eq`, `serveSiteIncFB_eq`).
-/

namespace Mochi.Impl.LinesS

open Mochi.Lines

/-- `placeA`, a delete returning the other lines as they are. -/
def placeB (o : Op) (a : AState) : Option AState :=
  match o.raw with
  | .ins u v =>
    if a.any (fun p => o.id == p.1) then none else
    match idxA a u, idxA a v with
    | some i, some j => if i < j then some (insA (o.id, true) i a) else none
    | _, _ => none
  | .del x => if a.any (fun p => x == p.1) then some (a.map fun p => if p.1 == x then (p.1, false) else p)
    else none

theorem placeB_eq (o : Op) (a : AState) : placeB o a = placeA o a := by
  rcases o with ⟨oid, raw, past⟩
  unfold placeB placeA
  cases raw with
  | ins u v => rfl
  | del x =>
    dsimp only
    have : (fun p : OpId × Bool => if p.1 == x then (p.1, false) else p) =
        fun p => (p.1, p.2 && p.1 != x) := by
      funext p
      rcases p with ⟨y, b⟩
      by_cases h : y = x
      · simp [h]
      · have : (y == x) = false := beq_eq_false_iff_ne.2 h
        simp [this, h]
    rw [this]

def placeRunB (l : List Op) (a : AState) : Option AState := l.foldlM (fun a o => placeB o a) a

theorem placeRunB_eq : placeRunB = placeRunA := by
  funext l a
  unfold placeRunB placeRunA
  simp only [placeB_eq]

end Mochi.Impl.LinesS

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT)

/-- `chainGo`, with `placeRunB`. -/
def chainGoB (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    Nat × Option LinesS.AState → List (Change R) → List (ChangeId × Option (List (Nat × LineKind)))
  | _, [] => []
  | (k, sb), c :: cs =>
    let L := pastAt es adj fuel W c
    let m := commonLen (L.map (·.id)) (W.map (·.id))
    if k ≤ m then
      let sm := sb.bind (LinesS.placeRunB (opsW ops ((W.take m).drop k)))
      let st' := sm.bind (LinesS.placeRunB (opsW ops (L.drop m)))
      (c.id, st'.map fun a => postDiffO (ops c) a.toList) :: chainGoB es adj fuel ops W (m, sm) cs
    else
      (c.id, (LinesS.placeRunB (opsW ops L) #[]).map fun a => postDiffO (ops c) a.toList) ::
        chainGoB es adj fuel ops W (k, sb) cs

theorem chainGoB_eq (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    ∀ (cs : List (Change R)) (ks : Nat × Option LinesS.AState),
      chainGoB es adj fuel ops W ks cs = chainGo es adj fuel ops W ks cs
  | [], _ => by simp [chainGoB, chainGo]
  | c :: cs, (k, sb) => by
    unfold chainGoB chainGo
    simp only [LinesS.placeRunB_eq, chainGoB_eq es adj fuel ops W cs]

def chainMapB (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups)
    (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) (p : Path) :
    Std.HashMap ChangeId (Option (List (Nat × LineKind))) :=
  let W := B.getD p []
  (chainGoB es adj fuel (opsBy GM p) W (0, some #[]) (W.filter fun c => decide (c.id ∈ M))).foldr
    (fun x m => m.insert x.1 x.2) {}

theorem chainMapB_eq : @chainMapB = @chainMap := by
  funext es adj fuel GM M B p
  unfold chainMapB chainMap
  simp only [chainGoB_eq]

def placeMapB (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups) (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) :
    Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind)))) :=
  B.fold (fun m p _ => match p with
    | ["f", _] => m.insert p (chainMapB es adj fuel GM M B p)
    | _ => m) {}

theorem placeMapB_eq : @placeMapB = @placeMap := by
  funext es adj fuel GM M B
  unfold placeMapB placeMap
  rw [chainMapB_eq]
  try rfl

def siteIncFB (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let M := mainOf st
  let todo := M.filter fun i => !C.contains i
  let D := placeMapB es adj fuel (opsMap SG) todo (buckets S)
  siteIncW st fl (rowsF C D es adj fuel SG)

theorem siteIncFB_eq : @siteIncFB = @siteIncF := by
  funext st fl C
  unfold siteIncFB siteIncF
  rw [placeMapB_eq]
  try rfl

def siteIncJFB (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteIncFB st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJT st fl), ("cache", .null)]

theorem siteIncJFB_eq : @siteIncJFB = @siteIncJF := by
  funext st fl prev
  unfold siteIncJFB siteIncJF
  rw [siteIncFB_eq]
  try rfl

def serveSiteIncFB (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteIncJFB st (flagsK noFlags log st kept) prev).enc ++ ['\n'])))]

theorem serveSiteIncFB_eq : @serveSiteIncFB = @serveSiteIncF := by
  funext noFlags kept prev ck log objs
  unfold serveSiteIncFB serveSiteIncF
  rw [siteIncJFB_eq]
  try rfl

def siteJPB (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  if nodupGo {} ((storeOfT st).map (·.id)) then (siteIncFB st fl {}).1 else siteJT st fl

theorem siteJPB_eq : @siteJPB = @siteJP := by
  funext st fl
  unfold siteJPB siteJP
  rw [siteIncFB_eq]
  try rfl

/-- `mochi forge site [--no-flags]`: `serveSiteP`, with `placeB`. -/
def serveSitePB (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteJPB st (flagsK noFlags log st kept)).enc ++ ['\n'])))]

theorem serveSitePB_eq : @serveSitePB = @serveSiteP := by
  funext noFlags kept ck log objs
  unfold serveSitePB serveSiteP
  rw [siteJPB_eq]
  try rfl

end Mochi.Forge.Site
