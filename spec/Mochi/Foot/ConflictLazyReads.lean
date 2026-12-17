import Mochi.Foot.ConflictsMeta

/-! Landing items need the read-set table only for stale resolution. The
thunk keeps one shared table and preserves every item for arbitrary readers. -/
namespace Mochi.Foot.ConflictLazyReads
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge Mochi.Forge.Json

def landing (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : Thunk (List (ChangeId × RS))) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← ConflictsMeta.lookup R i
  let W := Std.HashSet.ofList c.writes
  let wit := ConflictsStream.stale SW (Std.HashSet.ofList (M.takeWhile (· != i))) c
    (reachAt es (descendingEdges es) c.id (ancOf adj n c.id))
  let res := if Flag.stale ∈ fs then ConflictsStream.resolved SR.get (Std.HashSet.ofList M) c.id
    (witInfo src fo wit) (checkedReach es adj n (descendingEdges es)) else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f,_) => W.contains (fileKey f)) ||
    dr.any (fun (f,cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := ResolveItems.openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}",isOpen,
    .obj [("id",.str s!"L{i}"),("kind",.str "landing"),("change",.num i),
      ("workspace",.str c.info.agent),("flags",.arr (fs.map fun f => .str (flagName f))),
      ("stale",ConflictsStream.staleJson src fo L wit),("open",.bool isOpen),
      ("resolved_by",match res with | some r => .num r | none => .null),
      ("open_by",.arr (ob.map .str))],
    [s!"L{i} flagged: {ConflictsStream.label L i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j,qs) => s!"  stale: {ConflictsStream.label L j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landing_eq (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : Thunk (List (ChangeId × RS))) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landing R L SW SR src fo cf dr tc es adj n M i fs =
      ConflictsMeta.landing R L SW SR.get src fo cf dr tc es adj n M i fs := by
  rfl

#print axioms landing_eq
end Mochi.Foot.ConflictLazyReads
