import Mochi.Foot.ConflictReadPaths
import Mochi.Foot.ConflictsMeta

/-! Landing items need the read-set table only for stale resolution. The
thunk keeps one shared table and preserves every item for arbitrary readers. -/
namespace Mochi.Foot.ConflictLazyReads
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge Mochi.Forge.Json

-- These two renderings and the resolution witness use the same
-- historical lookup. In particular a deleted inode still has a name.
def display (path : Path → Option Path) : Path → String
  | [] => "(the directory tree)"
  | ["f", n] => match n.toNat? with
    | some f => match path ["f", n] with
      | some p => Cli.pathStr p
      | none => s!"(file {f})"
    | none => "/".intercalate ["f", n]
  | p => "/".intercalate p

theorem display_eq (src : Repo.Src) (fo : Option (List (Nat × Path))) :
    display (keyPathQ src fo) = showKeyQ src fo := by
  funext k
  cases k with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => simp [display,showKeyQ]
    | cons b rest =>
      cases rest with
      | cons _ _ => simp [display,showKeyQ]
      | nil =>
        by_cases ha : a = "f"
        · subst a
          cases hn : b.toNat? with
          | none => simp [display,showKeyQ,hn]
          | some f =>
            cases hp : pathOfQ fo f <;> simp [display,showKeyQ,keyPathQ,hn,hp]
            cases lastPath src.tree (src.tree.length + 1) f <;> rfl
        · simp [display,showKeyQ,ha]

def landingWith (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : Thunk (List (ChangeId × RS))) (path : Path → Option Path) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← ConflictsMeta.lookup R i
  let W := Std.HashSet.ofList c.writes
  let wit := ConflictsStream.stale SW (Std.HashSet.ofList (M.takeWhile (· != i))) c
    (reachAt es (descendingEdges es) c.id (ancOf adj n c.id))
  let res := if Flag.stale ∈ fs then ConflictsStream.resolved SR.get (Std.HashSet.ofList M) c.id
    (wit.map fun (j,ps) => (j,ps.map fun k => (k,liveKeyQ fo k,path k))) (checkedReach es adj n (descendingEdges es)) else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f,_) => W.contains (fileKey f)) ||
    dr.any (fun (f,cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := ResolveItems.openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}",isOpen,
    .obj [("id",.str s!"L{i}"),("kind",.str "landing"),("change",.num i),
      ("workspace",.str c.info.agent),("flags",.arr (fs.map fun f => .str (flagName f))),
      ("stale",ConflictsStream.staleJsonWith (display path) L wit),("open",.bool isOpen),
      ("resolved_by",match res with | some r => .num r | none => .null),
      ("open_by",.arr (ob.map .str))],
    [s!"L{i} flagged: {ConflictsStream.label L i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j,qs) => s!"  stale: {ConflictsStream.label L j} wrote {", ".intercalate (qs.map (display path))} unseen"⟩

def landing (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : Thunk (List (ChangeId × RS))) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) : Option Item :=
  landingWith R L SW SR (keyPathQ src fo) fo cf dr tc es adj n M i fs

theorem landingWith_eq (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : Thunk (List (ChangeId × RS))) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landingWith R L SW SR (keyPathQ src fo) fo cf dr tc es adj n M i fs =
      ConflictsMeta.landing R L SW SR.get src fo cf dr tc es adj n M i fs := by
  unfold landingWith
  simp only [display_eq]
  rfl

theorem landing_eq (R : Rd) (L : List (ChangeId × Meta)) (SW : List (ChangeId × WS))
    (SR : Thunk (List (ChangeId × RS))) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (tc : List Nat)
    (es : List (Nat × Nat)) (adj : Std.HashMap Nat (List Nat)) (n : Nat)
    (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landing R L SW SR src fo cf dr tc es adj n M i fs =
      ConflictsMeta.landing R L SW SR.get src fo cf dr tc es adj n M i fs := by
  exact landingWith_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms landing_eq
end Mochi.Foot.ConflictLazyReads
