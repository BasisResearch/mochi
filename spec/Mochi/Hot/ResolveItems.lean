import Mochi.Hot.ResolveReach
import Mochi.Hot.ResolveThin
import Mochi.Hot.ResolveDrops
import Mochi.Hot.ItemsC
import Mochi.Hot.RetryH

/-! Conflict enumeration for resolve: store reachability sets as data, and
find possible resolving changes with one search of the reversed graph. -/
namespace Mochi.Impl.Agent.ResolveItems
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

structure CachedChange where
  change : Change R
  writes : Std.HashSet Path

def cacheChanges (S : List (Change R)) : List CachedChange :=
  S.map fun d => ⟨d, Std.HashSet.ofList d.writes⟩

/-- Past membership is constant time, so reject seen changes before scanning
reads; each candidate's write set is shared by all flagged landings. -/
def staleCached (H : List CachedChange) (es : List (Nat × Nat)) (n : Nat)
    (M : List ChangeId) (c : Change R) : List (ChangeId × List Path) :=
  let ms := Std.HashSet.ofList M
  let q := ResolveReach.cache es n c.id
  (H.filter fun h => ms.contains h.change.id).filterMap fun h =>
    if h.change.id ≠ c.id ∧ q.get h.change.id = false then
      let ps := c.reads.filter (fun p => h.writes.contains p)
      if ps ≠ [] then some (h.change.id, ps) else none
    else none

theorem staleCached_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) :
    staleCached (cacheChanges S) (depPairs S) (S.length + 1) M c = ResolveReach.staleMemo S M c := by
  have hm (i : Nat) : (Std.HashSet.ofList M).contains i = decide (i ∈ M) := by simp
  have hw (d : Change R) (p : Path) : (Std.HashSet.ofList d.writes).contains p = decide (p ∈ d.writes) := by simp
  unfold staleCached cacheChanges ResolveReach.staleMemo
  simp only [List.filter_map, List.filterMap_map, Function.comp_def]
  simp only [hm, hw]
  apply congrArg (fun f : Change R → Option (ChangeId × List Path) =>
    (S.filter fun d => decide (d.id ∈ M)).filterMap f)
  funext d
  by_cases hi : d.id ≠ c.id <;>
    by_cases hq : (ResolveReach.cache (depPairs S) (S.length + 1) c.id).get d.id = false <;>
    by_cases hr : c.reads.filter (fun p => decide (p ∈ d.writes)) ≠ [] <;>
    simp [hi, hq, hr]


def reverseEdges (es : List (Nat × Nat)) : List (Nat × Nat) := es.map Prod.swap

theorem reverseEdges_twice (es : List (Nat × Nat)) :
    reverseEdges (reverseEdges es) = es := by
  simp [reverseEdges, List.map_map, Function.comp_def]

theorem path_reverse {es : List (Nat × Nat)} {a b : Nat}
    (h : Path' es a b) : Path' (reverseEdges es) b a := by
  induction h with
  | edge h => exact .edge (List.mem_map.2 ⟨_, h, rfl⟩)
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem reach_reverse (es : List (Nat × Nat)) (a b : Nat) :
    reachB (reverseEdges es) b a = reachB es a b := by
  have h : reachB (reverseEdges es) b a = true ↔ reachB es a b = true := by
    rw [reachB_iff, reachB_iff]
    constructor
    · intro hp
      simpa only [reverseEdges_twice] using path_reverse hp
    · exact path_reverse
  cases h1 : reachB (reverseEdges es) b a <;> cases h2 : reachB es a b <;> simp_all

/-- One reverse search rejects non-descendants before constructing any of
that candidate's past. A candidate's past is data shared by all witnesses. -/
def resolved (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path)) : Option ChangeId :=
  let es := depPairs S
  let future := ResolveReach.cache (reverseEdges es) (S.length + 1) c.id
  (S.find? fun r =>
    if decide (r.id ∈ M) && future.get r.id then
      let q := ResolveReach.cache es (S.length + 1) r.id
      wit.all fun (j, ps) => q.get j && ps.all (rereadBQ src fo r.reads)
    else false).map (·.id)

theorem resolved_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (c : Change R) (wit : List (ChangeId × List Path)) :
    resolved src fo S M c wit = resolvedByR src fo S M c wit (reachB (depPairs S)) := by
  unfold resolved resolvedByR
  dsimp only
  apply congrArg (fun x : Option (Change R) => x.map (·.id))
  apply congrArg (fun p => S.find? p)
  funext r
  simp only [ResolveReach.cache_get_eq, reach_reverse]
  cases hm : decide (r.id ∈ M) <;> cases hq : reachB (depPairs S) r.id c.id <;> simp [hm, hq]

/-- The original landing item, with one cached past for its stale witnesses. -/
def landing (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := ResolveReach.staleMemo S (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolved src fo S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr (treeConflicts src.tree) c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landing_eq (src : Repo.Src) (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landing src (Repo.files src) cf dr S M i fs = landingItemOnD src cf dr S M i fs := by
  unfold landing landingItemOnD
  simp only [ResolveReach.staleMemo_eq, staleByF_eq, resolved_eq, resolvedByR_eq,
    staleJQ_eq, showKeyQ_eq]
  rfl

def landingCached (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (H : List CachedChange) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleCached H (depPairs S) (S.length + 1) (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolved src fo S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => fileKey f ∈ c.writes) ||
    dr.any (fun (f, cs) => decide (fileKey f ∈ c.writes) && cs.contains c.id) ||
    (decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openBy fs staleOpen cf dr (treeConflicts src.tree) c
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingCached_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (i : ChangeId) (fs : List Flag) :
    landingCached src fo cf dr S M (cacheChanges S) i fs = landing src fo cf dr S M i fs := by
  unfold landingCached landing
  simp only [staleCached_eq]


/-- The landing's write membership is computed once, retaining every output order. -/
def openCached (fs : List Flag) (so : Bool) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (tc : List Nat) (c : Change R)
    (W : Std.HashSet Path) : List String :=
  (if so then ["stale"] else []) ++
  (if Flag.conflicted ∈ fs then
    (cf.filter (fun (f, _) => W.contains (fileKey f))).map (fun x => s!"F{x.1}") ++
    (dr.filter (fun (f, cs) => W.contains (fileKey f) && cs.contains c.id)).map (fun x => s!"F{x.1}") ++
    (if W.contains treePath then tc.eraseDups.map (fun f => s!"F{f}") else [])
  else [])

theorem openCached_eq (fs : List Flag) (so : Bool) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (tc : List Nat) (c : Change R) :
    openCached fs so cf dr tc c (Std.HashSet.ofList c.writes) = openBy fs so cf dr tc c := by
  simp [openCached, openBy]

def landingPrepared (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (H : List CachedChange) (tc : List Nat) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let W := Std.HashSet.ofList c.writes
  let wit := staleCached H (depPairs S) (S.length + 1) (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then resolved src fo S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => W.contains (fileKey f)) ||
    dr.any (fun (f, cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingPrepared_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (H : List CachedChange)
    (i : ChangeId) (fs : List Flag) :
    landingPrepared src fo cf dr S M H (treeConflicts src.tree) i fs =
      landingCached src fo cf dr S M H i fs := by
  unfold landingPrepared landingCached
  apply congrArg (fun f : Change R → Option Item => (S.find? (·.id == i)).bind f)
  funext c
  dsimp only
  have hw (p : Path) : (Std.HashSet.ofList c.writes).contains p = decide (p ∈ c.writes) := by simp
  simp only [openCached_eq, hw]



def withStore (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    Except String (List Item) :=
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let H := cacheChanges S
  let tc := treeConflicts src.tree
  let cf := conflictFilesOn src ++ conflictFilesLenientOn src
  let dr := ResolveDrops.dropped src
  .ok (cf.map (fun (f, p) => fileItem f p) ++
    tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f, cs) => droppedItem src f cs) ++
    rows.filterMap fun (i, fs) => landingPrepared src fo cf dr S M H tc i fs)

theorem withStore_eq (rows : List (ChangeId × List Flag)) (st : FState) (S : List (Change R)) :
    withStore rows st S = itemsWithC rows st S := by
  unfold withStore itemsWithC
  simp only [landingPrepared_eq, landingCached_eq, landing_eq, ResolveDrops.dropped_eq]

def items (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  withStore rows st (Forge.Thin.storeOfT st)

theorem items_eq (rows : List (ChangeId × List Flag)) (st : FState) :
    items rows st = itemsC rows st := withStore_eq rows st _

def extra (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st _ c _ => resolveExtraOf now ws ids (items (Agent.ResolveThin.extendRows st m rows) st) c

theorem extra_eq (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    extra rows m now ws ids = ResolveReach.resolveExtra rows m now ws ids := by
  unfold extra ResolveReach.resolveExtra
  funext st S c r
  rw [items_eq, Agent.ResolveThin.extendRows_eq, ← ResolveReach.extendRows_eq]

def retryExtra (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st _ c _ => resolveExtraOf now ws ids (items rows st) c

theorem retryExtra_eq (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (ids : List String) :
    retryExtra rows now ws ids = resolveExtraR rows now ws ids := by
  unfold retryExtra resolveExtraR
  funext st S c r
  rw [items_eq]

#print axioms reach_reverse
#print axioms items_eq
end Mochi.Impl.Agent.ResolveItems
