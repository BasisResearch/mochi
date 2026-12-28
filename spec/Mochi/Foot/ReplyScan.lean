import Mochi.Foot.ReplyRead

/-! Fused consumers of compact reads. Each scan decodes one change at a time;
its result contains only the requested metadata, ids or witnesses. -/
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Json

/-- Filter-map a logical thin store without materializing its change list. -/
def scan {α : Type} (R : Rd) (f : Change Mochi.Impl.R → Option α) : List α :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).bind fun o => f (Mochi.Forge.Thin.expandT o)

/-- Reject on the stored id BEFORE expanding. `scan` applies `f` to
`expandT o`, so every change in the store has its whole edit list mapped and
allocated before `f` is allowed to say it wanted none of them. A predicate
that rejects on the id alone -- which is what the landing report's ancestor
test is, and it rejects nearly every change in the store, since a landing's
base is usually near the head -- still paid for all of them. -/
def scanOn {α : Type} (R : Rd) (keep : ChangeId → Bool) (f : Change Mochi.Impl.R → Option α) :
    List α :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).bind fun o =>
    if keep o.id then f (Mochi.Forge.Thin.expandT o) else none

theorem scanOn_eq {α : Type} (R : Rd) (keep : ChangeId → Bool)
    (f : Change Mochi.Impl.R → Option α) :
    scanOn R keep f = scan R (fun c => if keep c.id then f c else none) := by
  unfold scanOn scan
  congr 1

theorem scan_eq {α : Type} (R : Rd) (f : Change Mochi.Impl.R → Option α) :
    scan R f = (store R).filterMap f := by
  simp only [scan, store, List.filterMap_filterMap]
  congr 1
  funext i
  cases R.obj i <;> rfl

/-- Flat-map the logical store with the compact object discarded per change. -/
def flatScan {α : Type} (R : Rd) (f : Change Mochi.Impl.R → List α) : List α :=
  R.storeOrder.toList.flatMap fun i => match R.obj i with
    | none => []
    | some o => f (Mochi.Forge.Thin.expandT o)

theorem flatScan_eq {α : Type} (R : Rd) (f : Change Mochi.Impl.R → List α) :
    flatScan R f = (store R).flatMap f := by
  unfold flatScan store
  induction R.storeOrder.toList with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    cases R.obj i <;> simp_all

def anyScan (R : Rd) (f : Change Mochi.Impl.R → Bool) : Bool :=
  R.storeOrder.toList.any fun i => ((R.obj i).map fun o => f (Mochi.Forge.Thin.expandT o)).getD false

theorem anyScan_eq (R : Rd) (f : Change Mochi.Impl.R → Bool) :
    anyScan R f = (store R).any f := by
  unfold anyScan store
  induction R.storeOrder.toList with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.any_cons, List.filterMap_cons]
    cases R.obj i <;> simp_all

def findScan (R : Rd) (p : Change Mochi.Impl.R → Bool) : Option (Change Mochi.Impl.R) :=
  R.storeOrder.toList.findSome? fun i => (R.obj i).bind fun o =>
    let c := Mochi.Forge.Thin.expandT o
    if p c then some c else none

theorem findScan_eq (R : Rd) (p : Change Mochi.Impl.R → Bool) :
    findScan R p = (store R).find? p := by
  unfold findScan store
  induction R.storeOrder.toList with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.findSome?_cons, List.filterMap_cons]
    cases ho : R.obj i with
    | none => simpa using ih
    | some o =>
      simp only [Option.bind_some, Option.map_some, List.find?_cons]
      cases hp : p (Mochi.Forge.Thin.expandT o) <;> simp_all

def edges (R : Rd) : List (ChangeId × ChangeId) := flatScan R fun c => c.deps.map (c.id, ·)

theorem edges_eq (R : Rd) : edges R = depPairs (store R) := flatScan_eq R _

/-- The same dep edges, read straight off the compact objects. `edges` goes
through `flatScan`, so every change in the store is put through `expandT`,
which maps its whole edit list -- all of it discarded, because only `deps` and
`id` are read off the result. The dep edges are wanted on about ten paths (the
conflicts stream, resolve, dropped-edit queries, file-at, the cold rows and
the landing report's staleness), and each of them paid for that. -/
def depEdges (R : Rd) : List (ChangeId × ChangeId) :=
  R.storeOrder.toList.flatMap fun i => match R.obj i with
    | none => []
    | some o => o.deps.map (o.id, ·)

theorem depEdges_eq (R : Rd) : depEdges R = edges R := by
  unfold depEdges edges flatScan
  congr 1

@[csimp] theorem edges_eq_dep : @edges = @depEdges := funext fun R => (depEdges_eq R).symm

def agent (R : Rd) (i : ChangeId) : String :=
  ((findScan R (·.id == i)).map (·.info.agent)).getD ""

theorem agent_eq (R : Rd) (i : ChangeId) : agent R i = agentOf (store R) i := by
  simp only [agent, agentOf, findScan_eq]

def label (R : Rd) (i : ChangeId) : String :=
  match findScan R (·.id == i) with
  | some c => s!"change {i} (by {c.info.agent}{if c.info.intent.isEmpty then "" else ": " ++ c.info.intent})"
  | none => s!"change {i}"

theorem label_eq (R : Rd) (i : ChangeId) : label R i = changeLabel (store R) i := by
  simp only [label, changeLabel, findScan_eq]
  rfl

def witnesses (R : Rd) (inM : ChangeId → Bool) (c : Change Mochi.Impl.R) (P : ChangeId → Bool)
    (rs : List (Nat × String)) : List (ChangeId × List String) :=
  scan R fun d =>
    if inM d.id && d.id != c.id && !P d.id then
      let t := touched d
      match (rs.filter fun (x, _) => x ∈ t).map (·.2) |>.eraseDups with
      | [] => none
      | ds => some (d.id, ds)
    else none

theorem witnesses_eq (R : Rd) (inM : ChangeId → Bool) (c : Change Mochi.Impl.R)
    (P : ChangeId → Bool) (rs : List (Nat × String)) :
    witnesses R inM c P rs = declWitnessesH (store R) inM c P rs := by
  rw [witnesses, scan_eq]
  unfold declWitnessesH
  rw [List.filterMap_filter]
  rfl



def reportLines (src : Mochi.Forge.Repo.Src) (R2 : Rd) (r : Report) : List Action :=
  [say s!"flags: {showFlags r.flags}\n"] ++
  r.staleBy.map (fun (i, ps) =>
    say s!"stale: {label R2 i} wrote {", ".intercalate (ps.map (showKey src))}, which this change read without seeing it\n") ++
  r.conflicts.map fun p => say s!"conflicted: {showKey src p}\n"


theorem reportLines_eq (R2 : Rd) (src : Mochi.Forge.Repo.Src) (r : Report) :
    reportLines src R2 r = Agent.reportLines src (store R2) r := by
  simp only [reportLines, label_eq, agent_eq]
  rfl

def staleJ (src : Mochi.Forge.Repo.Src) (R2 : Rd) (wit : List (ChangeId × List Path)) : J :=
  .arr (wit.map fun (i, ps) => .obj [("change", .num i), ("workspace", .str (agent R2 i)),
    ("paths", .arr (ps.map fun p => .str (showKey src p)))])


theorem staleJ_eq (R2 : Rd) (src : Mochi.Forge.Repo.Src) (wit : List (ChangeId × List Path)) :
    staleJ src R2 wit = Agent.staleJ src (store R2) wit := by
  simp only [staleJ, label_eq, agent_eq]
  rfl

def reportJ (src : Mochi.Forge.Repo.Src) (R2 : Rd) (c : Change R) (r : Report) : List (String × J) :=
  [("change", .num c.id), ("flags", .arr (r.flags.map fun f => .str (flagName f))),
   ("stale", staleJ src R2 r.staleBy),
   ("conflicts", .arr (r.conflicts.map fun p => .str (showKey src p))),
   ("reads", .arr (c.reads.map fun p => .str (showKey src p)))]


theorem reportJ_eq (R2 : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    reportJ src R2 c r = Agent.reportJ src (store R2) c r := by
  simp only [reportJ, label_eq, agent_eq, staleJ_eq]
  rfl

def landEvents (now : Nat) (ws : String) (src : Mochi.Forge.Repo.Src) (R2 : Rd) (c : Change R) (r : Report) :
    List Action :=
  [event now "land" (("workspace", .str ws) :: reportJ src R2 c r)] ++
  (r.flags.filter (· != .clean)).map (fun f => event now "flag"
    [("workspace", .str ws), ("change", .num c.id), ("flag", .str (flagName f)),
     ("stale", if f == .stale then staleJ src R2 r.staleBy else .arr [])]) ++
  r.conflicts.map fun p => event now "conflict"
    [("workspace", .str ws), ("change", .num c.id), ("path", .str (showKey src p))]


theorem landEvents_eq (R2 : Rd) (now : Nat) (ws : String) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    landEvents now ws src R2 c r = Agent.landEvents now ws src (store R2) c r := by
  simp only [landEvents, label_eq, agent_eq, reportJ_eq, staleJ_eq]
  rfl

/-- The source's store field is not read by these presentation functions. -/
theorem showKey_store (R2 : Rd) (S T : List (Change Mochi.Impl.R)) (p : Path) :
    showKey (src R2 S) p = showKey (src R2 T) p := rfl

theorem pathOrInode_store (R2 : Rd) (S T : List (Change Mochi.Impl.R)) (f : Nat) :
    pathOrInode (src R2 S) f = pathOrInode (src R2 T) f := rfl

theorem keyPath_store (R2 : Rd) (S T : List (Change Mochi.Impl.R)) (p : Path) :
    keyPath (src R2 S) p = keyPath (src R2 T) p := rfl

theorem flatMap_filter_ite {α β : Type} (p : α → Bool) (g : α → List β) (L : List α) :
    L.flatMap (fun a => if p a then g a else []) = (L.filter p).flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases ha : p a <;> simp [ha, ih]

def written (R2 : Rd) (q : Nat → Bool) : List Nat :=
  let ms := Std.HashSet.ofList R2.main.toList
  dedupH (flatScan R2 fun c => if ms.contains c.id then (c.writes.filterMap keyInode).filter q else [])

theorem written_eq (R2 : Rd) (q : Nat → Bool) :
    written R2 q = writtenInodesF (src R2 (store R2)) q := by
  unfold written writtenInodesF landedF
  dsimp only
  rw [flatScan_eq]
  simp only [src]
  exact congrArg Agent.dedupH (flatMap_filter_ite _ _ _)

/-- Deduplicate before applying the request predicate; each inode is tested once. -/
def writtenLate (R : Rd) (q : Nat → Bool) : List Nat :=
  let ms := Std.HashSet.ofList R.main.toList
  (dedupH (flatScan R fun c => if ms.contains c.id then c.writes.filterMap keyInode else [])).filter q

theorem writtenLate_eq (R : Rd) (q : Nat → Bool) : writtenLate R q = written R q := by
  have htrue (xs : List Nat) : xs.filter (fun _ => true) = xs := by
    induction xs <;> simp_all
  have ht : writtenLate R q = (written R (fun _ => true)).filter q := by
    simp only [writtenLate, written, htrue]
  rw [ht, written_eq, ← writtenInodesF_eq]
  simp only [htrue]
  rw [writtenInodesF_eq]
  exact (written_eq R q).symm


@[csimp] theorem written_eq_late : @written = @writtenLate := by
  funext R q
  exact (writtenLate_eq R q).symm

def settled (R2 : Rd) (f : Nat) (c : Change Mochi.Impl.R) : Bool :=
  let ms := Std.HashSet.ofList R2.main.toList
  let es := edges R2
  anyScan R2 fun d => ms.contains d.id &&
    ((removesB d f || (resolvedIds d).contains s!"F{f}") && reachB es d.id c.id)

theorem settled_eq (R2 : Rd) (f : Nat) (c : Change Mochi.Impl.R) :
    settled R2 f c = (landedF (src R2 (store R2))).any (settlesH (src R2 (store R2)) f c) := by
  unfold settled landedF settlesH
  rw [anyScan_eq, edges_eq]
  simp only [src, List.any_filter]

def droppedBy (R2 : Rd) (f : Nat) : List ChangeId :=
  let ms := Std.HashSet.ofList R2.main.toList
  scan R2 fun c => if ms.contains c.id && decide (fileKey f ∈ c.writes) && !settled R2 f c
    then some c.id else none

theorem droppedBy_eq (R2 : Rd) (f : Nat) :
    droppedBy R2 f = droppedByF (src R2 (store R2)) f := by
  unfold droppedBy droppedByF
  dsimp only
  rw [scan_eq, ← List.filterMap_eq_map']
  rw [List.filterMap_filter]
  unfold landedF
  dsimp only [src]
  rw [List.filterMap_filter]
  simp only [settled_eq, landedF, src]
  congr 1
  funext c
  simp only [Bool.and_eq_true]
  split <;> rename_i h
  · rcases h with ⟨⟨ha, hb⟩, hc⟩
    simp only [ha, hb, hc, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, false_and, and_false]
  · by_cases ha : (Std.HashSet.ofList R2.main.toList).contains c.id = true
    · by_cases hb : decide (fileKey f ∈ c.writes) = true
      · have hc : (!(List.filter (fun d => (Std.HashSet.ofList R2.main.toList).contains d.id) (store R2)).any
            (settlesH (src R2 (store R2)) f c)) = false := by
          cases he : (!(List.filter (fun d => (Std.HashSet.ofList R2.main.toList).contains d.id) (store R2)).any
              (settlesH (src R2 (store R2)) f c))
          · rfl
          · exact False.elim (h ⟨⟨ha, hb⟩, he⟩)
        dsimp only [src] at hc
        simp only [ha, hb, hc, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, true_and, and_true, false_and, and_false]
      · simp only [ha, hb, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, Bool.not_eq_true, true_and, and_true, false_and, and_false]
    · simp only [ha, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, Bool.not_eq_true, true_and, and_true, false_and, and_false]

/-- Cache each possible removal/resolution past as data outside the writer scan. -/
def droppedQueries (R : Rd) (f : Nat) : List (Nat × Option (Std.HashSet Nat)) :=
  let ms := Std.HashSet.ofList R.main.toList
  let es := edges R
  let ids := scan R fun d => if ms.contains d.id && (removesB d f || (resolvedIds d).contains s!"F{f}")
    then some d.id else none
  let adj := adjOf es
  ids.map (sidePast adj (R.storeOrder.size+1))

theorem droppedQueries_any (R : Rd) (f : Nat) (c : Change Mochi.Impl.R) :
    ((droppedQueries R f).any fun q => sideHas (edges R) q c.id) = settled R f c := by
  simp only [droppedQueries, settled, List.any_map, Function.comp_def, sideHas_eq, reachA_eq,
    scan_eq, List.any_filterMap, anyScan_eq]
  apply congrArg (fun p => (store R).any p)
  funext d
  cases hm : (Std.HashSet.ofList R.main.toList).contains d.id <;>
    cases hh : (removesB d f || (resolvedIds d).contains s!"F{f}") <;> simp [hm,hh]

def droppedByCached (R : Rd) (f : Nat) : List ChangeId :=
  let ms := Std.HashSet.ofList R.main.toList
  let qs := droppedQueries R f
  let es := edges R
  scan R fun c => if ms.contains c.id && decide (fileKey f ∈ c.writes) &&
    !(qs.any fun q => sideHas es q c.id) then some c.id else none

theorem droppedByCached_eq (R : Rd) (f : Nat) : droppedByCached R f = droppedBy R f := by
  simp only [droppedByCached, droppedBy, droppedQueries_any]

@[csimp] theorem droppedBy_eq_cached : @droppedBy = @droppedByCached := by
  funext R f
  exact (droppedByCached_eq R f).symm

def droppedOn (R2 : Rd) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  (written R2 q).filterMap fun f =>
    if gone (src R2 []) f then match droppedBy R2 f with
      | [] => none
      | cs => some (f, cs)
    else none

theorem droppedOn_eq (R2 : Rd) (q : Nat → Bool) :
    droppedOn R2 q = Agent.droppedOn (src R2 (store R2)) q := by
  rw [droppedOn_eq_F]
  unfold droppedOn droppedOnF
  rw [written_eq]
  simp only [droppedBy_eq]
  rfl



def spanTabScan (R2 : Rd) (v : View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t =>
    (liveFiles v.tree t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (flatScan R2 fun d =>
        if d.id == c.id || P d.id then lopsIn (groupEdits d.edits) (fileKey f) else []))

theorem spanTabScan_eq (R2 : Rd) (v : View) (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    spanTabScan R2 v c P = spanTab v (store R2) c P := by
  unfold spanTabScan spanTab
  simp only [flatScan_eq, flatMap_filter_ite, List.flatMap_map]
  rfl

def idsWhere (R2 : Rd) (p : Change Mochi.Impl.R → Bool) : List ChangeId :=
  scan R2 fun c => if p c then some c.id else none

theorem idsWhere_eq (R2 : Rd) (p : Change Mochi.Impl.R → Bool) :
    idsWhere R2 p = ((store R2).filter p).map (·.id) := by
  unfold idsWhere
  rw [scan_eq, ← List.filterMap_eq_map', List.filterMap_filter]

def sidesScan (R2 : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let ws := idsWhere R2 fun c => decide (c.id ∈ R2.main.toList) && decide (fileKey f ∈ c.writes)
  let es := edges R2
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB es j i
  top.filterMap fun i => ((view R2 (some i)).lines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sidesScan_eq (R2 : Rd) (f : Nat) : sidesScan R2 f = sides R2 f := by
  unfold sidesScan sides
  simp only [idsWhere_eq, edges_eq]

def reportHunksScan (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := view R (some c.id)
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← fileAt wv p
    let b ← fileAt (view R none) p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sidesScan R f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => fileAt wv p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

/-- Reuse each view's lazy path/content index across the loop. -/
def reportHunksScanM (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
    List (List String × String) × List (List String × ChangeId × String) :=
  let wv := view R (some c.id)
  let wc := lazyCache (Thunk.mk fun _ => wv)
  let hc := lazyCache (Thunk.mk fun _ => view R none)
  let confPaths := (r.conflicts.filterMap (keyPath src)).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap (keyPath src)).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← wc.lookup p
    let b ← hc.lookup p
    if a == b then none else some (p, Report.hunks a b)
  let sideH := r.conflicts.flatMap fun k => match k, keyPath src k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sidesScan R f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

@[csimp] theorem reportHunksScan_eq_M : @reportHunksScan = @reportHunksScanM := by
  funext R src c r
  unfold reportHunksScanM
  simp only [lazyCache_lookup, Thunk.get] <;> rfl




theorem reportHunksScan_eq (R2 : Rd) (c : Change Mochi.Impl.R) (r : Report) :
    reportHunksScan R2 (src R2 []) c r = reportHunks R2 (src R2 (store R2)) c r := by
  have hk : keyPath (src R2 []) = keyPath (src R2 (store R2)) :=
    funext (keyPath_store R2 [] (store R2))
  unfold reportHunksScan reportHunks
  simp only [sidesScan_eq, hk]
  rfl

def inPastScan (R2 : Rd) (c : ChangeId) (q : Option (Std.HashSet ChangeId)) : ChangeId → Bool :=
  match q with | some s => s.contains | none => reachB (edges R2) c

theorem inPastScan_eq (R2 : Rd) (c : ChangeId) (q : Option (Std.HashSet ChangeId)) :
    inPastScan R2 c q = inPast R2 (store R2) c q := by
  unfold inPastScan inPast
  rw [edges_eq]
  rfl



theorem label_eq_fun (R2 : Rd) : label R2 = changeLabel (store R2) := funext (label_eq R2)
theorem agent_eq_fun (R2 : Rd) : agent R2 = agentOf (store R2) := funext (agent_eq R2)

theorem reportHunksScan_src_eq {R2 : Rd} {st : FState} (h : R2.Agrees st) (I : st.Inv)
    (c : Change Mochi.Impl.R) (r : Report) :
    reportHunksScan R2 (srcWith st []) c r =
      Agent.reportHunks st (srcWith st (Mochi.Forge.Thin.storeOfT st)) c r := by
  have h0 := reportHunksScan_eq R2 c r
  simp only [src_eq h, store_eq h] at h0
  exact h0.trans (reportHunks_src_eq h I _ c r)

end Mochi.Foot.ReplyRd
