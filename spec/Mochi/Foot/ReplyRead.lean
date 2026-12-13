import Mochi.Foot.Iface
import Mochi.Hot.DeclReadsV
import Mochi.Impl.Fast.FunctionalFlat

/-! Read-side primitives for the landing reply. No full state is constructed. -/
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Flattening reads only the serial run's op ids, not its ancestor relation. -/
theorem ordFold_eq (E E' : Env) : ∀ (ids : List Nat) (s : FL.OrdSt),
    (∀ i ∈ ids, E.ops[i]? = E'.ops[i]?) →
    ids.foldlM (FL.ordStep E) s = ids.foldlM (FL.ordStep E') s
  | [], _, _ => rfl
  | i :: ids, s, h => by
    simp only [List.foldlM_cons]
    have hi : FL.ordStep E s i = FL.ordStep E' s i := by
      unfold FL.ordStep; rw [h i List.mem_cons_self]
    rw [hi]
    cases FL.ordStep E' s i with
    | none => rfl
    | some s' => exact ordFold_eq E E' ids s' (fun j hj => h j (List.mem_cons_of_mem i hj))

theorem flatten_ops_eq (E E' : Env) (s : FL)
    (h : ∀ i ∈ s.ops, E.ops[i]? = E'.ops[i]?) : FL.flatten E s = FL.flatten E' s := by
  have ho : FL.order E s = FL.order E' s := by
    unfold FL.order; rw [ordFold_eq E E' s.ops {} h]
  unfold FL.flatten; rw [ho]

def flat (R : Rd) (s : FL) : Option (List Nat) :=
  FL.flatten ⟨KeyEnv.buildMap R.op s.ops, {}⟩ s

def flatFunctional (R : Rd) (s : FL) : Option (List Nat) := FL.flatRead R.op s

@[csimp] theorem flat_eq_functional : @flat = @flatFunctional := by
  funext R s
  exact (FL.flatRead_eq R.op ⟨KeyEnv.buildMap R.op s.ops,{}⟩ s
    (fun i hi => (KeyEnv.buildMap_mem R.op hi).symm)).symm

theorem flat_eq {R : Rd} {st : FState} (h : R.Agrees st) (s : FL) :
    flat R s = FL.flatten st.env s := by
  apply flatten_ops_eq
  intro i hi
  exact (KeyEnv.buildMap_mem R.op hi).trans (h.op i)

def snap (R : Rd) (i : ChangeId) (p : Path) : FRC :=
  if R.main.contains i then R.snap i p else FRC.empty p

theorem snap_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (i : ChangeId) (p : Path) :
    snap R i p = st.snapAt i p := by
  unfold snap; rw [h.main]
  by_cases hi : i ∈ st.main.toList
  · have hc : st.main.contains i = true := by simpa using hi
    rw [hc]; exact h.snap i hi p
  · have hc : st.main.contains i = false := by simpa using hi
    rw [hc]
    symm
    apply FState.snapAt_none
    cases hs : st.snaps.contains i
    · rfl
    · exact False.elim (hi (I.snapKeys i hs))

structure View where
  tree : List Tree.Op
  lines : Nat → Option (List (Nat × Bytes))

def ofView (v : FView) : View := ⟨(v.get treePath).treeOps.toList, v.fileLines⟩

def view (R : Rd) (base : Option ChangeId) : View :=
  let get := match base with | none => R.head | some i => snap R i
  ⟨(get treePath).treeOps.toList, fun f => do
    let ids ← flat R (get (fileKey f)).asLines
    ids.mapM fun x => (R.text x).map fun b => (x, b.toList)⟩

theorem view_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (base : Option ChangeId) :
    view R base = ofView (match base with | none => st.headView | some i => st.changeView i) := by
  have hg : (match base with | none => R.head | some i => snap R i) =
      (match base with | none => st.head.get | some i => st.snapAt i) := by
    cases base with
    | none => exact funext h.head
    | some i => exact funext (snap_eq h I i)
  unfold view; rw [hg]
  cases base <;> simp only [ofView, FState.headView, FState.changeView, FView.fileLines]
  all_goals
    congr 1
    funext f
    rw [flat_eq h]
    congr 1
    funext ids
    congr 1
    funext x
    rw [h.text x]

/-- A logical store used only in refinement lemmas; consumers fuse its scans. -/
def store (R : Rd) : List (Change Mochi.Impl.R) :=
  R.storeOrder.toList.filterMap fun i => (R.obj i).map Mochi.Forge.Thin.expandT

theorem store_eq {R : Rd} {st : FState} (h : R.Agrees st) : store R = Mochi.Forge.Thin.storeOfT st := by
  unfold store Mochi.Forge.Thin.storeOfT
  rw [h.storeOrder]
  congr 1
  funext i
  rw [h.obj i]



def livePairs (v : View) : List (Tree.Inode × List String) :=
  let tops := v.tree
  match TreeK.flatten ⟨tops⟩ with
  | none => []
  | some t => liveFiles tops t


theorem livePairs_ofView (v : FView) :
    livePairs (ofView v) = Agent.livePairs v := rfl

def declsV (v : View) : List Search.Decl :=
  (livePairs v).flatMap fun (f, p) =>
    if Search.isLeanPath p then ((v.lines f).map (Search.fileDecls p)).getD [] else []


theorem declsV_ofView (v : FView) :
    declsV (ofView v) = Agent.declsV v := rfl

def linesOfV (v : View) (p : List String) : List (Nat × Bytes) :=
  ((livePairs v).findSome? fun (f, q) => if q == p then v.lines f else none).getD []


theorem linesOfV_ofView (v : FView) (p : List String) :
    linesOfV (ofView v) p = Agent.linesOfV v p := rfl

def declReadsV (v : View) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  let t := touched c
  let ds := declsV v
  let da := ds.toArray
  let byLast := Search.groupByLast da
  let idx := List.range ds.length
  let written := idx.filter fun i => ((ds[i]?).map fun d => d.ids.any (· ∈ t)).getD false
  let used := (written.flatMap (Search.Index.usesIn da byLast)).eraseDups.filter (· ∉ written)
  let linesOf (p : List String) : List (Nat × Bytes) := linesOfV v p
  (written.filterMap fun i => ds[i]?.map fun d => (span d.path d.ids).map (·, nameStr d.name)).flatten ++
    (used.filterMap fun j => ds[j]?.map fun e =>
      (span e.path (if isThmKind e.kind then stmtIds (linesOf e.path) e else e.ids)).map (·, nameStr e.name)).flatten


theorem declReadsV_ofView (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    declReadsV (ofView v) c span = Agent.declReadsV v c span := rfl

def fileAt (v : View) (p : List String) : Option (List Bytes) :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => none
  | some t => match (liveFiles v.tree t).find? (·.2 == p) with
    | none => none
    | some (f, _) => (v.lines f).map (·.map (·.2))

def contentLines (lines : Nat → Option (List (Nat × Bytes))) (f : Nat) : Option (List Bytes) :=
  (lines f).map (·.map (·.2))

def replyCache (v : View) : FileCache :=
  let fs := Thunk.mk fun _ => match TreeK.flatten ⟨v.tree⟩ with
    | none => []
    | some t => liveFiles v.tree t
  ⟨fs, PathCache.contents fs (contentLines v.lines)⟩

theorem replyCache_lookup (v : View) : (replyCache v).lookup = fileAt v := by
  funext p
  simp only [replyCache, FileCache.lookup, PathCache.contents_eq, Thunk.get, fileAt, contentLines]
  cases TreeK.flatten ⟨v.tree⟩ with
  | none => rfl
  | some t =>
    dsimp only
    cases (liveFiles v.tree t).find? (·.2 == p) <;> rfl

def lazyCache (v : Thunk View) : FileCache :=
  let c := Thunk.mk fun _ => replyCache v.get
  ⟨Thunk.mk (fun _ => c.get.paths.get), Thunk.mk (fun _ => c.get.values.get)⟩

theorem lazyCache_lookup (v : Thunk View) : (lazyCache v).lookup = fileAt v.get := by
  unfold lazyCache FileCache.lookup PathCache.lookup
  simp only [Thunk.get]
  exact replyCache_lookup v.get


theorem fileAt_ofView (v : FView) (p : List String) :
    fileAt (ofView v) p = Agent.fileAt v p := rfl

def spanTab (v : View) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    List (List String × Thunk (Option (List Nat) × List Nat)) :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t =>
    let past := (S.filter fun d => d.id == c.id || P d.id).map fun d => groupEdits d.edits
    (liveFiles v.tree t).map fun (f, p) =>
      (p, Thunk.mk fun _ => spanPrep (past.flatMap fun g => lopsIn g (fileKey f)))

theorem spanTab_ofView (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    spanTab (ofView (st.changeView c.id)) S c P = spanTabH st S c P := rfl

def src (R : Rd) (S : List (Change Mochi.Impl.R)) : Mochi.Forge.Repo.Src :=
  ⟨S, R.main.toList, fun f => flat R (R.head (fileKey f)).asLines,
    (R.head treePath).treeOps.toList, fun x => (R.text x).map (·.toList)⟩

theorem src_eq {R : Rd} {st : FState} (h : R.Agrees st) (S : List (Change Mochi.Impl.R)) :
    src R S = srcWith st S := by
  unfold src srcWith
  simp only [h.main, h.head, h.text, flat_eq h]

def pastQ (R : Rd) (c : ChangeId) : Option (Std.HashSet ChangeId) :=
  let deps := fun i => ((R.obj i).map (·.deps)).getD []
  if ordGo deps {} R.storeOrder.toList then some (pastOf deps R.storeOrder.toList c) else none

theorem pastQ_eq {R : Rd} {st : FState} (h : R.Agrees st) (c : ChangeId) :
    pastQ R c = Agent.pastQ st (ordOK st) c := by
  have hd : (fun i => ((R.obj i).map (·.deps)).getD []) = depsOf st := by
    funext i; simp only [h.obj]; rfl
  simp only [pastQ, hd, h.storeOrder, Agent.pastQ, ordOK]
  rfl

def inPast (R : Rd) (S : List (Change Mochi.Impl.R)) (c : ChangeId)
    (q : Option (Std.HashSet ChangeId)) : ChangeId → Bool :=
  match q with | some s => s.contains | none => reachB (depPairs S) c

theorem inPast_eq {R : Rd} {st : FState} (h : R.Agrees st) (c : ChangeId)
    (q : Option (Std.HashSet ChangeId)) :
    inPast R (store R) c q = inPastQ st c q := by
  unfold inPast inPastQ
  rw [store_eq h]
  cases q <;> rfl

def inMainBut (R : Rd) (c i : ChangeId) : Bool :=
  (Std.HashSet.ofList R.main.toList).contains i && i != c

theorem inMainBut_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (c : ChangeId) :
    inMainBut R c = Agent.inMainBut st c := by
  funext i
  unfold inMainBut Agent.inMainBut
  rw [h.main, Std.HashSet.contains_ofList]
  have hm : st.mainSet.contains i = decide (i ∈ st.main.toList) := by
    apply Bool.eq_iff_iff.2
    simpa using I.mainSet i
  rw [hm]
  congr 1
  apply Bool.eq_iff_iff.2
  simp

def sides (R : Rd) (f : Nat) : List (ChangeId × Bytes) :=
  let S := store R
  let ws := (S.filter fun c => decide (c.id ∈ R.main.toList) && decide (fileKey f ∈ c.writes)).map (·.id)
  let top := ws.filter fun i => ws.all fun j => j == i || !reachB (depPairs S) j i
  top.filterMap fun i => ((view R (some i)).lines f).map fun ls => (i, joinLines (ls.map (·.2)))

theorem sides_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv) (f : Nat) :
    sides R f = Agent.sides st f := by
  rw [sides_eq_sidesT]
  unfold sides sidesT
  simp only [store_eq h, h.main, view_eq h I, ofView, mainOf]
  rfl

def reportHunks (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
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
        let sd := sides R f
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
def reportHunksM (R : Rd) (src : Mochi.Forge.Repo.Src) (c : Change Mochi.Impl.R) (r : Report) :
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
        let sd := sides R f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, Report.hunks a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

@[csimp] theorem reportHunks_eq_M : @reportHunks = @reportHunksM := by
  funext R src c r
  unfold reportHunksM
  simp only [lazyCache_lookup, Thunk.get] <;> rfl



theorem reportHunks_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (S : List (Change Mochi.Impl.R)) (c : Change Mochi.Impl.R) (r : Report) :
    reportHunks R (src R S) c r = Agent.reportHunks st (srcWith st S) c r := by
  unfold reportHunks Agent.reportHunks
  simp only [src_eq h, view_eq h I, fileAt_ofView, sides_eq h I]
  rfl

theorem reportHunks_src_eq {R : Rd} {st : FState} (h : R.Agrees st) (I : st.Inv)
    (S : List (Change Mochi.Impl.R)) (c : Change Mochi.Impl.R) (r : Report) :
    reportHunks R (srcWith st S) c r = Agent.reportHunks st (srcWith st S) c r := by
  rw [← src_eq h S]
  exact (reportHunks_eq h I S c r).trans (congrArg (fun s => Agent.reportHunks st s c r) (src_eq h S).symm)

theorem inPast_full_eq (R : Rd) (st : FState) (c : ChangeId)
    (q : Option (Std.HashSet ChangeId)) :
    inPast R (Mochi.Forge.Thin.storeOfT st) c q = inPastQ st c q := by
  cases q <;> rfl

end Mochi.Foot.ReplyRd
