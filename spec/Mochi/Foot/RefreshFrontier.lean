import Mochi.Foot.LocalRefreshPair
import Mochi.Foot.RefreshConflictView

/-! Mapped refresh can query an empty merge just like a landed change.
The preview extends the exact source and the compact reader separately.
Only the exact source supplies the load witness and the file history. -/
namespace Mochi.Foot.RefreshFrontier
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

/-- Use the lenient scan's inode set even when strict tree flattening fails.
A missing line document still falls back to the reader. -/
def files (N : Rd) (i : Nat) : List Nat :=
  let ops := (readSnap N i treePath).treeOps.toList
  (liveFiles ops (lenientTree ops)).map (·.1)

@[noinline] def pair (cache : KeyCache) (R N : Rd) (n h : Nat) : TabI × TabI :=
  LocalRefreshPair.build (LocalRefreshPair.materialShared cache R N n h) n h
    (files N n) (files N h)

theorem pair_exact {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op) (n h : Nat) :
    LocalFlatRead.Exact (reader g R) (pair cache R (reader g R) n h).1 ∧
      LocalFlatRead.Exact (reader g R) (pair cache R (reader g R) n h).2 :=
  LocalRefreshPair.build_exact _ _ n h _ _ (fun f =>
    (LocalRefreshPair.materialShared_eq cache R (reader g R) n h f).trans
      (LocalRefreshPair.material_eq hl I hr cache hc g n h f))

private theorem check_map (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (us uh n h) (u v w : WorkspaceB) :
    HistoricalRefresh.check eqB us uh
      ((baseGetRd (reader g R) (some n)) treePath).treeOps.toList
      ((baseGetRd (reader g R) (some h)) treePath).treeOps.toList u v w =
    HistoricalRefresh.check eqB us uh
      ((baseGetRd R (some n)) treePath).treeOps.toList
      ((baseGetRd R (some h)) treePath).treeOps.toList u v w := by
  have A := base_keeps V (some n)
  have B := base_keeps V (some h)
  simp only [HistoricalRefresh.check, HistoricalRefresh.allowed, HistoricalRefresh.independent,
    TreeReadMap.baseGet, get_treeOps, Mochi.Forge.HeadTree.flatten_map A,
    Mochi.Forge.HeadTree.flatten_map B, TreeRefreshMap.recreated g _ _ A A,
    TreeRefreshMap.liveKeys g _ A, TreeRefreshMap.liveKeys g _ B,
    TreePastCut.modeOf_map A, TreePastCut.modeOf_map B]

theorem conflicted (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp files json ws n h us uh) :
    RefreshRd.readConflicted (reader g R) inp files json ws n h us uh =
      RefreshRd.readConflicted R inp files json ws n h us uh := by
  simp only [RefreshRd.readConflicted, RefreshRd.readConflictedWith, Thunk.get,
    HistoricalRefresh.checkPaths_proposed, check_map g R V, viewAny g R V, TreeRefreshMap.moved g R V,
    TreeQueryRefresh.refreshMarkRead g R V]

/-- Keep the merge actions inside the original reply transformation.
The clean branch already knows that the target needs no conflict sides. -/
@[noinline] def views (N : Rd) (tabs : TabI × TabI) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (n h : Nat)
    (finish : List Action → List Action) : Option Plan :=
  let us := undecidedTab (some tabs.1) N (some n) []
  let uh := undecidedTab (some tabs.2) N (some h) []
  if !us.isEmpty || !uh.isEmpty then
    some (RefreshRd.readPlan N inp files ws n h
      (finish (RefreshRd.readConflicted N inp files json ws n h us uh)))
  else
    (LocalRefreshViews.singleClean tabs.1 tabs.2 N rows inp files json ws n h).map
      fun ys => actionsPlan (finish ys)

theorem views_eq {R : Rd} {st : FState} (I : st.Inv) (hr : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) {limit : Nat} (hlim : limit ≤ st.nextId)
    (H : TreePastSafe.ReadsSafe index limit R)
    (B : TreePastSafe.KeyBound index limit) (tabs : TabI × TabI)
    (ht : LocalFlatRead.Exact (reader (TreePastSafe.retain index) R) tabs.1 ∧
      LocalFlatRead.Exact (reader (TreePastSafe.retain index) R) tabs.2)
    (rows inp files json ws n h finish) :
    views (reader (TreePastSafe.retain index) R) tabs rows inp files json ws n h finish =
      (RefreshByteViews.singleAny R rows inp files json ws n h).map fun ys =>
        RefreshRd.readPlan R inp files ws n h (finish ys) := by
  have V := TreePastSafe.valid H
  simp only [views,LocalRefreshViews.undecided_eq _ _ ht.1,LocalRefreshViews.undecided_eq _ _ ht.2,
    TreeQueryRefresh.undecided _ R V,LocalRefreshViews.singleClean_eq _ _ _ _ _ _ _ _ _ _ ht.1 ht.2,
    TreeQueryRefresh.singleClean I hr index hlim H B,conflicted _ R V,
    TreeQueryRefresh.readPlan _ R V,RefreshByteViews.singleAny]
  split
  · rfl
  · next hc =>
    have hh : undecidedRd R (some h) [] = [] := by
      simp only [Bool.or_eq_true,Bool.not_eq_true,not_or] at hc
      exact List.isEmpty_iff.mp (by simpa using hc.2)
    simp only [LocalQueryRefresh.readPlan_clean R inp files ws n h hh]

/-- A resolved target needs no second graph scan to attach conflict sides. -/
def finishPlan (uh : List (Nat × List String)) (N : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (n h : Nat) (acts : List Action) : Plan :=
  if uh.isEmpty then actionsPlan acts
  else RefreshRd.readPlan N inp files ws n h acts

theorem finishPlan_eq (t : TabI) (N : Rd) (ht : LocalFlatRead.Exact N t)
    (inp files ws n h acts) :
    finishPlan (undecidedTab (some t) N (some h) []) N inp files ws n h acts = RefreshRd.readPlan N inp files ws n h acts := by
  unfold finishPlan
  rw [LocalRefreshViews.undecided_eq t N ht]
  split
  · next hh => exact (LocalQueryRefresh.readPlan_clean N inp files ws n h (List.isEmpty_iff.mp hh) acts).symm
  · rfl

/-- Only the conflict path needs first-side workspaces. Delay the head
view until admission needs it. Both views share the side dependency data. -/
@[noinline] def cachedViews (cache : KeyCache) (N : Rd) (tabs : TabI × TabI)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : Nat)
    (finish : List Action → List Action) : Option Plan :=
  let us := undecidedTab (some tabs.1) N (some n) []
  let uh := undecidedTab (some tabs.2) N (some h) []
  if !us.isEmpty || !uh.isEmpty then
    let side := (RefreshConflictView.sides cache N).get
    let acts := RefreshRd.readConflictedWith N inp files json ws n h us uh
      (fun _ => RefreshConflictView.files tabs.1 N n side)
      (fun _ => RefreshConflictView.files tabs.2 N h side)
    some (finishPlan uh N inp files ws n h (finish acts))
  else
    (LocalRefreshViews.singleCleanWith tabs.1 tabs.2 N rows inp files json ws n h cache).map
      fun ys => actionsPlan (finish ys)

theorem cachedViews_eq (cache : KeyCache) (N : Rd) (hc : cache.Valid N)
    (tabs : TabI × TabI) (ht : LocalFlatRead.Exact N tabs.1 ∧ LocalFlatRead.Exact N tabs.2)
    (rows inp files json ws n h finish) :
    cachedViews cache N tabs rows inp files json ws n h finish =
      views N tabs rows inp files json ws n h finish := by
  simp only [cachedViews,views,
    LocalRefreshViews.singleClean_indexed _ _ _ _ _ _ _ _ _ _ ht.1 ht.2 cache hc,
    LocalRefreshViews.singleClean_eq _ _ _ _ _ _ _ _ _ _ ht.1 ht.2,finishPlan_eq _ _ ht.2,RefreshConflictView.sides_eq cache N hc,
    RefreshConflictView.files_eq _ _ ht.1,RefreshConflictView.files_eq _ _ ht.2,
    RefreshRd.readConflicted] <;> rfl

#print axioms cachedViews_eq

/-- One cached frontier supplies both the dispatch and the ordered parents. -/
@[noinline] def route (get : Nat → Nat → TabI × TabI) (cache : KeyCache) (R N : Rd)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n : Nat) : Option Plan :=
  let ds := cachedFrontier cache R
  match ds with
  | [h] => cachedViews cache N (get n h) rows inp files j ws n h id
  | _ =>
    let o := ReplyRd.mergeOn R ds ⟨wsId ws,"merge heads"⟩
    if PreviewRd.mergeBlocked R o then none else
    let A := WriteTreeMemo.reader (PreviewRd.result N o) o.id
    let tabs := pair (cache.add o) (PreviewRd.result R o) A n o.id
    cachedViews (cache.add o) A tabs rows inp files j ws n o.id (mergeThen j (PreviewRd.landActions o none))

theorem route_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId R)
    (B : TreePastSafe.KeyBound index st.nextId) (get : Nat → Nat → TabI × TabI)
    (ht : ∀ n h, LocalFlatRead.Exact (reader (TreePastSafe.retain index) R) (get n h).1 ∧
      LocalFlatRead.Exact (reader (TreePastSafe.retain index) R) (get n h).2)
    (rows inp files j ws n) :
    route get cache R (reader (TreePastSafe.retain index) R) rows inp files j ws n =
      RefreshByteViews.routeAll R rows inp files j ws n := by
  let o := PreviewRd.mergeObj R (wsId ws) "merge heads"
  have hf : ∀ e ∈ o.edits, st.nextId ≤ e.id := hr.nextId ▸ (ReplyRd.mergeOn_ids R _ _).1
  have fixed := TreePastSafe.fresh_fixed (R := R) B hf
  have hd : cachedFrontier cache R = frontierRd R := cachedFrontier_eq cache R hc
  have multi :
      (if PreviewRd.mergeBlocked R o then none else
        let A := WriteTreeMemo.reader (PreviewRd.result (reader (TreePastSafe.retain index) R) o) o.id
        cachedViews (cache.add o) A (pair (cache.add o) (PreviewRd.result R o) A n o.id) rows inp files j ws n o.id
          (mergeThen j (PreviewRd.landActions o none))) =
      (if PreviewRd.mergeBlocked R o then none else
        (RefreshByteViews.singleAny (PreviewRd.result R o) rows inp files j ws n o.id).map
          fun ys => RefreshRd.readPlan (PreviewRd.result R o) inp files ws n o.id
            (mergeThen j (PreviewRd.landActions o none) ys)) := by
    split
    · rfl
    · next h =>
      obtain ⟨u,_,ha,iu,_,ob',lb',hu⟩ := PreviewRd.merge_exists hl I hr (wsId ws) "merge heads"
        (PreviewRd.mergeBlocked_false (Bool.eq_false_iff.mpr h)).1
      have hn : st.nextId ≤ u.nextId := by
        have hmax : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
          intro l
          induction l with
          | nil => exact Nat.le_refl
          | cons b l ih => exact fun a => Nat.le_trans (Nat.le_max_left a b) (ih (max a b))
        rw [← ha.nextId, ← hr.nextId]
        change R.nextId ≤ (FState.idsOf o).foldl max (R.nextId - 1) + 1
        have := hmax (FState.idsOf o) (R.nextId - 1)
        omega
      have HS : TreePastSafe.ReadsSafe index st.nextId (PreviewRd.result R o) :=
        TreePastSafe.after_safe H o (TreePastSafe.fresh_safe (R := R) B hf) _ _
      simp only [WriteTreeMemo.reader_eq,TreeReadMap.result _ (TreePastSafe.retain_id index) R o fixed]
      have hcache : (cache.add o).Valid (reader (TreePastSafe.retain index) (PreviewRd.result R o)) :=
        cache.add_result_valid R hc o
      rw [cachedViews_eq _ _ hcache _ (pair_exact hu iu ha _ (cache.add_result_valid R hc o) _ _ _)]
      exact views_eq iu ha index hn HS B _
        (pair_exact hu iu ha _ (cache.add_result_valid R hc o) _ _ _) _ _ _ _ _ _ _ _
  simp only [route,hd,RefreshByteViews.routeAll]
  cases hx : frontierRd R with
  | nil => simp only [o,PreviewRd.mergeObj,hx] at multi ⊢; exact multi
  | cons h ds =>
    cases ds with
    | nil =>
      have hcache : cache.Valid (reader (TreePastSafe.retain index) R) := hc
      simp only [cachedViews_eq _ _ hcache _ (ht n h)]
      exact views_eq I hr index (Nat.le_refl _) H B _ (ht n h) _ _ _ _ _ _ _ id
    | cons _ _ => simp only [o,PreviewRd.mergeObj,hx] at multi ⊢; exact multi

def tryPlan (get : Nat → Nat → TabI × TabI) (cache : KeyCache) (R N : Rd)
    (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (json : Bool)
    (inp : InputB) : Option Plan :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if !R.main.contains n then none else
    route get cache R N rows {PreviewRd.replyInput inp with now} inp.files json ws n
  | _ => none

/-- Admission and all declining cases retain the exact store. -/
@[noinline] def refresh (get : Nat → Nat → TabI × TabI) (cache : KeyCache) (N : Rd)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (S : RdMachine.SnapF) (D : StoreRd) : Plan :=
  let req := ReqB.agent (.refresh ws json) inp
  let fallback := Thunk.mk fun _ => LocalRefreshResolveStream.inner cache prov rows now req S
  match rows with
  | none => fallback.get
  | some rs =>
    if prov && cachedGate cache D.reads then
      match RefreshRd.early D.reads (.refresh ws json) inp.base.toList with
      | some _ => fallback.get
      | none =>
        match tryPlan get cache D.reads N rs now ws json inp with
        | none => fallback.get
        | some p =>
          if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
          else LocalLand.inner none cache prov rows now req S
    else fallback.get

theorem refresh_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hd : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId D.reads)
    (B : TreePastSafe.KeyBound index st.nextId) (get : Nat → Nat → TabI × TabI)
    (ht : ∀ n h, LocalFlatRead.Exact (reader (TreePastSafe.retain index) D.reads) (get n h).1 ∧
      LocalFlatRead.Exact (reader (TreePastSafe.retain index) D.reads) (get n h).2)
    (prov rows now ws json inp S) (hs : RdMachine.SnapF.rd S = .ok D) :
    refresh get cache (reader (TreePastSafe.retain index) D.reads) prov rows now ws json inp S D =
      LocalRefreshResolveStream.inner cache prov rows now (.agent (.refresh ws json) inp) S := by
  cases rows with
  | none => rfl
  | some rs =>
    have ht' : tryPlan get cache D.reads (reader (TreePastSafe.retain index) D.reads) rs now ws json inp =
        RefreshByteViews.tryPlan D.reads rs now ws json inp := by
      simp only [tryPlan,RefreshByteViews.tryPlan,route_eq hl I hd.reads cache hc index H B get ht]
      rfl
    simp only [refresh,ht']
    split
    · next hg =>
      cases he : RefreshRd.early D.reads (.refresh ws json) inp.base.toList with
      | some _ => rfl
      | none =>
        cases hp : RefreshByteViews.tryPlan D.reads rs now ws json inp with
        | none => rfl
        | some p =>
          have hold : LocalResolveKeys.plan cache prov (some rs) now D.reads
              (.agent (.refresh ws json) inp) ⟨S.bytes,S.l,.ok default⟩ = p := by
            simp only [LocalResolveKeys.plan,he,RefreshByteViews.rrPlan,hg,ite_true,hp]
          simp only [LocalRefreshResolveStream.inner,hs,LocalRefreshResolveStream.attempt,
            refreshReadStore_eq I hd inp,hold]
    · rfl

#print axioms route_eq
#print axioms refresh_eq
end Mochi.Foot.RefreshFrontier

