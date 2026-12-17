import Mochi.Foot.LocalQueryRefresh
import Mochi.Foot.EverydayIndexed
import Mochi.Foot.RetreatTab
import Mochi.Foot.RefreshFlatPlan

/-! # C27-R-mapped-refresh: the once-per-view index on the mapped refresh path

A mapped refresh reads each live file's line graph separately, once per
consumer: `snapshotObjRd` for the workspace snapshot its report needs, then
`undecidedRd` on both views, then the whole-view comparison (`changed`,
`dropViewB`, `keptEditsB`, `moved`, the hunks). On a production clone that is
the whole of its time (C31-G7: 93-115 s against 21-25 s loaded).

The index that removes the repetition is the one the land path already has,
`TabI`: a change's live files' line ids.

* `buildFlatTab R i` builds it from the reader in one pass, and
  `LocalFlatRead.build_exact` says its entries are what the reader answers at
  `i` -- `Exact` is a statement about the reader alone, with no premise about a
  loaded state, a cache or a frame. So a table for **any** base can be had.
* The daemon already holds one for the published change (`FootRuntime.flat`),
  under `TabIFor st tab`; `exact_of_OK` turns that contract into the same
  `Exact`, so when the workspace's base is that change nothing is built at all.

`LocalQueryRefresh.flatPlan` already serves both views of a clean one-head
refresh from two such tables (`LocalRefreshViews`, the local route). This file
puts that route on the mapped daemon's refresh planner, by mirroring the six
definitions between `EverydayIndexed.plan` and `RefreshRd.tryPlan` that a
refresh passes through. Each mirror is proved equal to the definition it
replaces -- `tryPlanTab_none_eq` with no premise at all, and the rest under
exactly the contracts their callers already carry.
-/
namespace Mochi.Foot.RefreshRetreat
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
set_option maxHeartbeats 1000000

/-! ## The two tables a clean one-head refresh needs -/

/-- The daemon's published table is right for this reader too: its contract
`TabI.OK st` and `flatFileRd_eq` give exactly `Exact`. -/
theorem exact_of_OK {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (t : TabI) (hok : t.OK st) : LocalFlatRead.Exact R t := by
  intro f ids hf
  have h1 : readFlat R (baseGetRd R (some t.c) (fileKey f)).asLines = flatFileRd R t.c f := rfl
  rw [h1, flatFileRd_eq I hR]
  exact hok f ids hf

/-- A table for change `i`: the one already in hand if it is for `i`; else that
one moved back to `i` when every change between them has one dependency and the
key cache says what they wrote (`retreat`); else one pass over `i`'s live files.
A refresh of a workspace already at the published change reads nothing at all,
one whose main has moved reads only the files the changes in between wrote, and
anything else -- a merge in the window above all -- reads the base view once. -/
def baseTabOf (tab : Option TabI) (cache : KeyCache) (R : Rd) (i : Nat) : TabI :=
  match tab with
  | some t =>
    if t.c == i then t
    else
      match retreat cache R i with
      | some fr => if fr.last == t.c then retreatTab R fr.writes t i else buildFlatTab R i
      | none => buildFlatTab R i
  | none => buildFlatTab R i

theorem baseTabOf_exact {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (i : Nat) :
    LocalFlatRead.Exact R (baseTabOf tab cache R i) := by
  unfold baseTabOf
  cases tab with
  | none => exact LocalFlatRead.build_exact R i
  | some t =>
    dsimp only
    split
    · exact exact_of_OK I hR t (ht t rfl)
    · cases hfr : retreat cache R i with
      | none => exact LocalFlatRead.build_exact R i
      | some fr =>
        dsimp only
        split
        · next hlast =>
          refine exact_of_OK I hR _ (retreatTab_ok I hR (ht t rfl) fr.writes i ?_)
          intro q hq
          have := retreat_sound hl I hR cache hc i fr hfr q hq
          rw [← eq_of_beq hlast]
          exact this
        · exact LocalFlatRead.build_exact R i

theorem baseTabOf_c (tab : Option TabI) (cache : KeyCache) (R : Rd) (i : Nat) :
    (baseTabOf tab cache R i).c = i := by
  unfold baseTabOf
  cases tab with
  | none => rfl
  | some t =>
    dsimp only
    split
    · next hc => exact eq_of_beq hc
    · cases hfr : retreat cache R i with
      | none => rfl
      | some fr => dsimp only; split <;> rfl

#print axioms exact_of_OK
#print axioms baseTabOf_exact
#print axioms baseTabOf_c

/-! ## `RefreshRd.tryPlan`, served from those tables -/

/-- The clean one-head route, from a table per view. The tables need only be
exact for this reader (`LocalFlatRead.Exact`). -/
theorem flat_tryPlan (tn th : TabI) (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (n h : Nat)
    (etn : LocalFlatRead.Exact R tn) (eth : LocalFlatRead.Exact R th)
    (hb : Base.parse inp.base.toList = some (.change n))
    (hf : frontierRd R = [h])
    (hn : undecidedRd R (some n) [] = []) (hh : undecidedRd R (some h) [] = []) :
    LocalQueryRefresh.flatPlan tn th R rows now ws json inp n h
      = RefreshRd.tryPlan R rows now ws json inp := by
  rw [LocalQueryRefresh.flatPlan_eq _ _ _ _ _ _ _ _ _ _ etn eth,
    LocalQueryRefresh.singlePlan_eq R rows now ws json inp n h hb hf hn hh,
    RefreshByteViews.tryPlan_eq]

/-- Every other shape keeps the existing route. -/
theorem route_tryPlan (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (n : Nat)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base.toList = some (.change n))
    (hm : R.main.contains n = true) :
    RefreshRd.routeAll R rows {PreviewRd.replyInput inp with now} inp.files json ws n
      = RefreshRd.tryPlan R rows now ws json inp := by
  simp only [RefreshRd.tryPlan, hd, hb, hm, Bool.false_eq_true, ite_false, Bool.not_true]

/-- `RefreshRd.tryPlan`, with the clean one-head case served from one table per
view instead of one line-graph read per file per consumer. -/
def tryPlanTab (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) : Option Plan :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if !R.main.contains n then none else
    match frontierRd R with
    | [h] =>
      let tn := baseTabOf tab cache R n
      -- A workspace whose base is already the head reads ONE view, not two: the
      -- two tables and the two undecided scans are then the same computation, and
      -- each pass over a production view costs seconds (C31-G7). `mochi refresh`
      -- on an up-to-date workspace is the common case, so it is worth the branch.
      if n == h then
        if (undecidedTab (some tn) R (some n) []).isEmpty then
          LocalQueryRefresh.flatPlan tn tn R rows now ws json inp n h
        else RefreshRd.routeAll R rows {PreviewRd.replyInput inp with now} inp.files json ws n
      else
        let th := baseTabOf tab cache R h
        if (undecidedTab (some tn) R (some n) []).isEmpty &&
            (undecidedTab (some th) R (some h) []).isEmpty then
          LocalQueryRefresh.flatPlan tn th R rows now ws json inp n h
        else RefreshRd.routeAll R rows {PreviewRd.replyInput inp with now} inp.files json ws n
    | _ => RefreshRd.routeAll R rows {PreviewRd.replyInput inp with now} inp.files json ws n
  | _ => none

theorem tryPlanTab_eq_of (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag))
    (now : Nat) (ws : String) (json : Bool) (inp : InputB)
    (ex : ∀ i, LocalFlatRead.Exact R (baseTabOf tab cache R i)) :
    tryPlanTab tab cache R rows now ws json inp = RefreshRd.tryPlan R rows now ws json inp := by
  unfold tryPlanTab
  split
  · next hd => simp only [RefreshRd.tryPlan, hd, ite_true]
  · next hd =>
    have hd' : (splitPath (wsDir ws)).contains ".mochi" = false := Bool.eq_false_iff.2 hd
    cases hb : Base.parse inp.base.toList with
    | none => simp only [RefreshRd.tryPlan, hd', Bool.false_eq_true, ite_false, hb]
    | some b =>
      cases b with
      | head ds => simp only [RefreshRd.tryPlan, hd', Bool.false_eq_true, ite_false, hb]
      | change n =>
        dsimp only
        split
        · next hm =>
          simp only [RefreshRd.tryPlan, hd', Bool.false_eq_true, ite_false, hb, hm, ite_true]
        · next hm =>
          have hm' : R.main.contains n = true := by simpa using hm
          cases hfr : frontierRd R with
          | nil => exact route_tryPlan R rows now ws json inp n hd' hb hm'
          | cons h hs =>
            cases hs with
            | cons k ks => exact route_tryPlan R rows now ws json inp n hd' hb hm'
            | nil =>
              dsimp only
              have base : undecidedTab (some (baseTabOf tab cache R n)) R (some n) [] = [] →
                  undecidedRd R (some n) [] = [] := by
                intro he
                rw [← LocalRefreshViews.undecided_eq (baseTabOf tab cache R n) R (ex n) n, he]
              split
              · next hsame =>
                have hnh : n = h := eq_of_beq hsame
                subst hnh
                split
                · next hclean =>
                  have hn := base (List.isEmpty_iff.1 hclean)
                  exact flat_tryPlan _ _ R rows now ws json inp n n (ex n) (ex n) hb hfr hn hn
                · exact route_tryPlan R rows now ws json inp n hd' hb hm'
              · split
                · next hclean =>
                  have hcl : (undecidedTab (some (baseTabOf tab cache R n)) R (some n) []).isEmpty = true ∧
                      (undecidedTab (some (baseTabOf tab cache R h)) R (some h) []).isEmpty = true := by
                    simpa only [Bool.and_eq_true] using hclean
                  have hn := base (List.isEmpty_iff.1 hcl.1)
                  have hh : undecidedRd R (some h) [] = [] := by
                    rw [← LocalRefreshViews.undecided_eq (baseTabOf tab cache R h) R (ex h) h]
                    exact List.isEmpty_iff.1 hcl.2
                  exact flat_tryPlan _ _ R rows now ws json inp n h (ex n) (ex h) hb hfr hn hh
                · exact route_tryPlan R rows now ws json inp n hd' hb hm'

/-- **With no table in hand the route needs no premise at all**: `buildFlatTab`
is exact for every reader and every change. -/
theorem tryPlanTab_none_eq (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (now : Nat) (ws : String) (json : Bool) (inp : InputB) :
    tryPlanTab none cache R rows now ws json inp = RefreshRd.tryPlan R rows now ws json inp :=
  tryPlanTab_eq_of none cache R rows now ws json inp (fun i => LocalFlatRead.build_exact R i)

/-- With the daemon's published table, under the contract its holder carries. -/
theorem tryPlanTab_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag))
    (now : Nat) (ws : String) (json : Bool) (inp : InputB) :
    tryPlanTab tab cache R rows now ws json inp = RefreshRd.tryPlan R rows now ws json inp :=
  tryPlanTab_eq_of tab cache R rows now ws json inp
    (fun i => baseTabOf_exact hl I hR tab ht cache hc i)

#print axioms tryPlanTab_none_eq
#print axioms tryPlanTab_eq

/-! ## The planners a refresh passes through on the way to `tryPlan`

Each is the definition it replaces with exactly one call changed. -/

/-- `rrPlanCached`, through the table route. -/
def rrPlanTab (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd) (req : ReqB) : Option Plan :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then tryPlanTab tab cache R rs now ws j inp else none
  | _, _ => none

theorem rrPlanTab_eq_of (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd) (req : ReqB)
    (he : ∀ rs ws j inp, tryPlanTab tab cache R rs now ws j inp = RefreshRd.tryPlan R rs now ws j inp) :
    rrPlanTab tab cache prov rows now R req = rrPlanCached cache prov rows now R req := by
  unfold rrPlanTab rrPlanCached
  cases rows with
  | none => cases req <;> rfl
  | some rs =>
    cases req with
    | other q => rfl
    | agent cmd inp =>
      cases cmd <;> try rfl
      case refresh ws j => simp only [he]

/-- `planRRFCached`, through `rrPlanTab`. -/
def planRRFTab (tab : Option TabI) (cache : KeyCache) (_reply : PreviewRd.ReplyFn) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts => actionsPlan acts
    | none =>
      match rrPlanTab tab cache prov rows now R req with
      | some p => p
      | none =>
        match rrActionsCached cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem planRRFTab_eq_of (tab : Option TabI) (cache : KeyCache) (reply : PreviewRd.ReplyFn)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd)
    (req : ReqB) (S : SnapB)
    (he : ∀ rs ws j inp, tryPlanTab tab cache R rs now ws j inp = RefreshRd.tryPlan R rs now ws j inp) :
    planRRFTab tab cache reply prov rows now R req S =
      planRRFCached cache reply prov rows now R req S := by
  unfold planRRFTab planRRFCached
  cases req with
  | other q => rfl
  | agent cmd inp =>
    cases hearly : RefreshRd.early R cmd inp.base.toList with
    | some acts => simp only [hearly]
    | none => simp only [hearly, rrPlanTab_eq_of tab cache prov rows now R _ he]; rfl

#print axioms rrPlanTab_eq_of
#print axioms planRRFTab_eq_of

/-- `planRefreshCached`, through `planRRFTab`. -/
def planRefreshTab (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd, req with
  | .ok D, .agent (.refresh _ _) inp =>
    let E := refreshReadStore D inp
    RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
      (Thunk.mk fun _ => RdMachine.guardStateHash S)
      (planRRFTab tab cache replyF prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩)
  | _, _ => RdMachine.planMemoKeys cache prov rows now req S

theorem planRefreshTab_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planRefreshTab tab cache prov rows now req S =
      RdMachine.planRefreshCached cache prov rows now req S := by
  unfold planRefreshTab RdMachine.planRefreshCached
  cases hr : S.rd with
  | error e => cases req <;> simp only [hr]
  | ok D =>
    cases req with
    | other q => simp only [hr]
    | agent cmd inp =>
      cases cmd <;> try (solve | simp only [hr])
      case refresh ws j =>
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          have hb : S.bytes = T.bytes := by
            simp only [RdMachine.SnapF.bytes,SnapT.bytes,h.1,h.2.1]
          have hl : FState.loadB S.bytes S.l = .ok st := by
            rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
          simp only [hr, refreshReadStore_eq (I st hs) hd,
            planRRFTab_eq_of tab cache replyF prov rows now D.reads _ _
              (fun rs ws' j' inp' =>
                tryPlanTab_eq hl (I st hs) hd.reads tab (ht st hs) cache (hc D hr)
                  rs now ws' j' inp')]

/-- `planRefreshRowsCached`, through `planRefreshTab`. -/
def planRefreshRowsTab (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd, rows, req with
  | .ok D, none, .agent (.refresh ws _) _ =>
    if !hasWorkspaceCached cache D.reads (wsId ws) then
      match cachedFrontier cache D.reads with
      | [_] => planRefreshTab tab cache prov (some []) now req S
      | _ => planRefreshTab tab cache prov rows now req S
    else planRefreshTab tab cache prov rows now req S
  | _, _, _ => planRefreshTab tab cache prov rows now req S

theorem planRefreshRowsTab_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planRefreshRowsTab tab cache prov rows now req S =
      RdMachine.planRefreshRowsCached cache prov rows now req S := by
  have hp : ∀ r, planRefreshTab tab cache prov r now req S =
      RdMachine.planRefreshCached cache prov r now req S :=
    fun r => planRefreshTab_eq tab cache prov r now req S T h I hc ht
  unfold planRefreshRowsTab RdMachine.planRefreshRowsCached
  cases hr : S.rd with
  | error e => cases rows <;> cases req <;> simp only [hr, hp]
  | ok D =>
    cases rows with
    | some rs => cases req <;> simp only [hr, hp]
    | none =>
      cases req with
      | other q => simp only [hr, hp]
      | agent cmd inp =>
        cases cmd <;> try (solve | simp only [hr, hp])
        case refresh ws j =>
          simp only [hr]
          split
          · cases hf : cachedFrontier cache D.reads with
            | nil => simp only [hf, hp]
            | cons a as =>
              cases as with
              | nil => simp only [hf, hp]
              | cons b bs => simp only [hf, hp]
          · simp only [hp]

/-- `planRefreshFramed`, through `planRefreshRowsTab`. -/
@[noinline] def planRefreshFramedTab (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh ..) _ =>
    let next := {S with rd := S.rd.map fun D =>
      {D with reads := framedSnapshotReader cache (memoHeads D.reads)}}
    planRefreshRowsTab tab cache prov rows now req next
  | _ => planRefreshRowsTab tab cache prov rows now req S

theorem planRefreshFramedTab_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planRefreshFramedTab tab cache prov rows now req S =
      RdMachine.planRefreshFramed cache prov rows now req S := by
  have he : ({S with rd := S.rd.map fun D =>
      {D with reads := framedSnapshotReader cache (memoHeads D.reads)}} : RdMachine.SnapF) = S := by
    have hd := h.2.2.2.1
    cases hr : S.rd with
    | error e =>
      simp only [hr,Except.map]
      cases S; cases hr; rfl
    | ok D =>
      cases hs : T.st with
      | error e => rw [hr,hs] at hd; exact hd.elim
      | ok st =>
        rw [hr,hs] at hd
        have hb : S.bytes = T.bytes := by
          simp only [RdMachine.SnapF.bytes,SnapT.bytes,h.1,h.2.1]
        have hl : FState.loadB S.bytes S.l = .ok st := by rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
        have hD : ({D with reads := framedSnapshotReader cache (memoHeads D.reads)} : StoreRd) = D := by
          rw [memoHeads_eq,framedSnapshotReader_eq hl (I st hs) hd.reads cache (hc D hr)]
        simp only [hr,Except.map,hD]
        cases S; cases hr; rfl
  unfold planRefreshFramedTab RdMachine.planRefreshFramed
  cases req with
  | other q => exact planRefreshRowsTab_eq tab cache prov rows now _ S T h I hc ht
  | agent cmd inp =>
    cases cmd <;>
      try (solve | exact planRefreshRowsTab_eq tab cache prov rows now _ S T h I hc ht)
    case refresh ws j =>
      rw [he]
      exact planRefreshRowsTab_eq tab cache prov rows now _ S T h I hc ht

#print axioms planRefreshTab_eq
#print axioms planRefreshRowsTab_eq
#print axioms planRefreshFramedTab_eq

/-! ## The mapped planner

`EverydayIndexed.plan` is the mapped daemon's read planner. A refresh goes
through it to `planRefreshFramed` (`everyday_refresh_route` below), so the arm
here is that route with `planRefreshFramedTab` in place of
`planRefreshFramed`, on the same text-prefetched snapshot
(`LandTextCache.snapshot`, whose reader answers `R.text` either way). Every
other request is `EverydayIndexed.plan` itself. -/
@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh ..) _ =>
    planRefreshFramedTab tab cache prov rows now req (LandTextCache.snapshot tab S)
  | _ => EverydayIndexed.plan tab cache prov rows now req S

/-- **The arm above is the route.** For a refresh, every planner between
`EverydayIndexed.plan` and `planRefreshFramed` delegates: `CheckoutMerge.route`
declines the command, and each of the others keeps its own work for a land or a
resolve. The one thing they do is `LandTextCache`'s text prefetch, which the arm
above keeps. (`plan_sound` does not use this; it is here so the shape of the arm
is checked and not merely asserted.) -/
theorem everyday_refresh_route (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (ws : String) (j : Bool)
    (inp : InputB) (S : RdMachine.SnapF) :
    EverydayIndexed.plan tab cache prov rows now (.agent (.refresh ws j) inp) S =
      RdMachine.planRefreshFramed cache prov rows now (.agent (.refresh ws j) inp)
        (LandTextCache.snapshot tab S) := by
  cases hr : S.rd with
  | error e =>
    simp only [EverydayIndexed.plan, EverydayPlan.plan, CheckoutMerge.plan,
      ResolveEveryday.plan, CheckoutNumbered.nativePlan, CheckoutNumbered.plan,
      LandTextCache.plan, LandTreeMemo.plan, ReplyTabPlan.plan, MappedWritePlan.plan,
      UFlatRetry.plan, PatchFlatLand.plan, RdMachine.planBoundedReads,
      RdMachine.planResolveSharedAdmission, RdMachine.planResolveIndexed,
      RdMachine.planTableLandKeysU, RdMachine.planTableLandU, LandTextCache.snapshot, hr,
      Except.map, isLand, Bool.false_eq_true, ite_false]
  | ok D =>
    simp only [EverydayIndexed.plan, EverydayPlan.plan, CheckoutMerge.plan,
      ResolveEveryday.plan, CheckoutNumbered.nativePlan, CheckoutNumbered.plan,
      LandTextCache.plan, LandTreeMemo.plan, ReplyTabPlan.plan, MappedWritePlan.plan,
      UFlatRetry.plan, PatchFlatLand.plan, RdMachine.planBoundedReads,
      RdMachine.planResolveSharedAdmission, RdMachine.planResolveIndexed,
      RdMachine.planTableLandKeysU, RdMachine.planTableLandU, LandTextCache.snapshot, hr,
      Except.map, CheckoutMerge.route, isLand, Bool.false_eq_true, ite_false]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  unfold plan
  cases req with
  | other q => exact EverydayIndexed.plan_sound tab cache prov rows now _ S T h I hc ht
  | agent cmd inp =>
    cases cmd <;>
      try (solve | exact EverydayIndexed.plan_sound tab cache prov rows now _ S T h I hc ht)
    case refresh ws j =>
      rw [LandTextCache.snapshot_eq,
        planRefreshFramedTab_eq tab cache prov rows now _ S T h I hc ht,
        RdMachine.mkOfGTU_nonland prov rows now (.agent (.refresh ws j) inp) T rfl]
      exact RdMachine.planRefreshFramed_sound cache prov rows now _ S T h I hc

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = EverydayIndexed.plan tab cache prov rows now req S := by
  rw [plan_sound tab cache prov rows now req S T h I hc ht,
    EverydayIndexed.plan_sound tab cache prov rows now req S T h I hc ht]

/-- Keep the optimized planner as a versioned extension of the original
public interface. The load, reader, cache and table contracts are unchanged. -/
theorem plan_eq_original (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RefreshFlat.plan tab cache prov rows now req S := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht,
    RefreshFlat.plan_eq tab cache prov rows now req S T h I hc ht]

#print axioms plan_eq_original

#print axioms everyday_refresh_route
#print axioms plan_sound
#print axioms plan_eq
end Mochi.Foot.RefreshRetreat
