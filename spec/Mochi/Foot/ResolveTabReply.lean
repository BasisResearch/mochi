import Mochi.Foot.ResolveIndexed
import Mochi.Foot.ReplyTabPlan
import Mochi.Foot.ResolveKnownFiles

/-! Resolve uses the existing thin report and certified flat reply view.
The post-preview table certificate is derived from the original append proof. -/
set_option maxHeartbeats 2000000
namespace Mochi.Foot.ResolveTabReply
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem callback_thin (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (ids : List String)
    (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) (A : Rd) :
    NativeThin.ExtraThin (ResolveIndexed.callback cache R rows inp files json ws ids gr fc un mg A) := by
  intro c r
  rfl

def landResult (tab : Option TabI) (cache : KeyCache) (A : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (_h : ∀ R, NativeThin.ExtraThin (extra R)) : List Action :=
  noOut json (PreviewRd.landActions o on) ++
    (match NativeThin.report cache A o.id with
     | .error e => failA json e
     | .ok (c,r) => ReplyTabPlan.replyDirect tab cache A inp json ws dir o.id (extra A) dropped false c r)

theorem landResult_eq (tab : Option TabI) {A : Rd} {st : FState}
    (I : st.Inv) (hA : A.Agrees st) (ht : TabIFor st tab)
    (cache o inp json ws dir on dropped extra h) :
    landResult tab cache A o inp json ws dir on dropped extra h =
      PreviewRd.landResultKeys cache A o inp json ws dir on dropped extra := by
  rw [← NativeThin.landResult_eq cache A o inp json ws dir on dropped extra h]
  simp only [landResult,NativeThin.landResult,ReplyTabPlan.replyDirect_eq tab I hA ht]
  rfl

/-- **The baseline definition, kept under a stable name** (POLICY-A, Kiran 2026-12-23);
`checked` below is proved equal to it by `checked_eq_stock`. -/
def checked_stock (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : KeyCache → PreviewRd.ReadCallback)
    (hthin : ∀ ca A, NativeThin.ExtraThin (extra ca A)) : Option (List Action) :=
  let pr := P4TabRead.on tab R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab R {} (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let post := PreparedAdvance.afterFast tab added R A
  let acts := landResult post added A o inp json ws dir on pr.2 (extra added) (hthin added)
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if StrictRetryTab.find post added A ag it b files == some (some o.id) then some acts else none
  else none

/-- The same result, saying WHICH of its six `none` exits is taken.
WHY HERE. This is the last thing `ResolveTabReply.acts` calls, and the markers one level up
proved the decline happens inside it: on production's conflicted head `acts` passes its retry
lookup in 0 s, spends 17 s and 563 MB here, and returns `none`, so `rrPlan` falls through to
`reloadPlanHash` -- 153 s of a 172 s plan and the 13,460-13,736 MB child peak. Two of these
exits are the ones to watch: the strict frame equality (`xs == xr && ys == yr`), which
demands the fast path produce EXACTLY one object and two records, and the round-trip retry
check, which walks main a second time. -/
def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : KeyCache → PreviewRd.ReadCallback)
    (hthin : ∀ ca A, NativeThin.ExtraThin (extra ca A)) : Option (List Action) :=
  let pr := P4TabRead.on tab R files on
  if !wfB (mkWorkspaceB pr.1).paths then
    dbg_trace "mochid: resolve checked: none -- workspace paths are not well formed"
    none
  else
  if on.any (fun i => !R.main.contains i) then
    dbg_trace "mochid: resolve checked: none -- the base is not on main"
    none
  else
  let o := SnapshotArrays.snapshot tab R {} (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then
    dbg_trace "mochid: resolve checked: none -- this object is already in the store (a replay)"
    none
  else
  let A := PreviewRd.result R o
  let added := cache.add o
  let post := PreparedAdvance.afterFast tab added R A
  let acts := landResult post added A o inp json ws dir on pr.2 (extra added) (hthin added)
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    dbg_trace "mochid: resolve checked: frames match"
    -- Bound once and used in both the test and the marker: computing `modeOpsRd` walks the
    -- live files, and it is part of the 17 s this function spends before declining, so it
    -- must not be evaluated twice. A `let` is zeta-reducible, so the equality to the stock
    -- body is unaffected.
    -- C31-R-modeedits: the guard is the EDITED set, the one the landing emits; the raw
    -- proposals are still printed beside it because the gap between them is the diagnosis.
    let mops := PreviewRd.modeEditsRd A inp
    if !mops.isEmpty then
      -- PROBE (C31-R-modeedits): the LANDING emits `modeEditsRd`, not `modeOpsRd`
      -- (`modeEditsRd_eq : modeEditsRd A inp = landingModes u inp`), and `editedModes` filters
      -- the raw proposals against the tree at the WORKSPACE'S OWN BASE. This guard tests the
      -- unfiltered set, so it may be refusing the fast path over proposals the landing would
      -- discard. Print both counts and let the measurement say.
      dbg_trace s!"mochid: resolve checked: none -- {mops.length} EDITED mode op(s) of {(PreviewRd.modeOpsRd A inp).length} proposed, modes_sent={inp.modes.isSome} edited=[{String.intercalate ", " (mops.map fun o => s!"{o.1}->{repr o.2.2.2}")}]"
      none
    else
    if StrictRetryTab.find post added A ag it b files == some (some o.id) then
      dbg_trace s!"mochid: resolve checked: ANSWERED acts={acts.length}"
      some acts
    else
      dbg_trace "mochid: resolve checked: none -- the round-trip retry check did not find this change"
      none
  else
    dbg_trace s!"mochid: resolve checked: none -- frames differ (obj {xs.length}/{xr.length} log {ys.length}/{yr.length} acts={acts.length})"
    none

/-- **The same result.** `dbg_trace` is `dbgTrace`, which is `fun _ f => f ()`. -/
theorem checked_apply_stock (tab cache R inp json ws dir files b on ag it rd extra hthin) :
    checked tab cache R inp json ws dir files b on ag it rd extra hthin
      = checked_stock tab cache R inp json ws dir files b on ag it rd extra hthin := by
  unfold checked checked_stock dbgTrace
  rfl

theorem checked_eq_stock : @checked = @checked_stock := by
  funext tab cache R inp json ws dir files b on ag it rd extra hthin
  exact checked_apply_stock tab cache R inp json ws dir files b on ag it rd extra hthin


theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp json ws dir files b on ag it rd) (extra : KeyCache → PreviewRd.ReadCallback)
    (hthin : ∀ ca A, NativeThin.ExtraThin (extra ca A)) :
    checked tab cache R inp json ws dir files b on ag it rd extra hthin =
      ResolveIndexed.checked tab cache R inp json ws dir files b on ag it rd extra := by
  rw [checked_apply_stock]
  unfold checked_stock ResolveIndexed.checked
  dsimp only
  split
  · rfl
  · split
    · rfl
    · next hm =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hm
      split
      · rfl
      · next hh =>
        let W := mkWorkspaceB (P4TabRead.on tab R files on).1
        let o := SnapshotArrays.snapshot tab R {} W on ag it rd
        have ho : o = snapshotObjRd R W on ag it rd := ResolvePrepared.snapshot_eq tab I hR ht W on ag it rd
        have hh' : R.hasObj (objHash (cobjC.enc (snapshotObjRd R W on ag it rd))) = false := by
          rw [← ho]
          exact Bool.eq_false_iff.mpr hh
        obtain ⟨u,he,hA,Iu,Cu,ob2,lb2,hu⟩ := PreviewRd.snapshot_result_ok hl I hR W on ag it rd hm' hh'
        rw [← ho] at he hA
        have htA := UFlatRetry.advance_ok tab I hR ht cache hc o he Iu hA hu
        have hk := flatPrefix_extend (UFlatRetry.kept_ok tab ht) (UFlatRetry.kept_main tab hR) I Iu he
        have hp := PreparedAdvance.afterFast_eq hu Iu hA (cache.add o) (cache.add_result_valid R hc o) tab R hk
        have htFast : TabIFor u (PreparedAdvance.afterFast tab (cache.add o) R (PreviewRd.result R o)) := by
          rw [hp]
          exact htA
        have ha := landResult_eq (PreparedAdvance.afterFast tab (cache.add o) R (PreviewRd.result R o)) Iu hA htFast
          (cache.add o) o inp json ws dir on (P4TabRead.on tab R files on).2 (extra (cache.add o)) (hthin (cache.add o))
        dsimp only [o,W] at ha hp
        simp only [ha]
        simp only [hp]

/-- **The baseline definition, kept under a stable name** (POLICY-A, Kiran 2026-12-23);
`acts` below is proved equal to it by `acts_eq_stock`. -/
def acts_stock (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := ResolveRd.intent it ids
    match StrictRetryTab.find tab cache R (wsId ws) rit b files with
    | some none =>
      ResolveKnownFiles.validate cache R rows ids (fun e => some (failA json e)) fun _ =>
        if !(baseOnRd R b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd R b).1
          let gr := WriteReadCache.graphA tab R inp files on rd
          let fs := WriteReadCache.fields tab R on files
          let us := undecidedTab tab R on ids
          if !us.isEmpty then some (failA json (undecidedMsg us)) else
          checked tab cache R inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (fun ca => ResolveIndexed.callback ca R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
            (fun ca A => callback_thin ca R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2 A)
    | _ => none

/-- The same actions, saying WHY this arm declines.
WHY HERE. `rrActions` is the last cheap exit before `reloadPlanHash`, which on production's
conflicted head costs 153 s of a 172 s resolve plan and carries the 13,736 MB child peak.
Measured with the arm markers in `rrPlan`: `early` declines at once, `cached` can never
answer a resolve (`rrPlanCached` matches `.agent (.refresh ..)` only), and `actions` spends
16 s and 1.1 GB here and then returns `none`, so the whole fallback runs. `acts` has exactly
three `none` exits and two of them are instant, so the 16 s is the retry lookup --
`StrictRetryTab.find` walks `R.main.toList`, every change on main. These markers say which
exit it is instead of inferring it from the time. -/
def acts (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then
    dbg_trace "mochid: resolve acts: declined -- the workspace directory contains .mochi"
    none
  else
  match Base.parse inp.base with
  | none =>
    dbg_trace "mochid: resolve acts: declined -- the base does not parse"
    none
  | some b =>
    let rit := ResolveRd.intent it ids
    match StrictRetryTab.find tab cache R (wsId ws) rit b files with
    | some none =>
      dbg_trace "mochid: resolve acts: retry lookup gave `some none`, proceeding"
      ResolveKnownFiles.validate cache R rows ids (fun e => some (failA json e)) fun _ =>
        if !(baseOnRd R b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd R b).1
          let gr := WriteReadCache.graphA tab R inp files on rd
          let fs := WriteReadCache.fields tab R on files
          let us := undecidedTab tab R on ids
          if !us.isEmpty then some (failA json (undecidedMsg us)) else
          checked tab cache R inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (fun ca => ResolveIndexed.callback ca R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
            (fun ca A => callback_thin ca R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2 A)
    | r =>
      dbg_trace s!"mochid: resolve acts: declined at the retry lookup (found={r.isSome} is_retry={(r.getD none).isSome})"
      none

/-- **The same actions.** `dbg_trace` is `dbgTrace`, which is `fun _ f => f ()`. -/
theorem acts_apply_stock (tab cache R rows inp files ids ws it rd json) :
    acts tab cache R rows inp files ids ws it rd json
      = acts_stock tab cache R rows inp files ids ws it rd json := by
  unfold acts acts_stock dbgTrace
  rfl

theorem acts_eq_stock : @acts = @acts_stock := by
  funext tab cache R rows inp files ids ws it rd json
  exact acts_apply_stock tab cache R rows inp files ids ws it rd json


theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (rows inp files ids ws it rd json) :
    acts tab cache R rows inp files ids ws it rd json =
      ResolveIndexed.acts tab cache R rows inp files ids ws it rd json := by
  rw [acts_apply_stock]
  simp only [acts_stock,ResolveIndexed.acts,
    ResolveKnownFiles.validate_eq cache R hc,
    checked_eq tab hl I hR ht cache hc]
  rfl

#print axioms callback_thin
#print axioms landResult_eq
#print axioms checked_apply_stock
#print axioms checked_eq_stock
#print axioms checked_eq
#print axioms acts_apply_stock
#print axioms acts_eq_stock
#print axioms acts_eq
end Mochi.Foot.ResolveTabReply
