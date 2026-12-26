import Mochi.Foot.LandReportThin
import Mochi.Foot.RefreshByteViews
import Mochi.Foot.ResolveSelected
import Mochi.Foot.WriteTreeMemo

/-! Resolve uses the existing indexed/thin native reply and key metadata,
retaining the exact append and immediate-retry certificates. -/
namespace Mochi.Foot.LocalResolveKeys
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem callback_thin (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) (A : Rd) :
    NativeThin.ExtraThin (ResolveSelected.callback R rows inp files json ws ids gr fc un mg A) := by
  intro c r
  rfl

@[noinline] def checked (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ A, NativeThin.ExtraThin (extra A)) : Option (List Action) :=
  let pr := p4OnRd R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshotObjRd R (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := WriteTreeMemo.reader (PreviewRd.result R o) o.id
  let added := cache.add o
  let stored := NativeThin.landCertified added A o inp json ws dir on pr.2 extra h
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if RetryRd.findKeys added A ag it b files == some (some o.id) then some stored.1 else none
  else none

theorem checked_eq (cache R inp json ws dir files b on ag it rd extra h) :
    checked cache R inp json ws dir files b on ag it rd extra h =
      PreviewRd.checkedKeys cache R inp json ws dir files b on ag it rd extra := by
  simp only [checked,PreviewRd.checkedKeys_eq_shared,PreviewRd.checkedSharedKeys,WriteTreeMemo.reader_eq,
    NativeThin.landCertified_check,NativeThin.landCertified_acts,NativeThin.landResult_eq]

@[noinline] def acts (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := ResolveRd.intent it ids
    match RetryRd.findKeys cache R (wsId ws) rit b files with
    | some none =>
      ResolveContext.validate ids (ResolveSelected.items ids R rows) (fun e => some (failA json e)) fun _ =>
        if !(baseOnRd R b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd R b).1
          let gr := buildReadsRd R inp files on rd
          let fs := fieldStatusRd R on files
          let us := undecidedRd R on ids
          if !us.isEmpty then some (failA json (undecidedMsg us)) else
          checked cache R inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (ResolveSelected.callback R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
            (callback_thin R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
    | _ => none

theorem acts_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R)
    (rows inp files ids ws it rd json) :
    acts cache R rows inp files ids ws it rd json = ResolveRd.acts R rows inp files ids ws it rd json := by
  rw [ResolveSelected.acts_eq]
  simp only [acts,ResolveSelected.acts,RetryRd.findKeys_eq cache R hc,checked_eq,
    PreviewRd.checkedKeys_eq cache R hc]
  rfl

def tryResolve (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) :=
  acts cache R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json

theorem tryResolve_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R)
    (rows now ids ws it rd json inp) :
    tryResolve cache R rows now ids ws it rd json inp = ResolveRd.tryResolve R rows now ids ws it rd json inp := by
  simp only [tryResolve,ResolveRd.tryResolve,acts_eq cache R hc]

def rrActions (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows,req with
  | some rs,.agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs,.agent (.resolve ids ws it rd j) inp =>
    if prov && cachedGate cache R then tryResolve cache R rs now ids ws it rd j inp else none
  | _,_ => none

theorem rrActions_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (prov rows now req) :
    rrActions cache prov rows now R req = rrActionsCached cache prov rows now R req := by
  simp only [rrActions,rrActionsCached,tryResolve_eq cache R hc]
  rfl

def plan (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts => actionsPlan acts
    | none =>
      match RefreshByteViews.rrPlan cache prov rows now R req with
      | some p => p
      | none =>
        match rrActions cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem plan_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (prov rows now req S) :
    plan cache prov rows now R req S = RefreshByteViews.plan cache prov rows now R req S := by
  simp only [plan,RefreshByteViews.plan,rrActions_eq cache R hc]
  rfl

#print axioms plan_eq

#print axioms callback_thin
#print axioms checked_eq
#print axioms acts_eq
#print axioms tryResolve_eq
end Mochi.Foot.LocalResolveKeys
