import Mochi.Foot.CheckoutNumbered
import Mochi.Foot.ResolveStreamItems

/-! Resolve reuses land's already proved byte/flat reads and one prepared
snapshot. Every original append and retry certificate is retained. -/
namespace Mochi.Foot.ResolvePrepared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem snapshot_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (W on ag it rd) :
    SnapshotArrays.snapshot tab R {} W on ag it rd = snapshotObjRd R W on ag it rd := by
  rw [SnapshotArrays.snapshot_eq,PatchFlatLand.snapshot_plain_eq tab I hR ht,
    UntouchedRd.snapshot_empty R {} rfl]

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) : Option (List Action) :=
  let pr := P4TabRead.on tab R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab R {} (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let acts := PreviewRd.landResultKeys added A o inp json ws dir on pr.2 extra
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if RetryRd.findKeys added A ag it b files == some (some o.id) then some acts else none
  else none

theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp json ws dir files b on ag it rd extra) :
    checked tab cache R inp json ws dir files b on ag it rd extra =
      PreviewRd.checked R inp json ws dir files b on ag it rd extra := by
  rw [← PreviewRd.checkedKeys_eq cache R hc,← PreviewRd.checkedSharedKeys_eq cache R]
  simp only [checked,PreviewRd.checkedSharedKeys,P4TabRead.on_eq tab I hR ht,snapshot_eq tab I hR ht]

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := ResolveRd.intent it ids
    match RetryRd.findKeys cache R (wsId ws) rit b files with
    | some none =>
      ResolveContext.validate ids (ResolveStreamItems.selected ids R rows) (fun e => some (failA json e)) fun _ =>
        if !(baseOnRd R b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd R b).1
          let gr := WriteReadCache.graphA tab R inp files on rd
          let fs := WriteReadCache.fields tab R on files
          let us := undecidedRd R on ids
          if !us.isEmpty then some (failA json (undecidedMsg us)) else
          checked tab cache R inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (ResolveStreamItems.callback R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
    | _ => none

theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (rows inp files ids ws it rd json) :
    acts tab cache R rows inp files ids ws it rd json =
      ResolveStreamItems.acts R rows inp files ids ws it rd json := by
  simp only [acts,ResolveStreamItems.acts,RetryRd.findKeys_eq cache R hc,
    WriteReadCache.graphA_eq tab I hR ht,WriteReadCache.fields_eq tab I hR ht,
    checked_eq tab I hR ht cache hc]
  rfl

#print axioms snapshot_eq
#print axioms checked_eq
#print axioms acts_eq
end Mochi.Foot.ResolvePrepared
