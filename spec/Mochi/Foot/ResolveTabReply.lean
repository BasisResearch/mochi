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

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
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
    if !(PreviewRd.modeOpsRd A inp).isEmpty then none else
    if StrictRetryTab.find post added A ag it b files == some (some o.id) then some acts else none
  else none


theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp json ws dir files b on ag it rd) (extra : KeyCache → PreviewRd.ReadCallback)
    (hthin : ∀ ca A, NativeThin.ExtraThin (extra ca A)) :
    checked tab cache R inp json ws dir files b on ag it rd extra hthin =
      ResolveIndexed.checked tab cache R inp json ws dir files b on ag it rd extra := by
  unfold checked ResolveIndexed.checked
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

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd)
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


theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (rows inp files ids ws it rd json) :
    acts tab cache R rows inp files ids ws it rd json =
      ResolveIndexed.acts tab cache R rows inp files ids ws it rd json := by
  simp only [acts,ResolveIndexed.acts,
    ResolveKnownFiles.validate_eq cache R hc,
    checked_eq tab hl I hR ht cache hc]
  rfl

#print axioms callback_thin
#print axioms landResult_eq
#print axioms checked_eq
#print axioms acts_eq
end Mochi.Foot.ResolveTabReply
