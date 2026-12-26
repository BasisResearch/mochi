import Mochi.Foot.ResolvePrepared
import Mochi.Foot.ConflictsDrops
import Mochi.Foot.ResolveStaleItems
import Mochi.Foot.StrictRetryTab
import Mochi.Foot.PreparedAdvance

/-! Both resolve item checks use the compact key cache. Its post-plan use is
certified against the previewed result, with the old append/retry checks. -/
set_option maxHeartbeats 2000000
namespace Mochi.Foot.ResolveIndexed
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def items (cache : KeyCache) (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) :
    Except String (List Item) :=
  if staleOnlyL ids rows then ResolveStaleItems.items cache R rows ids else
    (ConflictsDrops.items cache R (rows.filter fun (i,_) => ids.contains s!"L{i}")).map fun its =>
      its.filter fun it => ids.contains it.id

theorem items_eq (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (ids rows) :
    items cache ids R rows = ResolveStreamItems.selected ids R rows := by
  have hold : (ConflictsDrops.items cache R (rows.filter fun (i,_) => ids.contains s!"L{i}")).map
      (fun its => its.filter fun it => ids.contains it.id) = ResolveStreamItems.selected ids R rows := by
    rw [ConflictsDrops.items_eq cache R hc,ConflictsPaths.items_eq,ConflictsBound.itemsKeys_eq cache R hc,
      ConflictsBound.items_eq hR I,← ResolveStreamItems.whole_eq,← ResolveStreamItems.all_eq]
    rfl
  unfold items
  split
  · next h => exact (ResolveStaleItems.items_eq cache R rows ids h).trans hold
  · exact hold

def callback (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (ids : List String)
    (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : PreviewRd.ReadCallback :=
  fun A c r =>
    let inner := fun c (_ : Report) => resolveExtraOf inp.now ws ids
      (items cache ids A (rows ++ rowOf R.nextChange r.flags)) c
    let fields := ResolveRd.fieldsRead A inp files json fc un mg inner
    withBuildReads json gr (PreviewRd.extraOf fields) default [] c r

theorem callback_eq (cache : KeyCache) {A : Rd} {st : FState}
    (I : st.Inv) (hA : A.Agrees st) (hc : cache.Valid A)
    (R rows inp files json ws ids gr fc un mg) :
    callback cache R rows inp files json ws ids gr fc un mg A =
      ResolveStreamItems.callback R rows inp files json ws ids gr fc un mg A := by
  funext c r
  simp only [callback,ResolveStreamItems.callback,ResolveStreamItems.extra,items_eq cache I hA hc]
  rfl

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : KeyCache → PreviewRd.ReadCallback) : Option (List Action) :=
  let pr := P4TabRead.on tab R files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab R {} (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let acts := PreviewRd.landResultKeys added A o inp json ws dir on pr.2 (extra added)
  let xs := appendedTo objFile acts
  let ys := appendedTo logFile acts
  let xr := frames [cobjC.enc o]
  let yr := frames ([Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc)
  if xs == xr && ys == yr then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if StrictRetryTab.find (PreparedAdvance.after tab added R A) added A ag it b files == some (some o.id) then some acts else none
  else none

theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp json ws dir files b on ag it rd) (extra : KeyCache → PreviewRd.ReadCallback)
    (old : PreviewRd.ReadCallback)
    (hx : ∀ cache A (u : FState), u.Inv → A.Agrees u → cache.Valid A → extra cache A = old A) :
    checked tab cache R inp json ws dir files b on ag it rd extra =
      ResolvePrepared.checked tab cache R inp json ws dir files b on ag it rd old := by
  unfold checked ResolvePrepared.checked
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
        have hex := hx (cache.add o) (PreviewRd.result R o) u Iu hA (cache.add_result_valid R hc o)
        have htA := UFlatRetry.advance_ok tab I hR ht cache hc o he Iu hA hu
        have hr := StrictRetryTab.find_eq (PreparedAdvance.after tab (cache.add o) R (PreviewRd.result R o)) Iu hA htA (cache.add o) ag it b files
        dsimp only [o,W] at hex hr
        simp only [PreviewRd.landResultKeys,hex,hr]
        rfl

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
      ResolveContext.validate ids (items cache ids R rows) (fun e => some (failA json e)) fun _ =>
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
            (fun ca => callback ca R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
    | _ => none

theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (rows inp files ids ws it rd json) :
    acts tab cache R rows inp files ids ws it rd json =
      ResolvePrepared.acts tab cache R rows inp files ids ws it rd json := by
  have H (w dir : String) (b : Base) (on : Option ChangeId) (ag it : String) (rd gr : List (List String))
      (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
      (un : List (List String)) (mg : List (List String × String)) :=
    checked_eq tab hl I hR ht cache hc inp json w dir files b on ag it rd
      (fun ca => callback ca R rows inp files json w ids gr fc un mg)
      (ResolveStreamItems.callback R rows inp files json w ids gr fc un mg)
      (fun ca A u Iu hA hcA => callback_eq ca Iu hA hcA R rows inp files json w ids gr fc un mg)
  simp only [acts,ResolvePrepared.acts,items_eq cache I hR hc,undecidedTab_eq tab I hR ht,StrictRetryTab.find_eq tab I hR ht,H]
  rfl

#print axioms items_eq
#print axioms callback_eq
#print axioms checked_eq
#print axioms acts_eq
end Mochi.Foot.ResolveIndexed
