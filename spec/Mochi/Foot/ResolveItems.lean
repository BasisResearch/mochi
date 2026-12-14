import Mochi.Foot.ConflictsRead
import Mochi.Foot.UntouchedKeys

/-! Reuse the indexed item scan for resolve admission and its post-land reply.
The equalities below hold for arbitrary read bundles, not only loaded states. -/
namespace Mochi.Foot.ResolveItems
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem source_eq (R : Rd) (S : List (Change Mochi.Impl.R)) :
    ConflictsRd.source R S = readSource R S := by
  unfold ConflictsRd.source ReplyRd.src readSource
  congr 1

theorem items_eq (R : Rd) (rows : List (ChangeId × List Flag)) :
    ConflictsRd.items R rows = readItems R rows := by
  have hd (src : Repo.Src) : droppedHW src = readDropped src := by
    rw [← droppedHQ_eq_W, ← droppedH_eq_Q, readDropped_eq]
  have hr (S : List (Change Mochi.Impl.R)) :
      checkedReach (depPairs S) (adjOf (depPairs S)) (S.length + 1) (descendingEdges (depPairs S)) =
        reachA (adjOf (depPairs S)) (S.length + 1) (depPairs S) := by
    funext a b
    rw [checkedReach_eq, reachA_eq]
  cases rows <;>
    simp only [ConflictsRd.items, readItems, source_eq,
      ConflictsRd.conflictsFrom_eq, conflictFilesV_eq, conflictFilesLenientV_eq,
      landingItemOnZ_eq, landingItemOnW_eq, hd, List.filterMap_nil, List.append_nil]
  all_goals simpa only [hr, ReplyRd.store, readStore]

end Mochi.Foot.ResolveItems

namespace Mochi.Foot.ResolveItems
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge Mochi.Forge.Json Mochi.Foot.ResolveRd

def extraQuick (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String)
    (ids : List String) (c : Change Mochi.Impl.R) (_r : Report) :
    List Action × List (String × Json.J) × Nat :=
  resolveExtraOf now ws ids (ConflictsRd.items R rows) c

theorem extraQuick_eq : @extraQuick = @ResolveRd.extra := by
  funext R rows now ws ids c r
  simp only [extraQuick, ResolveRd.extra, items_eq]

def callbackQuick (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : Rd → PreviewRd.ReadExtra :=
  fun A c r =>
    let inner := extraQuick A (rows ++ rowOf R.nextChange r.flags) inp.now ws ids
    let fields := fieldsRead A inp files json fc un mg inner
    withBuildReads json gr (PreviewRd.extraOf fields) default [] c r

theorem callbackQuick_eq : @callbackQuick = @ResolveRd.callback := by
  funext R rows inp files json ws ids gr fc un mg A c r
  simp only [callbackQuick, ResolveRd.callback, extraQuick_eq]

def actsQuick (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := intent it ids
    match RetryRd.find R (wsId ws) rit b files with
    | some none =>
      match ConflictsRd.items R rows with
      | .error e => some (failA json e)
      | .ok its =>
        match ids.find? (fun id => !its.any (·.id == id)) with
        | some id => some (failA json s!"unknown conflict {id} (see mochi conflicts)")
        | none =>
          if !(baseOnRd R b).2 then
            some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
          else
            let rd := rd ++ parseReads inp.reads
            let on := (baseOnRd R b).1
            let gr := buildReadsRd R inp files on rd
            let fs := fieldStatusRd R on files
            let us := undecidedRd R on ids
            if !us.isEmpty then some (failA json (undecidedMsg us)) else
            PreviewRd.checked R inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
              (callbackQuick R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
    | _ => none

theorem actsQuick_eq : @actsQuick = @ResolveRd.acts := by
  funext R rows inp files ids ws it rd json
  simp only [actsQuick, ResolveRd.acts, items_eq, callbackQuick_eq]
  rfl

def tryQuick (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) :=
  actsQuick R rows {PreviewRd.replyInput inp with now} inp.files ids ws it rd json

theorem tryQuick_eq : @tryQuick = @ResolveRd.tryResolve := by
  funext R rows now ids ws it rd json inp
  simp only [tryQuick, ResolveRd.tryResolve, actsQuick_eq]

end Mochi.Foot.ResolveItems

namespace Mochi.Foot.ResolveItems
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def rrActionsQuick (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) : Option (List Action) :=
  match rows, req with
  | some rs, .agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then RefreshRd.tryRefresh R rs now ws j inp else none
  | some rs, .agent (.resolve ids ws it rd j) inp =>
    if prov && cachedGate cache R then tryQuick R rs now ids ws it rd j inp else none
  | _, _ => none

theorem rrActionsQuick_eq : @rrActionsQuick = @rrActionsCached := by
  funext cache prov rows now R req
  simp only [rrActionsQuick, rrActionsCached, tryQuick_eq]
  rfl

def planRRQuick (cache : KeyCache) (_reply : PreviewRd.ReplyFn) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts => actionsPlan acts
    | none =>
      match rrPlanCached cache prov rows now R req with
      | some p => p
      | none =>
        match rrActionsQuick cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem planRRQuick_eq : @planRRQuick = @planRRFCached := by
  funext cache reply prov rows now R req S
  simp only [planRRQuick, planRRFCached, rrActionsQuick_eq]
  rfl

end Mochi.Foot.ResolveItems

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def resolveSnapshot (cache : KeyCache) (D : StoreRd) (inp : InputB) : StoreRd :=
  let E := refreshReadStore D inp
  {E with reads := snapshotKeysReader cache E.reads}

theorem resolveSnapshot_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads) (inp : InputB) :
    resolveSnapshot cache D inp = D := by
  unfold resolveSnapshot
  rw [refreshReadStore_eq I hD]
  dsimp only
  rw [snapshotKeysReader_eq hl I hD.reads cache hc]

/-- Resolve alone uses the indexed scan in both admission and the callback.
All other requests keep the existing U/table/framed planner. -/
def planResolveIndexed (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd, req with
  | .ok D, .agent (.resolve ..) inp =>
    RepairGate.guardLazy (TreeGate.checkedReqB req) (RepairGate.baseReqB req)
      (Thunk.mk fun _ => guardStateHash S)
      (ResolveItems.planRRQuick cache replyF prov rows now (resolveSnapshot cache D inp).reads req
        ⟨S.bytes,S.l,.ok default⟩)
  | _, _ => planTableLandKeysU tab cache prov rows now req S

theorem planResolveIndexed_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planResolveIndexed tab cache prov rows now req S = planTableLandKeysU tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => cases req <;> simp only [planResolveIndexed,hr]
  | ok D =>
    cases req with
    | other r => simp only [planResolveIndexed,hr]
    | agent cmd inp =>
      cases cmd <;> try simp only [planResolveIndexed,hr]
      case resolve ids ws it rd j =>
        rw [planTableLandKeysU_sound tab cache prov rows now _ S T h I hc ht,
          mkOfGTU_nonland prov rows now _ T rfl]
        have hd := h.2.2.2.1
        cases hs : T.st with
        | error e => rw [hr,hs] at hd; exact hd.elim
        | ok st =>
          rw [hr,hs] at hd
          have hb : S.bytes = T.bytes := by simp only [SnapF.bytes,SnapT.bytes,h.1,h.2.1]
          have hl : FState.loadB S.bytes S.l = .ok st := by rw [hb,h.2.2.1]; exact h.2.2.2.2 st hs
          simp only [planResolveIndexed,hr,resolveSnapshot_eq hl (I st hs) hd cache (hc D hr),
            ResolveItems.planRRQuick_eq]
          rw [planRRFCached_eq cache _ _ _ _ _ _ _ (hc D hr),
            planRRF_eq replyF hl (I st hs) hd.reads,
            RepairGate.guardLazy_eq,guardStateHash_eq,guardStateLinear_eq,guardState_eq S T h,
            mkOfGT_eq]
          simp only [RepairGate.guardB,SnapT.ofT,hs,hb,h.2.2.1]
          rfl

theorem planResolveIndexed_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planResolveIndexed tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [planResolveIndexed_eq tab cache prov rows now req S T h I hc ht]
  exact planTableLandKeysU_sound tab cache prov rows now req S T h I hc ht

#print axioms planResolveIndexed_eq
#print axioms planResolveIndexed_sound
end Mochi.Remote.RdMachine
