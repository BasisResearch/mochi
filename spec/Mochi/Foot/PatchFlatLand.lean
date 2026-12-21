import Mochi.Foot.BoundedReadPlan
import Mochi.Foot.LandReportThin

set_option autoImplicit false
namespace Mochi.Foot.PatchFlatLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def fileLines (tab : Option TabI) (R : Rd) (P : SidePatch) (on : Option ChangeId)
    (f : Nat) : Option (List (Nat × ByteArray)) :=
  if P.isEmpty then fileLinesTab tab R on f else
  match P[(fileKey f)]? with
  | some g => fileLinesARd R g
  | none => fileLinesTab tab R on f

theorem fileLines_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (P : SidePatch) (on : Option ChangeId) (f : Nat) :
    fileLines tab R P on f =
      fileLinesARd R (UntouchedRd.patchedGet (baseGetRd R on) P (fileKey f)) := by
  by_cases he : P.isEmpty = true
  · simpa only [fileLines,UntouchedRd.patchedGet,he,ite_true] using
      (fileLinesTab_eq tab I hR ht on f)
  · simp only [fileLines,UntouchedRd.patchedGet,he,Bool.false_eq_true,ite_false]
    cases hp : P[(fileKey f)]? with
    | none => simpa only [hp,Option.getD_none] using (fileLinesTab_eq tab I hR ht on f)
    | some g => simp only [Option.getD_some] <;> rfl

def snapshot (tab : Option TabI) (R : Rd) (P : SidePatch) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : CObj :=
  let get := UntouchedRd.patchedGet (baseGetRd R on) P
  let tops := (get treePath).treeOps.toList
  snapCore emptyEditView W R.nextChange
    (match on with | none => frontierRd R | some i => [i]) ⟨ag,it⟩ R.nextId rd tops
    (liveOf emptyEditView tops (fileLines tab R P on))
    (fun b f old bytes => b.lineOpsB emptyEditView f (old.map BA.entL) bytes)

theorem snapshot_plain_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) :
    snapshot tab R P W on ag it rd = UntouchedRd.snapshot R P W on ag it rd := by
  have he : fileLines tab R P on = fun f =>
      fileLinesARd R (UntouchedRd.patchedGet (baseGetRd R on) P (fileKey f)) :=
    funext (fileLines_eq tab I hR ht P on)
  simp only [snapshot,UntouchedRd.snapshot,snapshotWithRd,he] <;> rfl

theorem snapshot_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) :
    snapshot tab R P W on ag it rd = UntouchedRd.snapshotTab tab R P W on ag it rd := by
  rw [UntouchedRd.snapshotTab_eq tab I hR ht]
  exact snapshot_plain_eq tab I hR ht P W on ag it rd

def leftAlone (tab : Option TabI) (R : Rd) (W : WorkspaceB) (on : Option ChangeId) :
    List (Nat × ChangeId) :=
  match on with
  | none => []
  | some n =>
    let get := baseGetRd R (some n)
    let tops := (get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    let tc := treeConflicts tops
    fs.filterMap fun (f, p) =>
      if (fileLinesTab tab R (some n) f).isSome || tc.contains f then none else
      match UntouchedRd.firstSide R f, W.lookup p with
      | some (i, ls), some bytes => if eqLinesB (ls.map (·.2)) bytes then some (f, i) else none
      | _, _ => none

theorem leftAlone_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (W : WorkspaceB) (on : Option ChangeId) :
    leftAlone tab R W on = UntouchedRd.leftAlone R W on := by
  cases on <;> simp only [leftAlone,UntouchedRd.leftAlone,fileLinesTab_eq tab I hR ht] <;> rfl

def leftAloneIf (tab : Option TabI) (R : Rd) (W : WorkspaceB) (on : Option ChangeId)
    (us : List (Nat × List String)) : List (Nat × ChangeId) :=
  if us.isEmpty then [] else leftAlone tab R W on

theorem leftAloneIf_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (W : WorkspaceB) (on : Option ChangeId) (us : List (Nat × List String)) :
    leftAloneIf tab R W on us = UntouchedRd.leftAloneIf R W on us := by
  simp only [leftAloneIf,UntouchedRd.leftAloneIf,leftAlone_eq tab I hR ht] <;> rfl

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) : Option (List Action) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  let added := cache.add o
  let stored := NativeThin.landCertified added A o inp json ws dir on pr.2 extra h
  let acts := stored.1
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if UntouchedRd.retry added A ag it b files == some (some o.id) then some acts else none
  else none


theorem checked_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (P : SidePatch) (inp : Input) (json : Bool) (ws dir : String)
    (files : WorkspaceB) (pr : WorkspaceB × List (List String × String)) (b : Base)
    (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) :
    checked tab cache R P inp json ws dir files pr b on ag it rd extra h =
      NativeThin.checked tab cache R P inp json ws dir files pr b on ag it rd extra h := by
  simp only [checked,NativeThin.checked,snapshot_eq tab I hR ht] <;> rfl

def acts (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files == some none &&
        UntouchedRd.retry cache R (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let pr := p4OnRd R files on
        let us := Foot.undecidedTab tab R on []
        let la := leftAloneIf tab R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        checked tab cache R (UntouchedRd.patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
    else none


theorem acts_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (inp : Input) (files : WorkspaceB) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    acts tab cache R inp files ws ag it rd json =
      NativeThin.acts tab cache R inp files ws ag it rd json := by
  simp only [acts,NativeThin.acts,leftAloneIf_eq tab I hR ht,checked_eq tab I hR ht] <;> rfl

def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) := acts tab cache R {inp.meta with now} inp.files ws ag it rd json


theorem tryLand_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab)
    (cache : KeyCache) (now : Nat) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    tryLand tab cache R now ws ag it rd json inp =
      UntouchedRd.tryLand tab cache R now ws ag it rd json inp := by
  rw [← NativeThin.tryLand_eq tab cache R now ws ag it rd json inp]
  simp only [tryLand,NativeThin.tryLand,acts_eq tab I hR ht] <;> rfl

@[noinline] def nativePlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match tryLand tab cache D.reads now ws ag it rd j inp with
      | some acts =>
        let p := actionsPlan acts
        if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
        else RdMachine.compatibilityPlanU prov rows now req S
      | none => RdMachine.compatibilityPlanU prov rows now req S
    else RdMachine.compatibilityPlanU prov rows now req S
  | _,_ => RdMachine.compatibilityPlanU prov rows now req S

theorem nativePlan_eq (tab cache prov rows now req S)
    (ht : RdMachine.FlatTabFor S tab) :
    nativePlan tab cache prov rows now req S =
      RdMachine.planNativeTableU tab cache prov rows now req S := by
  cases hr : S.rd with
  | error e => simp only [nativePlan,RdMachine.planNativeTableU,hr]
  | ok D =>
    obtain ⟨st,I,hR,hTab⟩ := ht D hr
    cases req with
    | other r => simp only [nativePlan,RdMachine.planNativeTableU,hr]
    | agent cmd inp =>
      cases cmd <;> simp only [nativePlan,RdMachine.planNativeTableU,hr,
        tryLand_eq tab I hR hTab] <;> rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ =>
    let U := RdMachine.keyLandSnapshot cache S
    let V : RdMachine.SnapF := {U with rd := U.rd.map requestStore}
    nativePlan tab cache prov rows now req V
  | _ => RdMachine.planBoundedReads tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S =
      RdMachine.planBoundedReads tab cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j =>
      simp only [plan]
      rw [RdMachine.keyLandSnapshot_eq cache S T h I hc,
        RdMachine.memoSnapshotFor_eq S T h I,
        nativePlan_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S (RdMachine.flatTabFor_of_rel S T tab h I ht)]
      symm
      calc
        RdMachine.planBoundedReads tab cache prov rows now (.agent (.land ws ag it rd j) inp) S =
            RdMachine.planTableLandKeysU tab cache prov rows now (.agent (.land ws ag it rd j) inp) S := by
          cases hr : S.rd <;> cases rows <;>
            simp only [RdMachine.planBoundedReads,RdMachine.planResolveSharedAdmission,
              RdMachine.planResolveIndexed,hr] <;> rfl
        _ = RdMachine.planTableLandU tab cache prov rows now (.agent (.land ws ag it rd j) inp) S :=
          RdMachine.planTableLandKeysU_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I hc
        _ = RdMachine.planNativeTableU tab cache prov rows now (.agent (.land ws ag it rd j) inp) S := by
          simp only [RdMachine.planTableLandU]
          rw [RdMachine.memoSnapshotFor_eq S T h I]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq tab cache prov rows now req S T h I hc ht,
    RdMachine.planBoundedReads_eq tab cache prov rows now req S T h I hc ht]
  exact RdMachine.planResolveSharedAdmission_sound tab cache prov rows now req S T h I hc ht

#print axioms fileLines_eq
#print axioms snapshot_plain_eq
#print axioms snapshot_eq
#print axioms leftAlone_eq
#print axioms leftAloneIf_eq
#print axioms checked_eq
#print axioms acts_eq
#print axioms tryLand_eq
#print axioms nativePlan_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.PatchFlatLand
