import Mochi.Foot.PreviewKeys
import Mochi.Foot.LandDropKeys
import Mochi.Foot.DuoMode

/-! Carry a single content preview through both branches of the landing
check. The loaded planner remains the fallback for every refusal. -/
namespace Mochi.Foot.Duo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Foot.UntouchedRd

set_option maxHeartbeats 2000000

def checked (tab : Option TabI) (cache : KeyCache) (R : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R)) : Option (List Action) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !R.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := WriteTreeMemo.reader (PreviewKeys.result cache R o) o.id
  let added := cache.add o
  let advanced := advanceFlatParent added A (UFlatRetry.kept tab R)
  let stored := LandDropKeys.land advanced added A o inp json ws dir on pr.2 extra h
  if stored.2 then finish advanced added A o stored.1 inp ag it b files else none

theorem checked_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback) (h : ∀ R, NativeThin.ExtraThin (extra R))
    (oldExtra : Agent.Extra)
    (hx : let o := snapshot R P (mkWorkspaceB pr.1) on ag it rd
      ∀ (u : FState) (c : Change Mochi.Impl.R) (r : Report),
        (PreviewRd.result R o).Agrees u → u.Inv → CacheShape u → hotRep u o.id = .ok (u,c,r) →
        extra (PreviewRd.result R o) c r = oldExtra u (Mochi.Forge.Thin.storeOfT u) c r)
    (o l : Thunk Bytes) (acts : List Action)
    (hr : checked tab cache R P inp json ws dir files pr b on ag it rd extra h = some acts) :
    landCheckedOnHKGU P none inp files json ws o l st pr dir ag it rd b on st.nextChange oldExtra = acts := by
  unfold checked at hr
  simp only [SnapshotArrays.snapshot_eq,PatchFlatLand.snapshot_plain_eq tab I hR ht,
    PreviewKeys.result_eq cache R _ hc, WriteTreeMemo.reader_eq,LandDropKeys.land_eq _ _ (cache.add_result_valid R hc _)] at hr
  split at hr
  · cases hr
  · next hw =>
    have hw' : wfB (mkWorkspaceB pr.1).paths = true := by simpa using hw
    split at hr
    · cases hr
    · next hm =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hm
      split at hr
      · cases hr
      · next hh =>
        have hh' := Bool.eq_false_iff.2 hh
        let obj := snapshot R P (mkWorkspaceB pr.1) on ag it rd
        obtain ⟨u,he,hA,Iu,Cu,hacts⟩ := landResult_sound hl I hR cache hc P inp json ws dir pr.1 on ag it rd pr.2
          extra oldExtra hw' hm' hh' hx o l
        obtain ⟨v,hev,_,_,_,ob',lb',hu⟩ := UntouchedRd.result_ok hl I hR P (mkWorkspaceB pr.1)
          on ag it rd hm' hh'
        rw [he] at hev
        cases hev
        have ht' := UFlatRetry.advance_ok tab I hR ht cache hc obj he Iu hA hu
        unfold UFlatRetry.advance at ht'
        rw [ReplyTabPlan.landCertified_eq _ Iu hA ht',NativeThin.landCertified_check,
          NativeThin.landCertified_acts,NativeThin.landResult_eq] at hr
        split at hr
        · next hb =>
          simp only [Bool.and_eq_true,beq_iff_eq] at hb
          have hid : obj.id = st.nextChange := by
            dsimp only [obj]
            rw [UntouchedRd.snapshot_eq hR I]
            cases on <;> rfl
          unfold landCheckedOnHKGU
          dsimp only
          rw [hacts,hb.1,hb.2,nonempty,Bool.false_and,readLog_frames,readLog_frames,he]
          rw [← hid]
          exact finish_sound hl hu Iu hA _ ht' _ (cache.add_result_valid R hc obj) obj _ he
            hb.1 hb.2 inp ag it b files json acts hr
        · cases hr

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
        let gr := WriteReadCache.graphA tab R inp files on rd
        let fs := WriteReadCache.fields tab R on files
        let pr := LandBase.p4 tab R files on
        let us := Foot.undecidedTab tab R on []
        let la := PatchFlatLand.leftAloneIf tab R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        checked tab cache R (UntouchedRd.patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
    else none


theorem acts_ready (tab cache R inp files ws ag it rd json out)
    (hr : acts tab cache R inp files ws ag it rd json = some out) :
    ∃ b, (splitPath (wsDir ws)).contains ".mochi" = false ∧ Base.parse inp.base = some b ∧
      RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files = some none ∧
      retry cache R (ag.getD (wsId ws)) it b files = some none := by
  unfold acts at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next hd =>
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      simp only [hb] at hr
      split at hr
      · next hm =>
        have hBoth : RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files = some none ∧
            retry cache R (ag.getD (wsId ws)) it b files = some none := by
          simpa only [Bool.and_eq_true,beq_iff_eq] using hm
        exact ⟨b,Bool.eq_false_iff.2 hd,rfl,hBoth.1,hBoth.2⟩
      · cases hr

set_option maxHeartbeats 2000000 in
theorem acts_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (out : List Action)
    (hr : acts tab cache R inp files ws ag it rd json = some out) :
    runLandHKGU none inp files ws ag it rd json o l st = out := by
  simp only [acts,LandBase.p4_eq tab I hR ht,P4TabRead.on_eq tab I hR ht,
    WriteReadCache.graphA_eq_graph,WriteReadCache.graph_eq tab I hR ht,
    WriteReadCache.fields_eq tab I hR ht,PatchFlatLand.leftAloneIf_eq tab I hR ht] at hr
  split at hr
  · cases hr
  · next hd =>
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      simp only [hb] at hr
      split at hr
      · next hg =>
        have hBoth : RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files = some none ∧
            retry cache R (ag.getD (wsId ws)) it b files = some none := by
          simpa only [Bool.and_eq_true,beq_iff_eq] using hg
        have hu := hBoth.2
        have hprior := retry_sound hR I cache hc (preSt st) (ag.getD (wsId ws)) it b files none hu
        unfold runLandHKGU
        simp only [ite_eq_right hd,hb,hprior]
        rw [← baseOnRd_eq hR]
        split at hr
        · next hm => simp only [hm,ite_true]; exact Option.some.inj hr
        · next hm =>
          simp only [ite_eq_right hm]
          rw [← buildReadsRd_eq hR I,← fieldStatusRd_eq hR I,← p4OnRd_eq hR I]
          have hus : Foot.undecidedTab tab R (baseOnRd R b).1 [] =
              undecided st (baseOnRd R b).1 [] :=
            (Foot.undecidedTab_eq tab I hR ht _ _).trans (undecidedRd_eq hR I _ _)
          have hla := leftAloneIf_eq hR I (mkWorkspaceB (p4OnRd R files (baseOnRd R b).1).1)
            (baseOnRd R b).1 hus
          rw [← hla]
          unfold undecidedOn
          rw [← hus]
          split at hr
          · next hu => simp only [hu,ite_true]; exact Option.some.inj hr
          · next hu =>
            simp only [ite_eq_right hu]
            rw [← patch_eq hR I]
            refine checked_sound hl I hR tab ht cache hc _ inp json (wsId ws) (wsDir ws) files
              (p4OnRd R files (baseOnRd R b).1) b (baseOnRd R b).1 (ag.getD (wsId ws)) it
              ((rd ++ parseReads inp.reads) ++ buildReadsRd R inp files (baseOnRd R b).1 (rd ++ parseReads inp.reads))
              _ _ _ ?_ o l out hr
            dsimp only
            intro u c r hA Iu _ _
            exact NativeLand.callback_eq hA Iu inp files json _ _ _ _ _ c r
      · cases hr

def tryLand (tab : Option TabI) (cache : KeyCache) (R : Rd) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (inp : InputB) :
    Option (List Action) :=
  acts tab cache R {inp.meta with now} inp.files ws ag it rd json

set_option maxHeartbeats 1500000 in
theorem tryLand_sound {R : Rd} {st : FState} (T : SnapT)
    (hl : FState.loadB T.bytes T.l = .ok st) (hs : T.st = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (prov rows now ws ag it rd json inp out)
    (hg : (prov && readGate R) = true)
    (hr : tryLand tab cache R now ws ag it rd json inp = some out) :
    mkOfGTU prov rows none none now (.agent (.land ws ag it rd json) inp) T = actionsPlan out := by
  obtain ⟨b,hd,hb,ho,hu⟩ := acts_ready tab cache R {inp.meta with now} inp.files ws ag it rd json out hr
  rw [RetryRd.findKeys_eq cache R hc] at ho
  have hprior := RetryRd.find_sound hR (preKH none st) (ag.getD (wsId ws)) it b inp.files none ho
  have hg' : (prov && hotGate st) = true := by simpa only [readGate_eq hR] using hg
  have ha := acts_sound hl I hR tab ht cache hc {inp.meta with now} inp.files ws ag it rd json
    ⟨fun _ => T.bytes.toList⟩ ⟨fun _ => T.l.toList⟩ out hr
  simp only [mkOfGTU,planLandXKGTU,fixPlanLandBT,hs,retryLandKPB,hg',Bool.not_true,
    Bool.false_eq_true,ite_false,hd,hb,hprior,Option.map_none,planLandGTU,agentLandGTU,ite_true,ha]
  rfl

def nativePlan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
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

theorem nativePlan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    nativePlan tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  unfold nativePlan
  cases hr : S.rd with
  | error e => exact RdMachine.compatibilityPlanU_sound prov rows now req S T h
  | ok D =>
    cases req with
    | other r => exact RdMachine.compatibilityPlanU_sound prov rows now _ S T h
    | agent cmd inp =>
      cases cmd <;> try exact RdMachine.compatibilityPlanU_sound prov rows now _ S T h
      rename_i ws ag it rd j
      dsimp only
      split
      · next hg =>
        cases ha : tryLand tab cache D.reads now ws ag it rd j inp with
        | none => exact RdMachine.compatibilityPlanU_sound prov rows now _ S T h
        | some acts =>
          dsimp only
          split
          · next hadmit =>
            obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
            cases hs : T.st with
            | error e => rw [hr,hs] at hreads; exact hreads.elim
            | ok st =>
              rw [hr,hs] at hreads
              have hg' : (prov && readGate D.reads) = true := by
                simpa only [cachedGate_eq cache D.reads (hc D hr)] using hg
              have hp := tryLand_sound T (hload st hs) hs (I st hs) hreads.reads
                tab (ht st hs) cache (hc D hr) prov rows now ws ag it rd j inp acts hg' ha
              rw [hp]
              change actionsPlan acts = RepairGate.guard _ _ T.st (actionsPlan acts)
              rw [hs,admitRd_sound (hload st hs) (I st hs) hreads _ _ _ hadmit]
          · exact RdMachine.compatibilityPlanU_sound prov rows now _ S T h
      · exact RdMachine.compatibilityPlanU_sound prov rows now _ S T h

#print axioms checked_sound
#print axioms acts_sound
#print axioms tryLand_sound
#print axioms nativePlan_sound
end Mochi.Foot.Duo
