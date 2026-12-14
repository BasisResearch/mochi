import Mochi.Foot.UntouchedPreview

namespace Mochi.Foot.UntouchedRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- Both retry searches must certify a fresh request. The strict certificate
also discharges the existing outer retry wrapper; the U certificate is the
one the accepted landing path itself uses. -/
def acts (tab : Option TabI) (cache : KeyCache) (R : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files == some none &&
        retry cache R (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let pr := p4OnRd R files on
        let us := Foot.undecidedTab tab R on []
        let la := leftAloneIf R (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us))) else
        checked tab cache R (patch R la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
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
      · next hg =>
        have hBoth : RetryRd.findKeys cache R (ag.getD (wsId ws)) it b files = some none ∧
            retry cache R (ag.getD (wsId ws)) it b files = some none := by
          simpa only [Bool.and_eq_true,beq_iff_eq] using hg
        have hu := hBoth.2
        have hprior := retry_sound hR I cache hc (preSt st) (ag.getD (wsId ws)) it b files none hu
        unfold runLandHKGU
        simp only [if_neg hd,hb,hprior]
        rw [← baseOnRd_eq hR]
        split at hr
        · next hm => simp only [hm,ite_true]; exact Option.some.inj hr
        · next hm =>
          simp only [if_neg hm]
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
            simp only [if_neg hu]
            rw [← patch_eq hR I]
            refine checked_sound hl I hR tab ht cache hc _ inp json (wsId ws) (wsDir ws) files
              (p4OnRd R files (baseOnRd R b).1) b (baseOnRd R b).1 (ag.getD (wsId ws)) it
              ((rd ++ parseReads inp.reads) ++ buildReadsRd R inp files (baseOnRd R b).1 (rd ++ parseReads inp.reads))
              _ _ ?_ o l out hr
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

#print axioms acts_sound
#print axioms tryLand_sound
end Mochi.Foot.UntouchedRd
