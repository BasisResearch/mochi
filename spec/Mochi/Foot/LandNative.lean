import Mochi.Foot.ResolveRead
import Mochi.Foot.ResolveFast
import Mochi.Foot.TypedPaths

namespace Mochi.Foot.NativeLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def callback (inp : Input) (files : WorkspaceB) (json : Bool)
    (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : PreviewRd.ReadCallback :=
  fun R c r => withBuildReads json gr
    (PreviewRd.extraOf (ResolveRd.fieldsRead R inp files json fc un mg (fun _ _ => ([],[],exitOk))))
    default [] c r

theorem callback_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (inp : Input) (files : WorkspaceB) (json : Bool) (gr)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) (S c r) :
    callback inp files json gr fc un mg R c r =
      withBuildReads json gr (withFieldsB inp files json fc un mg
        (fun _ _ _ _ => ([],[],exitOk))) st S c r := by
  unfold callback withBuildReads PreviewRd.extraOf
  rw [ResolveRd.fieldsRead_eq hR I inp files json fc un mg _ S]
  rfl

/-- Decided fresh landings use the existing virtual submit/land and retry
certificate. Ambiguous retries and duplicate hashes retain the old planner. -/
def acts (R : Rd) (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    match RetryRd.find R (ag.getD (wsId ws)) it b files with
    | some none =>
      if !(baseOnRd R b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace")
      else
        let on := (baseOnRd R b).1
        let rd := rd ++ parseReads inp.reads
        let gr := buildReadsRd R inp files on rd
        let fs := fieldStatusRd R on files
        let us := undecidedRd R on []
        if !us.isEmpty then some (failA json (undecidedMsg us)) else
        PreviewRd.checked R inp json (wsId ws) dir files b on (ag.getD (wsId ws)) it (rd ++ gr)
          (callback inp files json gr fs.1 fs.2.1 fs.2.2)
    | _ => none

set_option maxHeartbeats 1500000 in
theorem acts_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool)
    (o l : Thunk Bytes) (out : List Action)
    (hr : acts R inp files ws ag it rd json = some out) :
    runLandHKB inp files ws ag it rd json o l st = out := by
  unfold acts at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next hd =>
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      simp only [hb] at hr
      cases hp : RetryRd.find R (ag.getD (wsId ws)) it b files with
      | none => simp only [hp] at hr; cases hr
      | some ans =>
        cases ans with
        | some i => simp only [hp] at hr; cases hr
        | none =>
          simp only [hp] at hr
          have hprior := RetryRd.find_sound hR (preSt st) (ag.getD (wsId ws)) it b files none hp
          unfold runLandHKB
          simp only [if_neg hd,hb,hprior]
          rw [← baseOnRd_eq hR]
          split at hr
          · next hm => simp only [hm,ite_true]; exact Option.some.inj hr
          · next hm =>
            simp only [if_neg hm]
            rw [← buildReadsRd_eq hR I, ← fieldStatusRd_eq hR I, ← undecidedRd_eq hR I]
            split at hr
            · next hu => simp only [hu,ite_true]; exact Option.some.inj hr
            · next hu =>
              simp only [if_neg hu]
              apply PreviewRd.checked_sound hl I hR inp json (wsId ws) (wsDir ws) files b
                (baseOnRd R b).1 (ag.getD (wsId ws)) it
                ((rd ++ parseReads inp.reads) ++ buildReadsRd R inp files (baseOnRd R b).1 (rd ++ parseReads inp.reads))
                _ _ _ o l out hr
              dsimp only
              intro u c r hA Iu _ _
              exact callback_eq hA Iu inp files json _ _ _ _ _ c r

theorem acts_ready (R inp files ws ag it rd json out)
    (hr : acts R inp files ws ag it rd json = some out) :
    ∃ b, (splitPath (wsDir ws)).contains ".mochi" = false ∧ Base.parse inp.base = some b ∧
      RetryRd.find R (ag.getD (wsId ws)) it b files = some none := by
  unfold acts at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next hd =>
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      simp only [hb] at hr
      cases hp : RetryRd.find R (ag.getD (wsId ws)) it b files with
      | none => simp only [hp] at hr; cases hr
      | some ans =>
        cases ans with
        | some i => simp only [hp] at hr; cases hr
        | none => exact ⟨b,Bool.eq_false_iff.2 hd,rfl,hp⟩

def tryLand (R : Rd) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (inp : InputB) : Option (List Action) :=
  acts R {PreviewRd.replyInput inp with now} inp.files ws ag it rd json

set_option maxHeartbeats 1000000 in
theorem tryLand_sound {R : Rd} {st : FState} {o l : ByteArray}
    (hl : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov rows now ws ag it rd json inp out)
    (hg : (prov && readGate R) = true)
    (hr : tryLand R now ws ag it rd json inp = some out) :
    daemonPlan prov rows now (.agent (.land ws ag it rd json) inp) ⟨o,l,.ok st⟩ = actionsPlan out := by
  obtain ⟨b,hd,hb,hp⟩ := acts_ready R {PreviewRd.replyInput inp with now} inp.files ws ag it rd json out hr
  have hp1 := RetryRd.find_sound hR (preKH none st) (ag.getD (wsId ws)) it b inp.files none hp
  have hg' : (prov && hotGate st) = true := by simpa only [readGate_eq hR] using hg
  have hs := acts_sound hl I hR {PreviewRd.replyInput inp with now} inp.files ws ag it rd json
    ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ out hr
  have hi : ({ {PreviewRd.replyInput inp with now} with files := WorkspaceB.toW inp.files } : Input) =
      {inp.toInput with now} := by
    simp only [PreviewRd.replyInput_eq,InputB.toInput,WorkspaceB.toW,Mochi.Remote.bl,BA.toList_eq]
  have ha : runLandHKG none {inp.toInput with now} inp.files ws ag it rd json
      ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st = out := by
    rw [runLandHKG_eq (fun t ht => by cases ht)]
    have hi' : runLandHKB {PreviewRd.replyInput inp with now} inp.files ws ag it rd json
      ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st =
        runLandHKB {inp.toInput with now} inp.files ws ag it rd json
          ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st := by
        rw [runLandHKB_eq,runLandHKB_eq,hi]
        simp only [InputB.toInput,WorkspaceB.toW,Mochi.Remote.bl,BA.toList_eq]
    exact hi'.symm.trans hs
  have hb' : Base.parse inp.meta.base = some b := by simpa [PreviewRd.replyInput,InputB.meta,Mochi.Remote.bl,BA.toList_eq] using hb
  have ha' : runLandHKG none {inp.meta with now} inp.files ws ag it rd json
      ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st = out := by
    rw [runLandHKG_eq (fun t ht => by cases ht),runLandHKB_eq] at ha ⊢
    exact ha
  simp only [daemonPlan,mkOfG,planLandXKG,fixPlanLandB,retryLandKPB,hg',Bool.not_true,
    Bool.false_eq_true,ite_false,hd,hb',hp1,Option.map_none,planLandG,agentLandG,ite_true,ha']
  rfl

#print axioms acts_sound
#print axioms tryLand_sound
end Mochi.Foot.NativeLand
