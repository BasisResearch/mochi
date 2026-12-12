import Mochi.Foot.LandPreview
import Mochi.Foot.ResolveExtra
import Mochi.Foot.Reads

namespace Mochi.Foot.ResolveRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def intent (it : String) (ids : List String) : String :=
  (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids

def acts (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) : Option (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := intent it ids
    match RetryRd.find R (wsId ws) rit b files with
    | some none =>
      match readItems R rows with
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
              (callback R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
    | _ => none

set_option maxHeartbeats 2000000 in
theorem acts_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hload : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool)
    (o l : Thunk Bytes) (out : List Action)
    (hr : acts R rows inp files ids ws it rd json = some out) :
    runAOnGRK true rows (.resolve ids ws it rd json) {inp with files := files.toW} o l st = out := by
  unfold acts at hr
  by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
  · simp only [hd, ite_true] at hr; cases hr
  · simp only [if_neg hd] at hr
    have hd' : (splitPath (wsDir ws)).contains ".mochi" = false := Bool.eq_false_iff.2 hd
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      simp only [hb] at hr
      try dsimp only at hr
      cases hp : RetryRd.find R (wsId ws) (intent it ids) b files with
      | none => simp only [hp] at hr; cases hr
      | some ans =>
        cases ans with
        | some i => simp only [hp] at hr; cases hr
        | none =>
          simp only [hp] at hr
          have hpW := RetryRd.find_sound hR (preSt st) (wsId ws) (intent it ids) b files none hp
          have hprior : priorLanding st (wsId ws) (intent it ids) b files.toW = none := by
            rw [priorLandingWB_eq] at hpW
            exact hpW
          unfold runAOnGRK
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, ACmd.json]
          change (if (splitPath (wsDir ws)).contains ".mochi" then _ else _) = out
          simp only [hd', Bool.false_eq_true, ite_false, hb]
          change (match priorLanding st (wsId ws) (intent it ids) b files.toW with
            | some c => _
            | none => _) = out
          rw [hprior, ← readItems_eq hR I]
          cases ht : readItems R rows with
          | error e =>
            simp only [ht] at hr ⊢
            exact Option.some.inj hr
          | ok its =>
            simp only [ht] at hr ⊢
            cases hid : ids.find? (fun id => !its.any (·.id == id)) with
            | some id =>
              simp only [hid] at hr ⊢
              exact Option.some.inj hr
            | none =>
              simp only [hid] at hr ⊢
              rw [← baseOnRd_eq hR]
              by_cases hm : (!(baseOnRd R b).2) = true
              · simp only [if_pos hm] at hr ⊢
                exact Option.some.inj hr
              · simp only [if_neg hm] at hr ⊢
                try dsimp only at hr ⊢
                rw [← buildReadsB_eq inp files, ← buildReadsRd_eq hR I,
                  ← fieldStatusB_eq, ← fieldStatusRd_eq hR I, ← undecidedRd_eq hR I]
                by_cases hu : (!(undecidedRd R (baseOnRd R b).1 ids).isEmpty) = true
                · simp only [if_pos hu] at hr ⊢
                  exact Option.some.inj hr
                · simp only [if_neg hu] at hr ⊢
                  rw [← withFieldsB_eq inp files]
                  rw [← landCheckedOnHKB_eq inp files]
                  apply PreviewRd.checked_sound hload I hR inp json (wsId ws) (wsDir ws) files b
                    (baseOnRd R b).1 (wsId ws) (intent it ids)
                    ((rd ++ parseReads inp.reads) ++ buildReadsRd R inp files (baseOnRd R b).1 (rd ++ parseReads inp.reads))
                    _ _ _ o l out hr
                  dsimp only
                  intro u c r hA Iu Cu hrep
                  apply callback_eq hR _ _ hA Iu c r hrep
                  rw [snapshotObjRd_eq hR I, hR.nextChange]
                  cases (baseOnRd R b).1 <;> rfl

end Mochi.Foot.ResolveRd
