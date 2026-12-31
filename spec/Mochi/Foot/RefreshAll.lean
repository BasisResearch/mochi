import Mochi.Foot.RefreshFast
import Mochi.Foot.ResolveExtra
import Mochi.Foot.RefreshConflict
import Mochi.Foot.RefreshReportDeferred
namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def readPlan (R : Rd) (inp : Input) (files : WorkspaceB) (ws : String) (n h : Nat)
    (acts : List Action) : Plan :=
  mapRefreshReply (postSidesRd R inp files ws n h) (actionsPlan acts)

theorem readPlan_eq {R : Rd} {s st : FState} (hR : R.Agrees s) (I : s.Inv)
    (inp : Input) (files : WorkspaceB) (ws : String) (j : Bool) (n h : Nat)
    (hb : Base.parse inp.base = some (.change n)) (ht : refreshTarget ws st = some (s,h))
    (acts : List Action) :
    readPlan R inp files ws n h acts =
      mapRefreshReply (refreshSides (.refresh ws j) {inp with files := files.toW} st) (actionsPlan acts) := by
  unfold readPlan
  congr 1
  funext xs
  exact postSidesRd_eq hR I {inp with files := files.toW} files rfl ws j n h hb ht xs

def routeAll (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n : Nat) : Option Plan :=
  match frontierRd R with
  | [h] => (singleAny R rows inp files j ws n h).map (readPlan R inp files ws n h)
  | _ => none

set_option maxHeartbeats 1000000 in
theorem route_single {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n h : Nat) (o l : Thunk Bytes) (acts : List Action)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base = some (.change n)) (hn : st.mainSet.contains n = true)
    (hf : frontierRd R = [h])
    (hs : singleAny R rows inp files j ws n h = some acts) :
    mapRefreshReply (refreshSides (.refresh ws j) {inp with files := files.toW} st)
      (actionsPlan (refreshActsOnRK rows hotRep {inp with files := files.toW} j ws o l st)) =
        readPlan R inp files ws n h acts := by
  have hfr : st.frontier = [h] := (frontierRd_eq hR).symm.trans hf
  have ht : refreshTarget ws st = some (st,h) := by simp only [refreshTarget, hfr]
  rw [readPlan_eq hR I inp files ws j n h hb ht]
  have ha := singleAny_sound hl I hR rows inp files j ws n h o l acts hs
  simp only [refreshActsOnRK, hd, Bool.false_eq_true, ite_false, hb, hn, Bool.not_true, hfr]
  rw [ha]

set_option maxHeartbeats 1000000 in
theorem routeAll_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n : Nat) (o l : Thunk Bytes) (p : Plan)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base = some (.change n)) (hn : st.mainSet.contains n = true)
    (hr : routeAll R rows inp files j ws n = some p) :
    mapRefreshReply (refreshSides (.refresh ws j) {inp with files := files.toW} st)
      (actionsPlan (refreshActsOnRK rows hotRep {inp with files := files.toW} j ws o l st)) = p := by
  by_cases hf : (frontierRd R).length = 1
  · obtain ⟨h,hfr⟩ := List.length_eq_one_iff.1 hf
    simp only [routeAll, hfr] at hr
    cases hs : singleAny R rows inp files j ws n h with
    | none => simp only [hs, Option.map_none] at hr; cases hr
    | some acts =>
      simp only [hs, Option.map_some] at hr
      rw [← Option.some.inj hr]
      exact route_single hl I hR rows inp files j ws n h o l acts hd hb hn hfr hs
  · unfold routeAll at hr
    split at hr
    · rename_i h he
      exact (hf (by simp [he])).elim
    · contradiction

def tryPlan (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) : Option Plan :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if !R.main.contains n then none else
    routeAll R rows {PreviewRd.replyInput inp with now} inp.files json ws n
  | _ => none

set_option maxHeartbeats 1000000 in
theorem tryPlan_sound {R : Rd} {st : FState} {o l : ByteArray}
    (hl : FState.loadB o l = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (j : Bool) (inp : InputB) (p : Plan)
    (hg : (prov && readGate R) = true)
    (hr : tryPlan R rows now ws j inp = some p) :
    daemonPlan prov (some rows) now (.agent (.refresh ws j) inp) ⟨o,l,.ok st⟩ = p := by
  unfold tryPlan at hr
  split at hr
  · cases hr
  · next hd =>
    have hd' : (splitPath (wsDir ws)).contains ".mochi" = false := Bool.eq_false_iff.2 hd
    cases hb : Base.parse inp.base.toList with
    | none => simp only [hb] at hr; cases hr
    | some b =>
      cases b with
      | head ds => simp only [hb] at hr; cases hr
      | change n =>
        simp only [hb] at hr
        split at hr
        · cases hr
        · next hn =>
          have hn' : st.mainSet.contains n = true := by
            rw [← readMainHas_eq hR I]
            simpa [readMainHas] using hn
          rw [daemon_refresh_post prov rows now st o l inp ws j (by simpa only [readGate_eq hR] using hg)]
          have hi : ({ {PreviewRd.replyInput inp with now} with files := WorkspaceB.toW inp.files } : Input) =
              {inp.toInput with now} := by
            simp only [PreviewRd.replyInput_eq, InputB.toInput, WorkspaceB.toW, Mochi.Remote.bl, BA.toList_eq]
          have he := routeAll_sound hl I hR rows {PreviewRd.replyInput inp with now} inp.files j ws n
            ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ p hd' hb hn' hr
          rw [hi] at he
          exact he
end Mochi.Foot.RefreshRd
