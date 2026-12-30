import Mochi.Foot.RefreshMerge
import Mochi.Foot.RefreshConflict
import Mochi.Foot.RefreshReportDeferred
/-! Read continuations for single/multihead and clean/conflicted refreshes. -/
namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
def multiAny (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n : Nat) : Option (List Action) :=
  let o := PreviewRd.mergeObj R (wsId ws) "merge heads"
  if PreviewRd.mergeBlocked R o then none else
  let A := PreviewRd.result R o
  (singleAny A rows inp files json ws n o.id).map fun ys =>
    mergeThen json (PreviewRd.landActions o none) ys

set_option maxHeartbeats 1000000 in
theorem multiAny_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n : Nat) (o l : Thunk Bytes) (acts : List Action)
    (hr : multiAny R rows inp files json ws n = some acts) :
    refreshMergeOnRK rows hotRep {inp with files := files.toW} json ws o l st n = acts := by
  unfold multiAny at hr
  dsimp only at hr
  split at hr
  · cases hr
  · next hh =>
    let obj := PreviewRd.mergeObj R (wsId ws) "merge heads"
    let A := PreviewRd.result R obj
    obtain ⟨hh', hk⟩ := PreviewRd.mergeBlocked_false (Bool.eq_false_iff.2 hh)
    obtain ⟨u, hm, ha, hA, Iu, Cu, ob2, lb2, hu⟩ := PreviewRd.merge_ready hl I hR (wsId ws) "merge heads" hh'
    have hrows := PreviewRd.merge_rows hR hA Iu Cu hk rows
    have hcid : u.nextChange - 1 = obj.id := by
      rw [← hA.nextChange]
      change max R.nextChange (obj.id + 1) - 1 = obj.id
      change max R.nextChange (R.nextChange + 1) - 1 = R.nextChange
      rw [Nat.max_eq_right (Nat.le_succ R.nextChange)]
      rfl
    change (singleAny A rows inp files json ws n obj.id).map
      (fun ys => mergeThen json (PreviewRd.landActions obj none) ys) = some acts at hr
    cases hs : singleAny A rows inp files json ws n obj.id with
    | none => simp only [hs, Option.map_none] at hr; cases hr
    | some ys =>
      simp only [hs, Option.map_some] at hr
      let d1 : Disk := (⟨o.get,l.get⟩ : Disk).performAll (PreviewRd.landActions obj none)
      have hy := singleAny_sound hu Iu hA rows inp files json ws n obj.id
        (Thunk.pure d1.objs) (Thunk.pure d1.log) ys hs
      unfold refreshMergeOnRK
      rw [hm]
      have happ : snapAppends (PreviewRd.landActions obj none) = true := rfl
      simp only [happ, Bool.not_true, Bool.false_eq_true, ite_false, ha]
      rw [hrows, hcid, hy]
      exact Option.some.inj hr

end Mochi.Foot.RefreshRd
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
  | _ =>
    let obj := PreviewRd.mergeObj R (wsId ws) "merge heads"
    if PreviewRd.mergeBlocked R obj then none else
    let A := PreviewRd.result R obj
    (singleAny A rows inp files j ws n obj.id).map fun ys =>
      readPlan A inp files ws n obj.id (mergeThen j (PreviewRd.landActions obj none) ys)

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
theorem route_multi {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n : Nat) (o l : Thunk Bytes) (ys : List Action)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base = some (.change n)) (hn : st.mainSet.contains n = true)
    (hf : st.frontier.length ≠ 1)
    (hh : PreviewRd.mergeBlocked R (PreviewRd.mergeObj R (wsId ws) "merge heads") = false)
    (hs : singleAny (PreviewRd.result R (PreviewRd.mergeObj R (wsId ws) "merge heads")) rows inp files j ws n R.nextChange = some ys) :
    mapRefreshReply (refreshSides (.refresh ws j) {inp with files := files.toW} st)
      (actionsPlan (refreshActsOnRK rows hotRep {inp with files := files.toW} j ws o l st)) =
        readPlan (PreviewRd.result R (PreviewRd.mergeObj R (wsId ws) "merge heads")) inp files ws n R.nextChange
          (mergeThen j (PreviewRd.landActions (PreviewRd.mergeObj R (wsId ws) "merge heads") none)
            ys) := by
  let obj := PreviewRd.mergeObj R (wsId ws) "merge heads"
  let A := PreviewRd.result R obj
  obtain ⟨u, hm, ha, hA, Iu, Cu, ob2, lb2, hu⟩ := PreviewRd.merge_ready hl I hR (wsId ws) "merge heads" (PreviewRd.mergeBlocked_false hh).1
  have hcid : u.nextChange - 1 = obj.id := by
    rw [← hA.nextChange]
    change max R.nextChange (R.nextChange+1)-1 = R.nextChange
    rw [Nat.max_eq_right (Nat.le_succ R.nextChange)]
    rfl
  have ht : refreshTarget ws st = some (u,obj.id) := by
    unfold refreshTarget
    rw [hm]
    cases hfr : st.frontier with
    | nil => simp only [ha, hcid]
    | cons a ds =>
      cases ds with
      | nil => simp [hfr] at hf
      | cons b ds => simp only [ha, hcid]
  have hrm : multiAny R rows inp files j ws n
      = some (mergeThen j (PreviewRd.landActions obj none) ys) := by
    simp only [multiAny, hh, Bool.false_eq_true, ite_false,
      show (PreviewRd.mergeObj R (wsId ws) "merge heads").id = R.nextChange from rfl, hs, Option.map_some]
    rfl
  have hr := multiAny_sound hl I hR rows inp files j ws n o l _ hrm
  change _ = readPlan A inp files ws n obj.id _
  rw [readPlan_eq hA Iu inp files ws j n obj.id hb ht]
  have he : refreshActsOnRK rows hotRep {inp with files := files.toW} j ws o l st =
      refreshMergeOnRK rows hotRep {inp with files := files.toW} j ws o l st n := by
    simp only [refreshActsOnRK, hd, Bool.false_eq_true, ite_false, hb, hn, Bool.not_true]
    cases hfr : st.frontier with
    | nil => rfl
    | cons a ds =>
      cases ds with
      | nil => simp [hfr] at hf
      | cons b ds => rfl
  rw [he, hr]
end Mochi.Foot.RefreshRd
namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem routeAll_multi (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n : Nat) (hf : (frontierRd R).length ≠ 1) :
    routeAll R rows inp files j ws n =
      (if PreviewRd.mergeBlocked R (PreviewRd.mergeObj R (wsId ws) "merge heads") then none else
        (singleAny (PreviewRd.result R (PreviewRd.mergeObj R (wsId ws) "merge heads")) rows inp files j ws n R.nextChange).map
          fun ys => readPlan (PreviewRd.result R (PreviewRd.mergeObj R (wsId ws) "merge heads")) inp files ws n R.nextChange
            (mergeThen j (PreviewRd.landActions (PreviewRd.mergeObj R (wsId ws) "merge heads") none)
              ys)) := by
  unfold routeAll
  cases hfr : frontierRd R with
  | nil => rfl
  | cons a ds =>
    cases ds with
    | nil => simp [hfr] at hf
    | cons b ds => rfl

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
  · rw [routeAll_multi R rows inp files j ws n hf] at hr
    split at hr
    · cases hr
    · next hh =>
      cases hs : singleAny (PreviewRd.result R (PreviewRd.mergeObj R (wsId ws) "merge heads")) rows inp files j ws n R.nextChange with
      | none => simp only [hs, Option.map_none] at hr; cases hr
      | some ys =>
        simp only [hs, Option.map_some] at hr
        rw [← Option.some.inj hr]
        have hf' : st.frontier.length ≠ 1 := by simpa only [frontierRd_eq hR] using hf
        exact route_multi hl I hR rows inp files j ws n o l ys hd hb hn hf' (Bool.eq_false_iff.2 hh) hs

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
