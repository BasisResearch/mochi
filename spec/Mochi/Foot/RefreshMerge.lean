import Mochi.Foot.RefreshFast
import Mochi.Foot.ResolveExtra
import Mochi.Foot.MergeObj
namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def mergeObj (R : Rd) (ag it : String) : CObj := ReplyRd.mergeOn R (frontierRd R) ⟨ag,it⟩

theorem frontier_mem (R : Rd) (d : Nat) (hd : d ∈ frontierRd R) : d ∈ R.main.toList := by
  exact (List.mem_filter.1 hd).1

theorem merge_exists {R : Rd} {s : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok s) (I : s.Inv) (hR : R.Agrees s) (ag it : String)
    (hh : R.hasObj (objHash (cobjC.enc (mergeObj R ag it))) = false) :
    ∃ u, s.extend [cobjC.enc (mergeObj R ag it)]
       ([Record.submit (objHash (cobjC.enc (mergeObj R ag it))), Record.land R.nextChange].map
          (Record.codec Codec.bytes).enc) = .ok u ∧
      (result R (mergeObj R ag it)).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      ∃ ob2 lb2 : ByteArray, FState.loadB ob2 lb2 = .ok u := by
  apply result_ok hl I hR (mergeObj R ag it) rfl ?_ ?_ ?_ hh
  · intro d hd
    apply (I.mainSet d).2
    rw [← hR.main]
    exact frontier_mem R d hd
  · exact (ReplyRd.mergeOn_ids R _ _).1
  · exact (ReplyRd.mergeOn_ids R _ _).2

-- Link the executable merge to the already certified extend witness.
theorem merge_do {R : Rd} {s u : FState} (hR : R.Agrees s) (I : s.Inv) (ag it : String)
    (hp : s.objs.putObj cobjC (mergeObj R ag it) =
      some (objHash (cobjC.enc (mergeObj R ag it)),
        ⟨(objHash (cobjC.enc (mergeObj R ag it)), (cobjC.enc (mergeObj R ag it)).toByteArray) :: s.objs.objs⟩))
    (he : s.extend [cobjC.enc (mergeObj R ag it)]
       ([Record.submit (objHash (cobjC.enc (mergeObj R ag it))), Record.land R.nextChange].map
          (Record.codec Codec.bytes).enc) = .ok u) :
    s.doMergeHeads ag it = .ok (u, landActions (mergeObj R ag it) none) := by
  have hobj : (mergeObj R ag it) = s.mergeObj ⟨ag,it⟩ := by
    rw [mergeObj, frontierRd_eq hR, ReplyRd.mergeOn_eq hR I]
  have hc : (mergeObj R ag it).id = R.nextChange := rfl
  let obj := mergeObj R ag it
  let objs : FObjs := ⟨(objHash (cobjC.enc obj), (cobjC.enc obj).toByteArray) :: s.objs.objs⟩
  change s.objs.putObj cobjC obj = some (objHash (cobjC.enc obj), objs) at hp
  have hg := FObjs.getObj_putObj cobjC hp
  have hpraw := hp
  change FObjs.put (cobjC.enc obj) s.objs = some (objHash (cobjC.enc obj), objs) at hpraw
  have he' := he
  change s.extend [cobjC.enc obj]
    ([Record.submit (objHash (cobjC.enc obj)), Record.land obj.id].map (Record.codec Codec.bytes).enc) = .ok u at he'
  unfold FState.extend at he'
  simp only [List.foldlM_cons, List.foldlM_nil, hpraw, Option.map_some, pure, bind, Option.bind,
    List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, Codec.decode_encode] at he'
  cases hs : ({s with objs} : FState).submit obj with
  | none =>
    simp only [FState.replay, hg, hs, pure, Except.pure, bind, Except.bind] at he'
    cases he'
  | some t =>
    cases hland : t.land obj.id with
    | none =>
      simp only [FState.replay, hg, hs, pure, Except.pure, bind, Except.bind, FState.land_log, hland] at he'
      cases he'
    | some v =>
      have hex := extend_submit_land hp hs hland
      change s.extend [cobjC.enc obj] _ = .ok _ at hex
      have hu : u = ({v with log := s.log ++ [.submit (objHash (cobjC.enc obj)),.land obj.id]} : FState) := by
        rw [hc] at hex
        rw [he] at hex
        exact Except.ok.inj hex
      rw [hu]
      unfold FState.doMergeHeads
      dsimp only
      rw [← hobj, hp]
      dsimp only
      rw [hs]
      have hi : s.nextChange = obj.id := by rw [hc, hR.nextChange]
      rw [hi]
      dsimp only
      rw [hland]
      simp [obj, landActions, snapshotActionsRd, String.append_assoc, pure, Except.pure,
        show (toString " landed" ++ toString "\n") = toString " landed\n" from by decide]

theorem stale_no_reads (R : Rd) (c : Change Mochi.Impl.R) (hc : c.reads = []) :
    ReportRd.stale R c = [] := by
  have hn : (ReplyRd.store R).filterMap (fun _ => (none : Option (ChangeId × List Path))) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro _ _
    rfl
  cases hd : c.deps with
  | nil => simp [ReportRd.stale, hd, ReportRd.staleF, ReportRd.staleIx, staleIxG, staleByG, staleByH, Forge.Thin.thin, hc, ReplyRd.scan_eq, hn]
  | cons d ds =>
    cases ds with
    | nil => simp [ReportRd.stale, hd, ReportRd.staleF, ReportRd.staleIx, staleIxG, staleByG, staleByH, Forge.Thin.thin, hc, ReplyRd.scan_eq, hn]
    | cons e es => simp [ReportRd.stale, hd, ReportRd.staleF, ReportRd.staleIx, staleIxG, staleByG, staleByH, Forge.Thin.thin, hc, ReplyRd.scan_eq, hn]


theorem merge_ready {R : Rd} {s : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok s) (I : s.Inv) (hR : R.Agrees s) (ag it : String)
    (hh : R.hasObj (objHash (cobjC.enc (mergeObj R ag it))) = false) :
    ∃ u, mergeHeadsOn s ag it = landActions (mergeObj R ag it) none ∧
      afterOn s (landActions (mergeObj R ag it) none) = some (.ok u) ∧
      (result R (mergeObj R ag it)).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      ∃ ob2 lb2 : ByteArray, FState.loadB ob2 lb2 = .ok u := by
  obtain ⟨u, he, hA, Iu, Cu, ob2, lb2, hlu⟩ := merge_exists hl I hR ag it hh
  have hp := putObj_of_absent s (mergeObj R ag it) (obj_absent_of_hasObj_false hR _ hh)
  have hm := merge_do hR I ag it hp he
  refine ⟨u, ?_, ?_, hA, Iu, Cu, ob2, lb2, hlu⟩
  · rw [mergeHeadsOn, hm]
  · rw [after_landActions]
    exact congrArg some he

/-- A planner hands a merge to the loaded store when its object is there already, or when a key
it writes does not read clean once it lands (which only a malformed store can do: `settleB`
keeps an edit only if the tree flattens, and settles each file with one agreed document). -/
def mergeBlocked (R : Rd) (o : CObj) : Bool :=
  R.hasObj (objHash (cobjC.enc o)) ||
    !(keys (Mochi.Forge.Thin.expandT o)).all (ReportRd.clean (result R o))

theorem mergeBlocked_false {R : Rd} {o : CObj} (h : mergeBlocked R o = false) :
    R.hasObj (objHash (cobjC.enc o)) = false ∧
      (keys (Mochi.Forge.Thin.expandT o)).all (ReportRd.clean (result R o)) = true := by
  simpa only [mergeBlocked, Bool.or_eq_false_iff, Bool.not_eq_false'] using h

/-- The change the merge lands, as its report reads it. -/
def mergeChange (R : Rd) (ag it : String) : Change Mochi.Impl.R :=
  ReportRd.expand (result R (mergeObj R ag it)) (mergeObj R ag it)

theorem mergeChange_writes (R : Rd) (ag it : String) :
    (mergeChange R ag it).writes = (Mochi.Forge.Thin.expandT (mergeObj R ag it)).writes := by
  have h : Mochi.Forge.Thin.thin (mergeChange R ag it) = Mochi.Forge.Thin.expandT (mergeObj R ag it) := by
    simp only [mergeChange, ReportRd.expand, Mochi.Forge.Thin.thin, Mochi.Forge.Thin.expandT,
      Mochi.Forge.Thin.expandEditsF_thin]
  rw [← h]
  simp only [Change.writes, Mochi.Forge.Thin.thin, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_def, Mochi.Forge.Thin.thinE]
  first | rfl | (split <;> simp_all) | (cases e; rfl)

theorem merge_report (R : Rd) (ag it : String)
    (hc : (keys (Mochi.Forge.Thin.expandT (mergeObj R ag it))).all
      (ReportRd.clean (result R (mergeObj R ag it))) = true) :
    ReportRd.report (result R (mergeObj R ag it)) R.nextChange =
      .ok (mergeChange R ag it, (⟨[.clean],[],[]⟩ : Report)) := by
  let A := result R (mergeObj R ag it)
  have hm : A.main.toList.getLast? = some R.nextChange := by
    change (R.main.push R.nextChange).toList.getLast? = _
    rw [Array.toList_push]
    simp
  have ho : A.obj R.nextChange = some (mergeObj R ag it) := by
    change (if R.nextChange == R.nextChange then some _ else _) = _
    simp
  have hch : ReportRd.change A R.nextChange = some (mergeChange R ag it) := by
    unfold ReportRd.change
    rw [ho]
    rfl
  have hk : (keys (mergeChange R ag it)).filter (fun p => !ReportRd.clean A p) = [] := by
    apply List.filter_eq_nil_iff.2
    intro p hp
    have hp' : p ∈ keys (Mochi.Forge.Thin.expandT (mergeObj R ag it)) := by
      rw [mem_keys] at hp ⊢
      rwa [← mergeChange_writes]
    simp [show ReportRd.clean A p = true from List.all_eq_true.1 hc p hp']
  change ReportRd.report A R.nextChange = _
  simp only [ReportRd.report, hm, ne_eq, not_true_eq_false, ite_false, hch]
  rw [stale_no_reads A (mergeChange R ag it) rfl, hk]
  rfl


theorem report_some_hot {A : Rd} {s : FState} (hA : A.Agrees s) (I : s.Inv) (C : CacheShape s)
    (i : Nat) (c : Change Mochi.Impl.R) (r : Report) (hr : ReportRd.report A i = .ok (c,r)) :
    hotRep s i = .ok (s,c,r) := by
  rw [ReportRd.report_eq hA I C] at hr
  cases hp : hotRep s i with
  | error e => simp only [hp, Except.map] at hr; cases hr
  | ok x =>
    obtain ⟨s',c',r'⟩ := x
    have hs := hotRep_state hp
    subst s'
    simp only [hp, Except.map] at hr
    have he := Except.ok.inj hr
    cases he
    rfl

theorem merge_rows {R : Rd} {s u : FState} (hR : R.Agrees s)
    (hA : (result R (mergeObj R ag it)).Agrees u) (Iu : u.Inv) (Cu : CacheShape u)
    (hk : (keys (Mochi.Forge.Thin.expandT (mergeObj R ag it))).all
      (ReportRd.clean (result R (mergeObj R ag it))) = true)
    (rows : List (ChangeId × List Flag)) : extendRows u (mainOf s).length rows = rows := by
  have hm : mainOf u = mainOf s ++ [R.nextChange] := by
    rw [mainOf, ← hA.main]
    change (R.main.push R.nextChange).toList = mainOf s ++ [R.nextChange]
    rw [Array.toList_push, hR.main]
    rfl
  have hr := report_some_hot hA Iu Cu R.nextChange (mergeChange R ag it) (⟨[.clean],[],[]⟩ : Report)
    (merge_report R ag it hk)
  rw [ResolveRd.extendRows_one (mainOf s) R.nextChange hm _ _ hr rows]
  simp [rowOf]

end Mochi.Foot.PreviewRd

namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def multi (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n : Nat) : Option (List Action) :=
  let o := PreviewRd.mergeObj R (wsId ws) "merge heads"
  if PreviewRd.mergeBlocked R o then none else
  let A := PreviewRd.result R o
  (single A rows inp files json ws n o.id).map fun ys =>
    mergeThen json (PreviewRd.landActions o none) ys

set_option maxHeartbeats 1000000 in
theorem multi_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n : Nat) (o l : Thunk Bytes) (acts : List Action)
    (hr : multi R rows inp files json ws n = some acts) :
    refreshMergeOnRK rows hotRep {inp with files := files.toW} json ws o l st n = acts := by
  unfold multi at hr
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
    change (single A rows inp files json ws n obj.id).map
      (fun ys => mergeThen json (PreviewRd.landActions obj none) ys) = some acts at hr
    cases hs : single A rows inp files json ws n obj.id with
    | none => simp only [hs, Option.map_none] at hr; cases hr
    | some ys =>
      simp only [hs, Option.map_some] at hr
      let d1 : Disk := (⟨o.get,l.get⟩ : Disk).performAll (PreviewRd.landActions obj none)
      have hy := single_sound hu Iu hA rows inp files json ws n obj.id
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

set_option maxHeartbeats 1000000 in
theorem daemon_refresh_multi_clean (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (st u : FState) (o l : ByteArray) (inp : InputB) (ws : String) (j : Bool) (n : Nat)
    (hg : (prov && hotGate st) = true)
    (hd : (splitPath (wsDir ws)).contains ".mochi" = false)
    (hb : Base.parse inp.base.toList = some (.change n))
    (hn : st.mainSet.contains n = true) (hf : st.frontier.length ≠ 1)
    (ha : afterOn st (mergeHeadsOn st (wsId ws) "merge heads") = some (.ok u))
    (hu : undecided u (some (u.nextChange - 1)) [] = []) :
    daemonPlan prov (some rows) now (.agent (.refresh ws j) inp) ⟨o,l,.ok st⟩ =
      actionsPlan (refreshMergeOnRK rows hotRep {inp.toInput with now} j ws
        ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st n) := by
  have hg' : prov = true ∧ hotGate st = true := by simpa only [Bool.and_eq_true] using hg
  obtain ⟨hprov,hgate⟩ := hg'
  subst prov
  cases hfr : st.frontier with
  | nil =>
    simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
      planOnBRR, agentOnBRR, runAOnGRR, runAOnGRK, runAOnGIK, runAOnGHK,
      refreshActsOnRK, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
      actionsPlan, refreshSides, refreshTarget, ACmd.json]
  | cons a ds =>
    cases ds with
    | nil => simp [hfr] at hf
    | cons b ds =>
      simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
        planOnBRR, agentOnBRR, runAOnGRR, runAOnGRK, runAOnGIK, runAOnGHK,
        refreshActsOnRK, ReqB.toReq, InputB.toInput, Mochi.Remote.bl, BA.toList_eq,
        actionsPlan, refreshSides, refreshTarget, ACmd.json]
end Mochi.Foot.RefreshRd
