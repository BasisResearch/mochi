import Mochi.Foot.PreviewKeys
import Mochi.Foot.LandDropKeys
import Mochi.Foot.TreeQueryReader
import Mochi.Foot.TreeQueryAdmission
import Mochi.Foot.LocalLandPrepared
import Mochi.Foot.BranchPreview

set_option maxHeartbeats 2000000

namespace Mochi.Foot.TreeQueryLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def advance (tab : Option TabI) (cache : KeyCache) (N : Rd) (o : CObj) : Option TabI :=
  advanceFlatParentRaw (cache.add o) (PreviewRd.result N o) (UFlatRetry.kept tab N)

theorem advance_eq (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (tab : Option TabI) (cache : KeyCache) (R : Rd) (o : CObj)
    (hf : (LandState.treeOps R o).map g = LandState.treeOps R o)
    (V : TreeReadMap.Valid g (PreviewRd.result R o))
    {u : FState} {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok u)
    (I : u.Inv) (hA : (PreviewRd.result R o).Agrees u) (hc : cache.Valid R) :
    advance tab cache (TreeReadMap.reader g R) o = UFlatRetry.advance tab cache R o := by
  have hk : UFlatRetry.kept tab (TreeReadMap.reader g R) = UFlatRetry.kept tab R := rfl
  unfold advance UFlatRetry.advance advanceFlatParent
  rw [TreeReadMap.result g hid R o hf,hk,
    snapshotKeysReader_eq hl I hA (cache.add o) (cache.add_result_valid R hc o)]
  exact TreeReadMap.advanceRaw g _ V _ _

def checked (tab : Option TabI) (cache : KeyCache) (R N : Rd) (P : SidePatch)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, NativeThin.ExtraThin (extra R)) : Option (List Action × CObj) :=
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !N.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab N P (mkWorkspaceB pr.1) on ag it rd
  if N.hasObj (objHash (cobjC.enc o)) then none else
  let A := WriteTreeMemo.reader (PreviewKeys.result cache N o) o.id
  let added := cache.add o
  let advanced := BranchPreview.advance added A (UFlatRetry.kept tab N)
  let stored := LandDropKeys.land advanced added A o inp json ws dir on pr.2 extra h
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if UFlatRetry.retry advanced added A ag it b files == some (some o.id) then some (stored.1,o) else none
  else none

theorem snapshot_fresh {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) (P : SidePatch) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    ∀ e ∈ (SnapshotArrays.snapshot tab R P W on ag it rd).edits, st.nextId ≤ e.id := by
  rw [SnapshotArrays.snapshot_eq,PatchFlatLand.snapshot_plain_eq tab I hR ht,
    UntouchedRd.snapshot_eq hR I]
  exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).1

theorem checked_map {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId R)
    (B : TreePastSafe.KeyBound index st.nextId)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R) (P : SidePatch)
    (hp : P[treePath]? = none) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, NativeThin.ExtraThin (extra R))
    (he : ∀ R, TreeReadMap.Valid (TreePastSafe.retain index) R →
      extra (TreeReadMap.reader (TreePastSafe.retain index) R) = extra R) :
    (checked tab cache R (TreeReadMap.reader (TreePastSafe.retain index) R) P inp json ws dir files pr b on ag it rd extra h).map Prod.fst =
      ReplyTabPlan.checked tab cache R P inp json ws dir files pr b on ag it rd extra h := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hs := TreeReadMap.snapshot g R V tab P hp (mkWorkspaceB pr.1) on ag it rd
  let o := SnapshotArrays.snapshot tab R P (mkWorkspaceB pr.1) on ag it rd
  have hf := snapshot_fresh I hR tab ht P (mkWorkspaceB pr.1) on ag it rd
  have hf' : (LandState.treeOps R o).map g = LandState.treeOps R o := TreePastSafe.fresh_fixed B hf
  have Vp : TreeReadMap.Valid g (PreviewRd.result R o) :=
    TreePastSafe.valid (TreePastSafe.after_safe H o (TreePastSafe.fresh_safe B hf) _ _)
  have ha : PreviewRd.result (TreeReadMap.reader g R) o = TreeReadMap.reader g (PreviewRd.result R o) :=
    TreeReadMap.result g (TreePastSafe.retain_id index) R o hf'
  have hstored := TreeReadMap.landCertified g (PreviewRd.result R o) Vp
    (UFlatRetry.advance tab cache R o) (cache.add o) o inp json ws dir on pr.2 extra h
    (he _ Vp)
  dsimp only [g,o] at hs ha hstored Vp
  have hm : (TreeReadMap.reader (TreePastSafe.retain index) R).main = R.main := rfl
  have hh : (TreeReadMap.reader (TreePastSafe.retain index) R).hasObj = R.hasObj := rfl
  unfold checked ReplyTabPlan.checked
  have kv : cache.Valid (TreeReadMap.reader (TreePastSafe.retain index) R) := hc
  simp only [hs,PreviewKeys.result_eq cache _ _ kv,WriteTreeMemo.reader_eq,hm,hh]
  split
  · simp_all only [ite_true,Option.map_none]
  · split
    · simp_all only [ite_true,ite_false,Option.map_none]
    · split
      · simp_all only [ite_true,ite_false,Option.map_none]
      · next hnone hmain hh =>
        have hm' : ∀ i, on = some i → R.main.contains i = true := by
          intro i hi
          cases on with
          | none => cases hi
          | some j => cases hi; simpa using hmain
        have ho := PatchFlatLand.snapshot_plain_eq tab I hR ht P (mkWorkspaceB pr.1) on ag it rd
        rw [← SnapshotArrays.snapshot_eq] at ho
        have hh' : R.hasObj (objHash (cobjC.enc (UntouchedRd.snapshot R P (mkWorkspaceB pr.1) on ag it rd))) = false := by
          rw [← ho]
          exact Bool.eq_false_iff.mpr hh
        obtain ⟨u,hext,hA,Iu,_,ob2,lb2,hlu⟩ := UntouchedRd.result_ok hl I hR P (mkWorkspaceB pr.1) on ag it rd hm' hh'
        rw [← ho] at hA hext
        have hadv := advance_eq (TreePastSafe.retain index) (TreePastSafe.retain_id index) tab cache R o hf' Vp hlu Iu hA hc
        have hv := flatPrefix_extend (UFlatRetry.kept_ok tab ht)
          (UFlatRetry.kept_main tab hR) I Iu hext
        have hb := BranchPreview.advance_eq hlu Iu hA (cache.add o)
          (cache.add_result_valid R hc o) _ hv (TreePastSafe.retain index)
        have hk : UFlatRetry.kept tab (TreeReadMap.reader (TreePastSafe.retain index) R) =
            UFlatRetry.kept tab R := rfl
        unfold advance at hadv
        dsimp only [o] at hadv hb
        rw [ha,hk] at hadv
        have hc' : (cache.add o).Valid (TreeReadMap.reader (TreePastSafe.retain index)
            (PreviewRd.result R o)) := cache.add_result_valid R hc o
        dsimp only [o] at hc'
        simp only [ha,hk,hb,hadv,LandDropKeys.land_eq _ _ hc',hstored,TreeReadMap.flatRetry (TreePastSafe.retain index) _ Vp,
          TreeReadMap.modeEditsRd (TreePastSafe.retain index) _ Vp]
        repeat' split
        all_goals simp_all only [ite_true,ite_false,Option.map_none,Option.map_some]

theorem checked_candidate {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : TreeReadMap.Valid g R)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (P : SidePatch)
    (hp : P[treePath]? = none) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (pr : WorkspaceB × List (List String × String)) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, NativeThin.ExtraThin (extra R)) {acts : List Action} {o : CObj}
    (hc : checked tab cache R (TreeReadMap.reader g R) P inp json ws dir files pr b on ag it rd extra h = some (acts,o)) :
    (∀ e ∈ o.edits, st.nextId ≤ e.id) ∧
      ∃ u, st.extend [cobjC.enc o] (TreeQueryAdmission.records o) = .ok u ∧
        (PreviewRd.result R o).Agrees u := by
  unfold checked at hc
  rw [TreeReadMap.snapshot g R V tab P hp] at hc
  have hmain : (TreeReadMap.reader g R).main = R.main := rfl
  have hobj : (TreeReadMap.reader g R).hasObj = R.hasObj := rfl
  simp only [hmain,hobj] at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · next hm =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hm
      split at hc
      · cases hc
      · next hh =>
        split at hc
        · split at hc
          · cases hc
          · split at hc
            · cases hc
              refine ⟨snapshot_fresh I hR tab ht P _ on ag it rd,?_⟩
              have ho := PatchFlatLand.snapshot_plain_eq tab I hR ht P (mkWorkspaceB pr.1) on ag it rd
              rw [← SnapshotArrays.snapshot_eq] at ho
              have hh' : R.hasObj (objHash (cobjC.enc (UntouchedRd.snapshot R P (mkWorkspaceB pr.1) on ag it rd))) = false := by
                rw [← ho]
                exact Bool.eq_false_iff.mpr hh
              obtain ⟨u,he,hu,_⟩ := UntouchedRd.result_ok hl I hR P (mkWorkspaceB pr.1) on ag it rd hm' hh'
              rw [← ho] at he hu
              exact ⟨u,he,hu⟩
            · cases hc
        · cases hc

def acts (tab : Option TabI) (cache : KeyCache) (R N : Rd) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) :
    Option (List Action × Option CObj) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    if RetryRd.findKeys cache N (ag.getD (wsId ws)) it b files == some none &&
        UntouchedRd.retry cache N (ag.getD (wsId ws)) it b files == some none then
      if !(baseOnRd N b).2 then
        some (failA json "main has moved since this workspace was checked out from the head; make a new workspace",none)
      else
        let on := (baseOnRd N b).1
        let rd := rd ++ parseReads inp.reads
        let gr := WriteReadCache.graphA tab N inp files on rd
        let fs := WriteReadCache.fields tab N on files
        let pr := P4TabRead.on tab N files on
        let us := Foot.undecidedTab tab N on []
        let la := PatchFlatLand.leftAloneIf tab N (mkWorkspaceB pr.1) on us
        if !(undecidedOf la us).isEmpty then some (failA json (undecidedMsg (undecidedOf la us)),none) else
        (checked tab cache R N (UntouchedRd.patch N la) inp json (wsId ws) dir files pr b on (ag.getD (wsId ws)) it (rd ++ gr)
          (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
          (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)).map fun (a,o) => (a,some o)
    else none

theorem acts_map {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId R)
    (B : TreePastSafe.KeyBound index st.nextId)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid R)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) :
    (acts tab cache R (TreeReadMap.reader (TreePastSafe.retain index) R) inp files ws ag it rd json).map Prod.fst =
      ReplyTabPlan.acts tab cache R inp files ws ag it rd json := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  change (acts tab cache R (TreeReadMap.reader g R) inp files ws ag it rd json).map Prod.fst = _
  have hb (b) : baseOnRd (TreeReadMap.reader g R) b = baseOnRd R b := rfl
  have ck (P : SidePatch) (hp : P[treePath]? = none) (pr : WorkspaceB × List (List String × String))
      (b : Base) (on : Option ChangeId) (rd gr : List (List String))
      (fs : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) × List (List String) × List (List String × String)) :=
    checked_map hl I hR index H B tab ht cache hc P hp inp json (wsId ws) (wsDir ws) files pr b on
      (ag.getD (wsId ws)) it (rd ++ gr) (NativeLand.callback inp files json gr fs.1 fs.2.1 fs.2.2)
      (NativeThin.callback_thin inp files json gr fs.1 fs.2.1 fs.2.2)
      (fun R V => TreeReadMap.callback g R V inp files json gr fs.1 fs.2.1 fs.2.2)
  unfold acts ReplyTabPlan.acts
  simp only [LandBase.p4_eq tab I hR ht,TreeReadMap.retryFind g R V,TreeReadMap.retryAny g R V,hb,
    TreeReadMap.graph g R V,TreeReadMap.fields g R V,TreeReadMap.p4On g R V,
    TreeReadMap.undecided g R V,TreeReadMap.leftAloneIf g R V,TreeReadMap.patch]
  split
  · simp_all only [ite_true,Option.map_none]
  · split
    · simp_all only [ite_true,ite_false,Option.map_none]
    · split
      · split
        · simp_all only [ite_true,ite_false,Option.map_some]
        · split
          · simp_all only [ite_true,ite_false,Bool.false_eq_true,Option.map_some]
          · simp_all only [ite_true,ite_false,Bool.false_eq_true,Option.map_map]
            exact ck _ (TreeReadMap.patch_root R _) _ _ _ _ _ _
      · simp_all only [ite_true,ite_false,Bool.false_eq_true,Option.map_none]

theorem acts_candidate {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : TreeReadMap.Valid g R)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache)
    (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) {a : List Action} {o : CObj}
    (ha : acts tab cache R (TreeReadMap.reader g R) inp files ws ag it rd json = some (a,some o)) :
    (∀ e ∈ o.edits, st.nextId ≤ e.id) ∧
      ∃ u, st.extend [cobjC.enc o] (TreeQueryAdmission.records o) = .ok u ∧
        (PreviewRd.result R o).Agrees u := by
  by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
  · simp only [acts,hd,ite_true] at ha
    cases ha
  · simp only [acts,hd,Bool.false_eq_true,ite_false] at ha
    cases hb : Base.parse inp.base with
    | none => simp only [hb] at ha; cases ha
    | some b =>
      simp only [hb] at ha
      split at ha
      · split at ha
        · cases ha
        · split at ha
          · cases ha
          · obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp ha
            rcases x with ⟨a',o'⟩
            cases he
            exact checked_candidate hl I hR g V tab ht cache _
              (TreeReadMap.patch_root _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ hx
      · cases ha

@[noinline] def nativePlan (tab : Option TabI) (cache : KeyCache) (N : Rd) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.land ws ag it rd j) inp =>
    if prov && cachedGate cache D.reads then
      match acts tab cache D.reads N {inp.meta with now} inp.files ws ag it rd j with
      | some (a,co) =>
        let p := actionsPlan a
        let admit := match co with
          | none => admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
          | some o => TreeQueryAdmission.prepared D N (PreviewKeys.result cache N o) o
              (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p
        if admit then p else RdMachine.compatibilityPlanU prov rows now req S
      | none => RdMachine.compatibilityPlanU prov rows now req S
    else RdMachine.compatibilityPlanU prov rows now req S
  | _,_ => LocalLand.inner tab cache prov rows now req S

theorem nativePlan_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId D.reads)
    (B : TreePastSafe.KeyBound index st.nextId)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid D.reads)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool)
    (inp : InputB) (S : RdMachine.SnapF) (hS : S.rd = .ok D) :
    nativePlan tab cache (TreeReadMap.reader (TreePastSafe.retain index) D.reads) prov rows now
      (.agent (.land ws ag it rd json) inp) S =
      ReplyTabPlan.nativePlan tab cache prov rows now (.agent (.land ws ag it rd json) inp) S := by
  let g := TreePastSafe.retain index
  change nativePlan tab cache (TreeReadMap.reader g D.reads) prov rows now
    (.agent (.land ws ag it rd json) inp) S = _
  have V := TreePastSafe.valid H
  have hm := acts_map hl I hD.reads index H B tab ht cache hc {inp.meta with now} inp.files ws ag it rd json
  unfold nativePlan ReplyTabPlan.nativePlan
  simp only [hS,ReplyTabPlan.tryLand]
  split
  · cases ha : acts tab cache D.reads (TreeReadMap.reader g D.reads) {inp.meta with now} inp.files ws ag it rd json with
    | none =>
      rw [ha] at hm
      simp only [Option.map_none] at hm
      rw [← hm]
    | some x =>
      rcases x with ⟨a,co⟩
      rw [ha] at hm
      simp only [Option.map_some] at hm
      rw [← hm]
      cases co with
      | none => rfl
      | some o =>
        obtain ⟨hf,u,he,hu⟩ := acts_candidate hl I hD.reads g V tab ht cache _ _ _ _ _ _ _ ha
        have hp : (LandState.treeOps D.reads o).map g = LandState.treeOps D.reads o := TreePastSafe.fresh_fixed B hf
        have Vp : TreeReadMap.Valid g (PreviewRd.result D.reads o) :=
          TreePastSafe.valid (TreePastSafe.after_safe H o (TreePastSafe.fresh_safe B hf) _ _)
        have hq : TreeQueryAdmission.prepared D (TreeReadMap.reader g D.reads)
            (PreviewRd.result (TreeReadMap.reader g D.reads) o) o
            (TreeGate.checkedReqB (.agent (.land ws ag it rd json) inp))
            (RepairGate.baseReqB (.agent (.land ws ag it rd json) inp)) (actionsPlan a) =
            admitRd D (TreeGate.checkedReqB (.agent (.land ws ag it rd json) inp))
              (RepairGate.baseReqB (.agent (.land ws ag it rd json) inp)) (actionsPlan a) := by
          rw [TreeReadMap.result g (TreePastSafe.retain_id _) D.reads o hp]
          exact TreeQueryAdmission.prepared_eq hl I hD g V o he hu Vp _ _ _
        have kv : cache.Valid (TreeReadMap.reader g D.reads) := hc
        simp only [PreviewKeys.result_eq cache _ o kv,hq]
  · rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (N : Rd) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ =>
    ResolveSidesRd.addB req S.rd (ResolveSeen.reads req S.rd
      (ResolveAtomic.guardB req (nativePlan tab cache N prov rows now req S)))
  | _ => LocalLand.plan tab cache prov rows now req S

theorem plan_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId D.reads)
    (B : TreePastSafe.KeyBound index st.nextId)
    (tab : Option TabI) (ht : TabIFor st tab) (cache : KeyCache) (hc : cache.Valid D.reads)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (S : RdMachine.SnapF) (hS : S.rd = .ok D) :
    plan tab cache (TreeReadMap.reader (TreePastSafe.retain index) D.reads) prov rows now req S =
      LocalLand.plan tab cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j =>
      have hd : LocalLand.streamStore D = D := by
        unfold LocalLand.streamStore
        rw [tipRead_eq I hD.reads]
      have hs : ({S with rd := S.rd.map LocalLand.streamStore} : RdMachine.SnapF) = S := by
        have he : S.rd.map LocalLand.streamStore = S.rd := by simp only [hS,Except.map,hd]
        rw [he]
      simp only [plan,LocalLand.plan,LocalLand.inner,hs]
      rw [nativePlan_eq hl I hD index H B tab ht cache hc prov rows now ws ag it rd j inp S hS]

#print axioms advance_eq
#print axioms checked_map
#print axioms checked_candidate
#print axioms acts_map
#print axioms nativePlan_eq
#print axioms plan_eq
end Mochi.Foot.TreeQueryLand
