import Mochi.Foot.TreeQueryReader
import Mochi.Foot.TreeQueryAdmission
import Mochi.Foot.TreeReadMapResolve

namespace Mochi.Foot.TreeQueryResolve
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.TreeReadMap
open Mochi.Forge.HeadTree
set_option maxHeartbeats 2000000

theorem tabView_none (R : Rd) (on : Option ChangeId) :
    ReplyTabView.view none R on = ReplyRd.view R on :=
  RefreshByteViews.view_eq R on

theorem indexed_none (cache : KeyCache) (R : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : Agent.Extra)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change Mochi.Impl.R × Report)) :
    ReplyTabPlan.replyIndexed none cache R inp json ws dir cid extra dropped retry rep =
      NativeThin.replyIndexed cache R inp json ws dir cid extra dropped retry rep := by
  simp only [ReplyTabPlan.replyIndexed,ReplyTabPlan.replyIndexedWith,NativeThin.replyIndexed,tabView_none]
  rfl

theorem certified_none (cache : KeyCache) (R : Rd) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, NativeThin.ExtraThin (extra R)) :
    ReplyTabPlan.landCertified none cache R o inp json ws dir on dropped extra h =
      NativeThin.landCertified cache R o inp json ws dir on dropped extra h := by
  simp only [ReplyTabPlan.landCertified,NativeThin.landCertified,
    ReplyTabPlan.replyDirect,NativeThin.replyDirect,indexed_none]
  rfl

theorem certified_map (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (cache : KeyCache) (o : CObj) (inp : Input) (json : Bool) (ws dir : String)
    (on : Option ChangeId) (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, NativeThin.ExtraThin (extra R)) (he : extra (reader g R) = extra R) :
    NativeThin.landCertified cache (reader g R) o inp json ws dir on dropped extra h =
      NativeThin.landCertified cache R o inp json ws dir on dropped extra h := by
  rw [← certified_none,TreeReadMap.landCertified g R V none cache o inp json ws dir on dropped extra h he,
    certified_none]

theorem snapshot_none (R : Rd) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) :
    SnapshotArrays.snapshot none R {} W on ag it rd = snapshotObjRd R W on ag it rd := by
  rw [SnapshotArrays.snapshot_eq]
  simp only [PatchFlatLand.snapshot,PatchFlatLand.fileLines,fileLinesTab,
    UntouchedRd.snapshot,snapshotObjRd,snapshotWithRd,UntouchedRd.patchedGet,
    Std.HashMap.isEmpty_empty,ite_true]
  rfl

theorem snapshot_map (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapshotObjRd (reader g R) W on ag it rd = snapshotObjRd R W on ag it rd := by
  rw [← snapshot_none,← snapshot_none]
  exact TreeReadMap.snapshot g R V none {} (by simp) W on ag it rd

@[noinline] def checked (cache : KeyCache) (N : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ A, NativeThin.ExtraThin (extra A)) : Option (List Action × CObj) :=
  let pr := P4TabRead.on none N files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !N.main.contains i) then none else
  let o := SnapshotArrays.snapshot none N {} (mkWorkspaceB pr.1) on ag it rd
  if N.hasObj (objHash (cobjC.enc o)) then none else
  let A := WriteTreeMemo.reader (PreviewRd.result N o) o.id
  let added := cache.add o
  let stored := NativeThin.landCertified added A o inp json ws dir on pr.2 extra h
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if RetryRd.findKeys added A ag it b files == some (some o.id) then some (stored.1,o) else none
  else none

theorem checked_map {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId R)
    (B : TreePastSafe.KeyBound index st.nextId) (cache : KeyCache)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB) (b : Base)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ A, NativeThin.ExtraThin (extra A))
    (he : ∀ A, Valid (TreePastSafe.retain index) A → extra (reader (TreePastSafe.retain index) A) = extra A) :
    (checked cache (reader (TreePastSafe.retain index) R) inp json ws dir files b on ag it rd extra h).map Prod.fst =
      LocalResolveKeys.checked cache R inp json ws dir files b on ag it rd extra h := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hp : P4TabRead.on none (reader g R) files on = p4OnRd R files on := by
    rw [TreeReadMap.p4On g R V]
    exact P4TabRead.on_eq none I hR (tabIFor_none st) files on
  let o := snapshotObjRd R (mkWorkspaceB (p4OnRd R files on).1) on ag it rd
  have hf : ∀ e ∈ o.edits, st.nextId ≤ e.id := by
    dsimp only [o]
    rw [snapshotObjRd_eq hR I]
    exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).1
  have hfixed := TreePastSafe.fresh_fixed (R := R) B hf
  have Vp : Valid g (PreviewRd.result R o) :=
    TreePastSafe.valid (TreePastSafe.after_safe H o (TreePastSafe.fresh_safe (R := R) B hf) _ _)
  have ha := TreeReadMap.result g (TreePastSafe.retain_id index) R o hfixed
  have hc := certified_map g (PreviewRd.result R o) Vp (cache.add o) o inp json ws dir on
    (p4OnRd R files on).2 extra h (he _ Vp)
  dsimp only [o,g] at ha hc Vp hp
  have hm : (reader (TreePastSafe.retain index) R).main = R.main := rfl
  have hh : (reader (TreePastSafe.retain index) R).hasObj = R.hasObj := rfl
  unfold checked LocalResolveKeys.checked
  simp only [hm,hh,hp,snapshot_none,snapshot_map (TreePastSafe.retain index) R V,WriteTreeMemo.reader_eq]
  simp only [ha,hc,TreeReadMap.retryFind (TreePastSafe.retain index) _ Vp,
    TreeReadMap.modeEditsRd (TreePastSafe.retain index) _ Vp]
  repeat' split
  all_goals simp_all only [ite_true,ite_false,Option.map_none,Option.map_some]

theorem checked_candidate {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : Valid g R) (cache : KeyCache)
    (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB) (b : Base)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ A, NativeThin.ExtraThin (extra A)) {a : List Action} {o : CObj}
    (hc : checked cache (reader g R) inp json ws dir files b on ag it rd extra h = some (a,o)) :
    (∀ e ∈ o.edits, st.nextId ≤ e.id) ∧
      ∃ u, st.extend [cobjC.enc o] (TreeQueryAdmission.records o) = .ok u ∧
        (PreviewRd.result R o).Agrees u := by
  unfold checked at hc
  dsimp only at hc
  rw [snapshot_none,snapshot_map g R V] at hc
  have hm : (reader g R).main = R.main := rfl
  have hh : (reader g R).hasObj = R.hasObj := rfl
  simp only [hm,hh] at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · next hmain =>
      have hm' : ∀ i, on = some i → R.main.contains i = true := by
        intro i hi
        cases on with
        | none => cases hi
        | some j => cases hi; simpa using hmain
      split at hc
      · cases hc
      · next hobj =>
        repeat' split at hc
        all_goals cases hc
        refine ⟨?_,?_⟩
        · rw [snapshotObjRd_eq hR I]
          exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).1
        · obtain ⟨u,he,hu,_⟩ := PreviewRd.snapshot_result_ok hl I hR _ on ag it rd hm'
            (Bool.eq_false_iff.mpr hobj)
          exact ⟨u,he,hu⟩

@[noinline] def acts (cache : KeyCache) (N : Rd) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) : Option (List Action × Option CObj) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := ResolveRd.intent it ids
    match RetryRd.findKeys cache N (wsId ws) rit b files with
    | some none =>
      ResolveContext.validate ids (ResolveSelected.items ids N rows) (fun e => some (failA json e,none)) fun _ =>
        if !(baseOnRd N b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace",none)
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd N b).1
          let gr := WriteReadCache.graphA none N inp files on rd
          let fs := WriteReadCache.fields none N on files
          let us := undecidedTab none N on ids
          if !us.isEmpty then some (failA json (undecidedMsg us),none) else
          (checked cache N inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (ResolveSelected.callback N rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
            (LocalResolveKeys.callback_thin N rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)).map
              fun (a,o) => (a,some o)
    | _ => none

theorem acts_map {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId R)
    (B : TreePastSafe.KeyBound index st.nextId) (cache : KeyCache)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) :
    (acts cache (reader (TreePastSafe.retain index) R) rows inp files ids ws it rd json).map Prod.fst =
      LocalResolveKeys.acts cache R rows inp files ids ws it rd json := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hb (b) : baseOnRd (reader g R) b = baseOnRd R b := rfl
  have hg (on rd) : WriteReadCache.graphA none (reader g R) inp files on rd = buildReadsRd R inp files on rd := by
    rw [TreeReadMap.graph g R V]
    exact WriteReadCache.graphA_eq none I hR (tabIFor_none st) inp files on rd
  have hf (on) : WriteReadCache.fields none (reader g R) on files = fieldStatusRd R on files := by
    rw [TreeReadMap.fields g R V]
    exact WriteReadCache.fields_eq none I hR (tabIFor_none st) on files
  have hu (on) : undecidedTab none (reader g R) on ids = undecidedRd R on ids := by
    rw [TreeReadMap.undecided g R V]
    exact undecidedTab_eq none I hR (tabIFor_none st) on ids
  have ck (b on rd gr)
      (fs : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) × List (List String) × List (List String × String)) :=
    checked_map hl I hR index H B cache inp json (wsId ws) (wsDir ws) files b on (wsId ws)
      (ResolveRd.intent it ids) (rd ++ gr)
      (ResolveSelected.callback R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
      (LocalResolveKeys.callback_thin R rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
      (fun A V => TreeReadMapResolve.callback g R A V rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
  dsimp only [g] at hg hf hu hb ck
  unfold acts LocalResolveKeys.acts
  simp only [TreeReadMap.retryFind (TreePastSafe.retain index) R V,
    TreeReadMapResolve.selectedItems (TreePastSafe.retain index) R V,hb,hg,hf,hu]
  split
  · simp_all only [ite_true,Option.map_none]
  · next hd =>
    try simp only [hd,ite_false]
    cases hbase : Base.parse inp.base with
    | none => simp only [hbase,Option.map_none]
    | some b =>
      simp only [hbase]
      cases hr : RetryRd.findKeys cache R (wsId ws) (ResolveRd.intent it ids) b files with
      | none => simp only [hr,Option.map_none]
      | some ans =>
        cases ans with
        | some i => simp only [hr,Option.map_none]
        | none =>
          simp only [hr]
          unfold ResolveContext.validate
          cases hi : ResolveSelected.items ids R rows with
          | error e => rfl
          | ok its =>
            simp only
            cases hn : ids.find? (fun id => !its.any (·.id == id)) with
            | some id => rfl
            | none =>
              simp only
              split
              · simp_all only [ite_true,Option.map_some]
              · split
                · simp_all only [ite_true,ite_false,Option.map_some]
                · simp_all only [ite_true,ite_false,Option.map_map,Function.comp_def]
                  exact ck _ _ _ _ _

theorem acts_candidate {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : Valid g R) (cache : KeyCache)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool)
    {a : List Action} {o : CObj}
    (ha : acts cache (reader g R) rows inp files ids ws it rd json = some (a,some o)) :
    (∀ e ∈ o.edits, st.nextId ≤ e.id) ∧
      ∃ u, st.extend [cobjC.enc o] (TreeQueryAdmission.records o) = .ok u ∧
        (PreviewRd.result R o).Agrees u := by
  unfold acts at ha
  dsimp only at ha
  split at ha
  · cases ha
  · cases hb : Base.parse inp.base with
    | none => simp only [hb] at ha; cases ha
    | some b =>
      simp only [hb] at ha
      cases hr : RetryRd.findKeys cache (reader g R) (wsId ws) (ResolveRd.intent it ids) b files with
      | none => simp only [hr] at ha; cases ha
      | some ans =>
        cases ans with
        | some i => simp only [hr] at ha; cases ha
        | none =>
          simp only [hr] at ha
          unfold ResolveContext.validate at ha
          cases hi : ResolveSelected.items ids (reader g R) rows with
          | error e => simp only [hi] at ha; cases ha
          | ok its =>
            simp only [hi] at ha
            cases hn : ids.find? (fun id => !its.any (·.id == id)) with
            | some id => simp only [hn] at ha; cases ha
            | none =>
              simp only [hn] at ha
              split at ha
              · cases ha
              · split at ha
                · cases ha
                · obtain ⟨⟨a',o'⟩,hc,he⟩ := Option.map_eq_some_iff.mp ha
                  cases he
                  exact checked_candidate hl I hR g V cache _ _ _ _ _ _ _ _ _ _ _ _ hc

theorem flagReads (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (ids : List String) :
    flagReadsRd (reader g R) ids = flagReadsRd R ids := by
  let T := (R.head treePath).treeOps.toList
  have K : Keeps T g := V.1
  have hh : (reader g R).head = get g R.head := rfl
  have hf : filesT (T.map g) = filesT T := by
    simp only [filesT,flatten_map K,liveFiles_map K.id K.raw]
  have hp : keyPathT (T.map g) (filesT (T.map g)) = keyPathT T (filesT T) := by
    funext p
    simp only [keyPathT,hf,List.length_map,TreePastCut.lastPath_map V.1.id V.1.raw]
  dsimp only [T] at hp
  simp only [flagReadsRd,hh,get_treeOps,hp]
  rfl

theorem withFlagReads (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (inp : Input) :
    withFlagReadsRd (reader g R) inp = withFlagReadsRd R inp := by
  funext cmd
  cases cmd <;> simp only [withFlagReadsRd,flagReads g R V]

#print axioms checked_map
#print axioms acts_map
end Mochi.Foot.TreeQueryResolve
