import Mochi.Foot.ReplyTabPlan

/-! A mode companion is an ordinary landed object whose one parent is the
content change it follows, so a landing never joins main's heads. -/
namespace Mochi.Foot.Duo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def records (o : CObj) : List Bytes :=
  [Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc

theorem extend_pair {st u v : FState} {ob lb : ByteArray} {xs ys zs ws : List Bytes}
    (hl : FState.loadB ob lb = .ok st) (he : st.extend xs ys = .ok u)
    (hf : u.extend zs ws = .ok v) : st.extend (xs ++ zs) (ys ++ ws) = .ok v := by
  rw [loadB_eq] at hl
  rw [← load_append hl]
  have hu := (load_append hl xs ys).trans he
  have hv := (load_append hu zs ws).trans hf
  simpa only [frames,List.flatMap_append,List.append_assoc] using hv

def parents (cache : KeyCache) (A : Rd) : List ChangeId :=
  let used : Std.HashSet ChangeId := A.main.foldl (fun s i =>
    (cachedDeps cache A i).foldl (fun s d => s.insert d) s) {}
  A.main.toList.filter (!used.contains ·)

theorem parents_eq {A : Rd} {u : FState} (hA : A.Agrees u)
    (cache : KeyCache) (hc : cache.Valid A) : parents cache A = u.frontier := by
  rw [← frontierRd_eq hA, parents, cachedDeps_eq cache A hc]
  rfl

def companion (_cache : KeyCache) (A : Rd) (ops : List ModeOp) (ag it : String) : CObj :=
  ⟨A.nextChange, A.main.back?.toList, [], ⟨ag, s!"{it} (file modes)"⟩,
    ops.zipIdx.map fun ((f,p,n,k), j) => .tree (A.nextId + j) (.chmod f p n k), []⟩

def modeActions (m : CObj) : List Action :=
  [.append objFile (frame (cobjC.enc m)),
   .append logFile (writeRecords Codec.bytes [.submit (objHash (cobjC.enc m)),.land m.id]),
   say s!"change {m.id} landed\n"]

theorem newest_eq {A : Rd} {u : FState} (hA : A.Agrees u) : A.main.back?.toList = u.newest := by
  rw [hA.main]; rfl

theorem newest_main {u : FState} (I : u.Inv) : ∀ d ∈ u.newest, u.mainSet.contains d = true :=
  fun d hd => (I.mainSet d).2 (FState.newest_sub u d hd)

theorem mode_change {A : Rd} {u : FState} (I : u.Inv) (hA : A.Agrees u)
    (cache : KeyCache) (hc : cache.Valid A) (ops : List ModeOp) (ag it : String)
    (hne : ops.isEmpty = false)
    (hh : A.hasObj (objHash (cobjC.enc (companion cache A ops ag it))) = false) :
    modeChange u ops ag it = modeActions (companion cache A ops ag it) := by
  let m := companion cache A ops ag it
  let objs : FObjs := ⟨(objHash (cobjC.enc m), (cobjC.enc m).toByteArray) :: u.objs.objs⟩
  let s0 : FState := {u with objs}
  have I0 : s0.Inv := I.with_ol objs u.log
  have hid : m.id = s0.nextChange := hA.nextChange
  have hd : m.deps = u.newest := newest_eq hA
  obtain ⟨s1,hs⟩ := submit_exists_of_fresh s0 m (by rw [hid]; exact nextChange_fresh I0)
  have facts := submit_facts hs
  obtain ⟨s2,ht⟩ := land_exists_of_ready s1 s0.nextChange m
    (by rw [facts.changes, ← hid]; exact Std.HashMap.getElem?_insert_self)
    (by rw [facts.mainSet]; exact nextChange_not_main I0)
    (by rw [hd, facts.mainSet]; exact List.all_eq_true.mpr (newest_main I))
  have hp := putObj_of_absent u m (obj_absent_of_hasObj_false hA _ hh)
  simp only [s0,objs,m,companion,hA.nextChange,hA.nextId,newest_eq hA] at hp hs ht ⊢
  simp only [modeChange,hne,Bool.false_eq_true,ite_false,FState.doChmods,hp,hs,ht]
  rfl

theorem companion_ok {A : Rd} {u : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok u) (I : u.Inv) (hA : A.Agrees u)
    (cache : KeyCache) (hc : cache.Valid A) (ops : List ModeOp) (ag it : String)
    (hh : A.hasObj (objHash (cobjC.enc (companion cache A ops ag it))) = false) :
    let m := companion cache A ops ag it
    ∃ v, u.extend [cobjC.enc m] (records m) = .ok v ∧ (PreviewRd.result A m).Agrees v ∧ v.Inv := by
  let m := companion cache A ops ag it
  have hd : ∀ d ∈ m.deps, u.mainSet.contains d = true := by
    rw [show m.deps = u.newest from newest_eq hA]
    exact newest_main I
  have hf : ∀ e ∈ m.edits, A.nextId ≤ e.id := by
    intro e he
    obtain ⟨⟨⟨f,p,n,k⟩,j⟩,_,rfl⟩ := List.mem_map.mp he
    exact Nat.le_add_right _ _
  have hn : (m.edits.map CEdit.id).Nodup := by
    have he : m.edits.map CEdit.id = (ops.zipIdx.map Prod.snd).map (A.nextId + ·) := by
      simp only [m,companion,List.map_map]
      rfl
    rw [he,List.zipIdx_map_snd]
    exact List.Pairwise.map _ (fun _ _ h eq => h (Nat.add_left_cancel eq)) (List.nodup_range' 1)
  obtain ⟨v,he,hv,Iv,_⟩ := PreviewRd.result_ok hl I hA m rfl hd hf hn hh
  exact ⟨v,he,hv,Iv⟩

theorem mode_frames (m : CObj) :
    appendedTo objFile (modeActions m) = frames [cobjC.enc m] ∧
    appendedTo logFile (modeActions m) = frames (records m) := by
  simp [modeActions,appendedTo,say,objFile,logFile,frames,records,writeRecords]

theorem nonempty (b : Bytes) : (frames [b]).isEmpty = false := by
  simp only [ResolvePost.frames_one,frame]
  rw [Codec.encNat]
  split <;> rfl

/-- Reuse the content table at the content ID. The second reader adds
the chmod object, but the retry must still identify the first change. -/
def finishOps (tab : Option TabI) (cache : KeyCache) (A : Rd) (o : CObj)
    (acts : List Action) (ops : List ModeOp) (ag it : String) (b : Base) (files : WorkspaceB) :
    Option (List Action) :=
  if ops.isEmpty then
    if UFlatRetry.retry tab cache A ag it b files == some (some o.id) then some acts else none
  else
    let m := companion cache A ops ag it
    if !noStoreWrite acts || A.hasObj (objHash (cobjC.enc m)) then none else
    let B := PreviewRd.result A m
    if UFlatRetry.retry (UFlatRetry.kept tab A) (cache.add m) B ag it b files == some (some o.id)
    then some (acts ++ modeActions m) else none

def finish (tab : Option TabI) (cache : KeyCache) (A : Rd) (o : CObj)
    (acts : List Action) (inp : Input) (ag it : String) (b : Base) (files : WorkspaceB) :
    Option (List Action) :=
  finishOps tab cache A o acts (PreviewRd.modeEditsRd A inp) ag it b files

theorem frames_cat (xs ys : List Bytes) : frames (xs ++ ys) = frames xs ++ frames ys := by
  simp only [frames,List.flatMap_append]

/-- The mode and retry branches of landCheckedOnHKGU after the first
extension, with the same pre-state hints and refusal cases. -/
theorem finish_sound {st u : FState} {ob lb ob' lb' : ByteArray} {A : Rd}
    (hl : FState.loadB ob lb = .ok st) (hu : FState.loadB ob' lb' = .ok u)
    (I : u.Inv) (hA : A.Agrees u) (tab : Option TabI) (ht : TabIFor u tab)
    (cache : KeyCache) (hc : cache.Valid A) (o : CObj) (acts : List Action)
    (he : st.extend [cobjC.enc o] (records o) = .ok u)
    (hx : appendedTo objFile acts = frames [cobjC.enc o])
    (hy : appendedTo logFile acts = frames (records o))
    (inp : Input) (ag it : String) (b : Base) (files : WorkspaceB) (json : Bool)
    (out : List Action) (hr : finish tab cache A o acts inp ag it b files = some out) :
    (let mode := modeStep st acts inp ag it
     if mode.isEmpty then
       (if priorLandingWBU u (preHint st u o.id) ag it b files = some o.id then acts
        else failA json "internal error: a retry would not recognise this landing; nothing was changed")
     else
       match st.extend (readLog (appendedTo objFile (acts ++ mode)))
           (readLog (appendedTo logFile (acts ++ mode))) with
       | .ok v =>
         if priorLandingWBU v (preHint2 st v o.id) ag it b files = some o.id then acts ++ mode
         else failA json "internal error: a retry would not recognise this landing; nothing was changed"
       | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed") = out := by
  unfold finish finishOps at hr
  dsimp only at hr ⊢
  split at hr
  · next hempty =>
    split at hr
    · next hrty =>
      rw [UFlatRetry.retry_eq tab I hA ht] at hrty
      have hp := UntouchedRd.retry_sound hA I cache hc (preHint st u o.id) ag it b files
        (some o.id) (beq_iff_eq.mp hrty)
      rw [PreviewRd.modeStep_of_edits hx hy he hA inp ag it hempty]
      simp only [List.isEmpty_nil,ite_true,hp]
      exact Option.some.inj hr
    · cases hr
  · next hn =>
    split at hr
    · cases hr
    · next hf =>
      have hf' := Bool.eq_false_iff.mpr hf
      simp only [Bool.or_eq_false_iff,Bool.not_eq_false'] at hf'
      obtain ⟨hw,hh⟩ := hf'
      split at hr
      · next hrty =>
        let ops := PreviewRd.modeEditsRd A inp
        let m := companion cache A ops ag it
        obtain ⟨v,hev,hB,Iv⟩ := companion_ok hu I hA cache hc ops ag it hh
        have ht' := flatPrefix_extend (UFlatRetry.kept_ok tab ht) (UFlatRetry.kept_main tab hA)
          I Iv hev
        rw [UFlatRetry.retry_eq _ Iv hB ht'] at hrty
        have hp := UntouchedRd.retry_sound hB Iv (cache.add m) (cache.add_result_valid A hc m)
          (preHint2 st v o.id) ag it b files (some o.id) (beq_iff_eq.mp hrty)
        have hm : modeStep st acts inp ag it = modeActions m := by
          simp only [modeStep,afterOnW,hw,ite_true,hx,hy,PreviewRd.unframe_frames,he]
          rw [← PreviewRd.modeEditsRd_eq hA]
          exact mode_change I hA cache hc ops ag it (Bool.eq_false_iff.mpr hn) hh
        have hx' := (mode_frames m).1
        have hy' := (mode_frames m).2
        have hempty : (modeActions m).isEmpty = false := rfl
        rw [hm,ite_eq_right (by rw [hempty]; decide),ResolvePost.appended_append,
          ResolvePost.appended_append,hx,hy,hx',hy',← frames_cat,← frames_cat,
          readLog_frames,readLog_frames,extend_pair hl he hev]
        simp only [hp,ite_true]
        exact Option.some.inj hr
      · cases hr

#print axioms extend_pair
#print axioms mode_change
#print axioms companion_ok
#print axioms finish_sound
end Mochi.Foot.Duo
