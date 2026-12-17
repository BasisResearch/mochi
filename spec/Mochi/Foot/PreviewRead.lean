import Mochi.Foot.LandAfter
import Mochi.Foot.DeltaReads
import Mochi.Foot.LandInv
import Mochi.Foot.LandRead
import Mochi.Foot.ReportRead
import Mochi.Foot.Reply
import Mochi.Impl.Fast.LoadAppend

namespace Mochi.Foot.PreviewRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- Replaying exactly the new object and its submit/land records gives the
same state as the two checked operations, with their durable log. -/
theorem extend_submit_land {s t u : FState} {o : CObj} {h : Cli.Hash} {objs : FObjs}
    (hp : s.objs.putObj cobjC o = some (h, objs))
    (hs : ({ s with objs } : FState).submit o = some t)
    (hl : t.land o.id = some u) :
    s.extend [cobjC.enc o] ([Record.submit h, Record.land o.id].map (Record.codec Codec.bytes).enc) =
      .ok ({ u with log := s.log ++ [.submit h, .land o.id] } : FState) := by
  have hg := FObjs.getObj_putObj cobjC hp
  change FObjs.put (cobjC.enc o) s.objs = some (h, objs) at hp
  unfold FState.extend
  simp only [List.foldlM_cons, List.foldlM_nil, hp, Option.map_some, pure,
    bind, Option.bind, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    Codec.decode_encode]
  simp only [FState.replay, hg, hs, pure, Except.pure, bind, Except.bind,
    FState.land_log, hl, Option.map_some]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

def result (R : Rd) (o : CObj) : Rd :=
  let h := objHash (cobjC.enc o)
  LandState.afterLand R o (fun q => q == h || R.hasObj q)
    (R.log ++ [.submit h, .land o.id])

theorem result_eq (R : Rd) (o : CObj) : result R o =
    LandState.afterLand R o (fun q => q == objHash (cobjC.enc o) || R.hasObj q)
      (R.log ++ [.submit (objHash (cobjC.enc o)), .land o.id]) := rfl

theorem result_agrees {ob lb : ByteArray} {s t u : FState}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    {o : CObj}
    (hs : ({ s with objs := ⟨(objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: s.objs.objs⟩ } : FState).submit o = some t)
    (hl : t.land o.id = some u) :
    (result R o).Agrees
      ({ u with log := s.log ++ [.submit (objHash (cobjC.enc o)), .land o.id] } : FState) := by
  unfold result
  rw [hR.log]
  apply LandState.afterLand_agrees hload I hR _ hs hl
  intro q
  change (q == objHash (cobjC.enc o) || R.hasObj q) =
    (List.lookup q ((objHash (cobjC.enc o), (cobjC.enc o).toByteArray) :: s.objs.objs)).isSome
  rw [hR.hasObj]
  simp only [List.lookup]
  cases q == objHash (cobjC.enc o) <;> rfl

/-- A fresh change based on landed parents has a valid read-only preview.
The full state and extended byte arrays occur only as proof witnesses. -/
theorem result_ok {ob lb : ByteArray} {s : FState}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (o : CObj) (hid : o.id = R.nextChange)
    (hd : ∀ d ∈ o.deps, s.mainSet.contains d = true)
    (hf : ∀ e ∈ o.edits, R.nextId ≤ e.id) (hn : (o.edits.map CEdit.id).Nodup)
    (hh : R.hasObj (objHash (cobjC.enc o)) = false) :
    ∃ u, s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      (result R o).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      ∃ ob2 lb2 : ByteArray, FState.loadB ob2 lb2 = .ok u := by
  let h := objHash (cobjC.enc o)
  let objs : FObjs := ⟨(h, (cobjC.enc o).toByteArray) :: s.objs.objs⟩
  let s0 : FState := { s with objs }
  have I0 : s0.Inv := I.with_ol objs s.log
  have hid' : o.id = s0.nextChange := hid.trans hR.nextChange
  obtain ⟨t, hs⟩ := submit_exists_of_fresh s0 o (by rw [hid']; exact nextChange_fresh I0)
  have F := submit_facts hs
  have hm : t.mainSet.contains o.id = false := by
    rw [F.mainSet, hid']
    exact nextChange_not_main I0
  have hdc : o.deps.all t.mainSet.contains = true := by
    apply List.all_eq_true.2
    intro d hdm
    rw [F.mainSet]
    exact hd d hdm
  obtain ⟨u, hl⟩ := land_exists_of_ready t o.id o F.chg_new hm hdc
  have hp := putObj_of_absent s o (obj_absent_of_hasObj_false hR _ hh)
  have he := extend_submit_land hp hs hl
  have hA := result_agrees hload I hR hs hl
  have hsInv : t.Inv := submit_inv I0 F (by simpa only [hR.nextId] using hf) hn
    (fun d hdm => I.mainReg d ((I.mainSet d).1 (hd d hdm)))
  have huInv := LandInv.land_inv hsInv (((LandState.load_shape hload).with_ol objs s.log).submit hs) hl
  have C0 : CacheShape s0 := ⟨(load_cacheShape hload).treeIds, (load_cacheShape hload).lineOps,
    (load_cacheShape hload).treeOps⟩
  have Cu := (C0.submit hs).land hl
  refine ⟨_, he, hA, huInv.with_ol u.objs _, ⟨Cu.treeIds, Cu.lineOps, Cu.treeOps⟩, ?_⟩
  let xs := [cobjC.enc o]
  let ys := [Record.submit h, Record.land o.id].map (Record.codec Codec.bytes).enc
  refine ⟨(ob.toList ++ frames xs).toByteArray, (lb.toList ++ frames ys).toByteArray, ?_⟩
  rw [loadB_eq, BA.toList_toByteArray, BA.toList_toByteArray]
  exact (load_append (by simpa only [loadB_eq] using hload) xs ys).trans he

/-- Virtual snapshot-and-land. Existing object hashes select the byte-store
fallback, where the original collision-or-duplicate check is available. -/
def trySnapshot (R : Rd) (W : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : Option (Except String (Rd × CObj)) :=
  if on.any (fun i => !R.main.contains i) then
    some (.error s!"change {on.getD 0} has not landed")
  else
    let o := snapshotObjRd R W on ag it rd
    if R.hasObj (objHash (cobjC.enc o)) then none
    else some (.ok (result R o, o))

/-- Forgetting the post-landing reads gives exactly the already proved
snapshot actions (the caller adds the merge append for an explicit base). -/
theorem trySnapshot_actions (R : Rd) (W : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) :
    (trySnapshot R W on ag it rd).map (Except.map fun (_, o) => snapshotActionsRd o on) =
      trySnapshotActionsRd R W on ag it rd := by
  unfold trySnapshot trySnapshotActionsRd
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- The virtual landed reads agree with a loaded invariant state, for the
fresh object emitted by the original snapshot builder. -/
theorem snapshot_result_ok {ob lb : ByteArray} {s : FState}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (hm : ∀ i, on = some i → R.main.contains i = true)
    (hh : R.hasObj (objHash (cobjC.enc (snapshotObjRd R W on ag it rd))) = false) :
    let o := snapshotObjRd R W on ag it rd
    ∃ u, s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      (result R o).Agrees u ∧ u.Inv ∧ CacheShape u ∧
      ∃ ob2 lb2 : ByteArray, FState.loadB ob2 lb2 = .ok u := by
  dsimp only
  apply result_ok hload I hR _ _ _ _ _ hh
  · rw [snapshotObjRd_eq hR I, hR.nextChange]
    cases on <;> rfl
  · intro d hd
    rw [snapshotObjRd_eq hR I] at hd
    cases on with
    | none => exact (I.mainSet d).2 ((FState.mem_frontier s d).1 hd).1
    | some i =>
      have he : d = i := List.mem_singleton.1 hd
      subst d
      have hi : s.main.contains i = true := (hR.main ▸ hm i rfl)
      exact (I.mainSet i).2 (by simpa using hi)
  · rw [snapshotObjRd_eq hR I, hR.nextId]
    exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).1
  · rw [snapshotObjRd_eq hR I]
    exact (LandFresh.snapshotB_ids _ _ _ _ _ _ _).2

/-- Object membership is exactly membership of the stored hash list,
even when the object list has repeated hashes. -/
theorem contains_hashes : ∀ (os : List (Cli.Hash × ByteArray)) (h : Cli.Hash),
    (os.map Prod.fst).contains h = (os.lookup h).isSome
  | [], _ => rfl
  | (k, b) :: os, h => by
    by_cases he : h = k
    · subst h
      simp [List.lookup]
    · have hk : (k == h) = false := by simp [Ne.symm he]
      have hh : (h == k) = false := by simp [he]
      simp only [List.map_cons, List.contains_cons, hk, hh, List.lookup, Bool.false_or]
      exact contains_hashes os h

/-- Every footprint already carries a complete object-hash inventory; the
opaque payloads are unnecessary for a new object's fast path. -/
theorem hashes_foot {R : Rd} {s F : FState} {N : Need} (hR : R.Agrees s)
    (hf : FootOK2 F s N) : HashInventory R (F.objs.objs.map Prod.fst) := by
  intro h
  exact ((contains_hashes F.objs.objs h).trans ((hf.objs h).trans (hR.hasObj h).symm)).symm

/-- The result's hash inventory is the old footprint's hashes plus the new
object, without reading or copying any old object's payload. -/
theorem result_hashes {R : Rd} {s F : FState} {N : Need} (hR : R.Agrees s)
    (hf : FootOK2 F s N) (o : CObj) :
    HashInventory (result R o) (F.objs.objs.map Prod.fst ++ [objHash (cobjC.enc o)]) := by
  intro h
  simp only [List.contains_append, List.contains_cons, List.contains_nil, Bool.or_false]
  change ((h == objHash (cobjC.enc o)) || R.hasObj h) =
    ((F.objs.objs.map Prod.fst).contains h || (h == objHash (cobjC.enc o)))
  rw [← (hashes_foot hR hf) h]
  exact Bool.or_comm _ _

/-- The reply footprint after the virtual batch. The existing footprint
supplies only its finite hash inventory; old payloads are never copied. -/
def replyFoot (F : FState) (R : Rd) (o : CObj) (N : Need) : FState :=
  buildWithInventory (F.objs.objs.map Prod.fst ++ [objHash (cobjC.enc o)]) (result R o) N

theorem replyFoot_eq (F : FState) (R : Rd) (o : CObj) (N : Need) :
    replyFoot F R o N =
      buildWithInventory (F.objs.objs.map Prod.fst ++ [objHash (cobjC.enc o)]) (result R o) N := rfl

/-- All original footprint fields hold after the virtual batch. No new
inventory assumption is required: FootOK2 already guarantees its membership. -/
theorem result_foot_ok {ob lb : ByteArray} {s F : FState} {N0 : Need}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (hF : FootOK2 F s N0) (o : CObj) (hid : o.id = R.nextChange)
    (hd : ∀ d ∈ o.deps, s.mainSet.contains d = true)
    (hf : ∀ e ∈ o.edits, R.nextId ≤ e.id) (hn : (o.edits.map CEdit.id).Nodup)
    (hh : R.hasObj (objHash (cobjC.enc o)) = false) (N : Need) :
    ∃ u, s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      (result R o).Agrees u ∧ u.Inv ∧ FootOK2 (replyFoot F R o N) u N := by
  obtain ⟨u, he, hA, Iu, _, ob2, lb2, hlu⟩ := result_ok hload I hR o hid hd hf hn hh
  exact ⟨u, he, hA, Iu, buildWithInventory_ok hlu Iu _ hA N _ (result_hashes hR hF o)⟩

abbrev ReplyFn := Rd → Input → Bool → String → String → ChangeId →
  Agent.Extra → List (List String × String) → Bool →
  Except String (FState × Change Mochi.Impl.R × Report) → List Action

abbrev ReadExtra := Change Mochi.Impl.R → Report →
  List Action × List (String × Mochi.Forge.Json.J) × Nat

/-- Callback observations computed from the read-side context are constant
in the footprint/full-state and store-list arguments. -/
def extraOf (x : ReadExtra) : Agent.Extra := fun _ _ c r => x c r

theorem extraOf_eq (x : ReadExtra) (s : FState) (S : List (Change Mochi.Impl.R))
    (c : Change Mochi.Impl.R) (r : Report) : extraOf x s S c r = x c r := rfl

theorem extraOf_local (x : ReadExtra) (F st : FState) (c : Change Mochi.Impl.R) (r : Report) :
    ExtraLocal (extraOf x) F st c r := fun _ => rfl

def replyFresh (needR : Rd → ChangeId → Need) (reply : ReplyFn)
    (F : FState) (R : Rd) (o : CObj) (inp : Input) (json : Bool) (ws dir : String)
    (extra : ReadExtra) (dropped : List (List String × String)) (retry : Bool) : List Action :=
  let R2 := result R o
  match ReportRd.report R2 o.id with
  | .error e => failA json e
  | .ok (c, r) => reply R2 inp json ws dir o.id (extraOf extra) dropped retry
      (.ok (replyFoot F R o (needR R2 c.id), c, r))

theorem hotRep_state {s t : FState} {cid : ChangeId} {c : Change Mochi.Impl.R} {r : Report}
    (hr : hotRep s cid = .ok (t, c, r)) : t = s := by
  unfold hotRep reportDataOnH at hr
  dsimp only at hr
  by_cases hlast : (mainOf s).getLast? ≠ some cid
  · rw [if_pos hlast] at hr
    cases hr
  · rw [if_neg hlast] at hr
    cases hc : changeOf s cid with
    | none => rw [hc] at hr; cases hr
    | some c' =>
      rw [hc] at hr
      exact (congrArg Prod.fst (Except.ok.inj hr)).symm

/-- The fresh reply is exactly the old landing reply on the virtual state,
under the inhabited callback-local contract landed by P5. -/
theorem replyFresh_sound (needR : Rd → ChangeId → Need) (reply : ReplyFn)
    (H : ReplySoundLocal needR reply) {ob lb : ByteArray} {s F : FState} {N0 : Need}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (hF : FootOK2 F s N0) (o : CObj) (hid : o.id = R.nextChange)
    (hd : ∀ d ∈ o.deps, s.mainSet.contains d = true)
    (hf : ∀ e ∈ o.edits, R.nextId ≤ e.id) (hn : (o.edits.map CEdit.id).Nodup)
    (hh : R.hasObj (objHash (cobjC.enc o)) = false)
    (inp : Input) (json : Bool) (ws dir : String) (extra : ReadExtra)
    (dropped : List (List String × String)) (retry : Bool) :
    ∃ u, s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      replyFresh needR reply F R o inp json ws dir extra dropped retry =
        landReplyOfO inp json ws dir o.id (extraOf extra) dropped retry (hotRep u o.id) := by
  obtain ⟨u, he, hA, Iu, Cu, ob2, lb2, hlu⟩ := result_ok hload I hR o hid hd hf hn hh
  refine ⟨u, he, ?_⟩
  have hrep := ReportRd.report_eq hA Iu Cu o.id
  unfold replyFresh
  dsimp only
  rw [hrep]
  cases hr : hotRep u o.id with
  | error e => rfl
  | ok x =>
    obtain ⟨u', c, r⟩ := x
    have hu := hotRep_state hr
    subst u'
    dsimp only [Except.map]
    exact H (result R o) u (replyFoot F R o (needR (result R o) c.id)) inp json ws dir o.id
      (extraOf extra) dropped retry c r Iu hA
      (buildWithInventory_ok hlu Iu _ hA _ _ (result_hashes hR hF o))
      (extraOf_local extra _ _ c r)

/-- Compatibility with the original conditional contract, using only its
store-stable callback case. The executable function is also certified by
replyFresh_sound under P5's inhabited local contract. -/
theorem replyFresh_sound2 (needR : Rd → ChangeId → Need) (reply : ReplyFn)
    (H : ReplySound2 needR reply) {ob lb : ByteArray} {s F : FState} {N0 : Need}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (hF : FootOK2 F s N0) (o : CObj) (hid : o.id = R.nextChange)
    (hd : ∀ d ∈ o.deps, s.mainSet.contains d = true)
    (hf : ∀ e ∈ o.edits, R.nextId ≤ e.id) (hn : (o.edits.map CEdit.id).Nodup)
    (hh : R.hasObj (objHash (cobjC.enc o)) = false)
    (inp : Input) (json : Bool) (ws dir : String) (extra : ReadExtra)
    (dropped : List (List String × String)) (retry : Bool) :
    ∃ u, s.extend [cobjC.enc o]
        ([Record.submit (objHash (cobjC.enc o)), Record.land o.id].map (Record.codec Codec.bytes).enc) = .ok u ∧
      replyFresh needR reply F R o inp json ws dir extra dropped retry =
        landReplyOfO inp json ws dir o.id (extraOf extra) dropped retry (hotRep u o.id) := by
  obtain ⟨u, he, hA, Iu, Cu, ob2, lb2, hlu⟩ := result_ok hload I hR o hid hd hf hn hh
  refine ⟨u, he, ?_⟩
  have hrep := ReportRd.report_eq hA Iu Cu o.id
  unfold replyFresh
  dsimp only
  rw [hrep]
  cases hr : hotRep u o.id with
  | error e => rfl
  | ok x =>
    obtain ⟨u', c, r⟩ := x
    have hu := hotRep_state hr
    subst u'
    dsimp only [Except.map]
    exact H (result R o) u (replyFoot F R o (needR (result R o) c.id)) inp json ws dir o.id
      (extraOf extra) dropped retry c r Iu hA
      (buildWithInventory_ok hlu Iu _ hA _ _ (result_hashes hR hF o))
      (by intro st S c r; rfl)

/-- Reply metadata without expanding the workspace's byte arrays. -/
def replyInput (i : Mochi.Remote.InputB) : Input :=
  { files := [], base := i.base.toList, reads := i.reads.toList,
    pinned := i.pinned.toList, modes := i.modes, facts := i.facts.toList, wsFacts := i.wsFacts.toList,
    mark := i.mark, imports := i.imports.toList, now := i.now }

theorem replyInput_eq (i : Mochi.Remote.InputB) :
    replyInput i = { i.toInput with files := [] } := by
  simp only [replyInput, Mochi.Remote.InputB.toInput, Mochi.Remote.bl, BA.toList_eq]

theorem oldReply_files (inp : Input) (files : List (List String × Bytes)) (json : Bool)
    (ws dir : String) (cid : ChangeId) (extra : Agent.Extra) (dropped : List (List String × String))
    (retry : Bool) (rep : Except String (FState × Change Mochi.Impl.R × Report)) :
    landReplyOfO { inp with files } json ws dir cid extra dropped retry rep =
      landReplyOfO inp json ws dir cid extra dropped retry rep := by
  cases rep <;> rfl

/-- The certified reply permits the same file erasure as the old reply,
without imposing any new observational condition on the reply parameter. -/
theorem replyFresh_files (needR : Rd → ChangeId → Need) (reply : ReplyFn)
    (H : ReplySoundLocal needR reply) {ob lb : ByteArray} {s F : FState} {N0 : Need}
    (hload : FState.loadB ob lb = .ok s) (I : s.Inv) {R : Rd} (hR : R.Agrees s)
    (hF : FootOK2 F s N0) (o : CObj) (hid : o.id = R.nextChange)
    (hd : ∀ d ∈ o.deps, s.mainSet.contains d = true)
    (hf : ∀ e ∈ o.edits, R.nextId ≤ e.id) (hn : (o.edits.map CEdit.id).Nodup)
    (hh : R.hasObj (objHash (cobjC.enc o)) = false)
    (inp : Input) (files : List (List String × Bytes)) (json : Bool) (ws dir : String) (extra : ReadExtra)
    (dropped : List (List String × String)) (retry : Bool) :
    replyFresh needR reply F R o { inp with files } json ws dir extra dropped retry =
      replyFresh needR reply F R o inp json ws dir extra dropped retry := by
  obtain ⟨u, he, hu⟩ := replyFresh_sound needR reply H hload I hR hF o hid hd hf hn hh
    inp json ws dir extra dropped retry
  obtain ⟨v, he', hv⟩ := replyFresh_sound needR reply H hload I hR hF o hid hd hf hn hh
    { inp with files } json ws dir extra dropped retry
  have huv : u = v := Except.ok.inj (he.symm.trans he')
  subst v
  rw [hu, hv, oldReply_files]

end Mochi.Foot.PreviewRd
