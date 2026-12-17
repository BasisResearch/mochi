import Mochi.Foot.WsDirect

namespace Mochi.Foot.MergedWire
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem snap_main {R : Rd} {st : FState} (hR : R.Agrees st)
    (i : Nat) (hi : i ∈ st.main.toList) (p : Path) : readSnap R i p = st.snapAt i p := by
  have hc : R.main.contains i = true := by rw [hR.main]; simpa using hi
  simp only [readSnap, hc, ↓reduceIte]
  exact hR.snap i hi p

theorem fileTexts_agrees {R : Rd} {st : FState} (hR : R.Agrees st)
    (i : Nat) (hi : i ∈ st.main.toList) (f : Nat) :
    Direct.fileTextsRd R i f = WsNewB.fileTexts (st.changeView i) f := by
  simp only [Direct.fileTextsRd, snap_main hR i hi, readFlat_agrees hR,
    WsNewB.fileTexts, FState.changeView]
  rw [show R.text = (fun x => st.texts[x]?) from funext hR.text]

theorem fileItems_agrees {R : Rd} {st : FState} (hR : R.Agrees st)
    (i : Nat) (hi : i ∈ st.main.toList) (dir x) :
    Direct.fileItemsRd R i dir x = WsNewB.fileItems st (st.changeView i) dir x := by
  have hs : readSides R = sides st := funext (readSides_agrees hR)
  simp only [Direct.fileItemsRd, WsNewB.fileItems, fileTexts_agrees hR i hi,
    hs, readView_agrees_main hR i hi, fileActsV_eq]
  rfl

theorem items_agrees {R : Rd} {st : FState} (hR : R.Agrees st)
    (i : Nat) (hi : i ∈ st.main.toList) (now json ws dir marker) :
    Direct.checkoutItemsRdMark now json ws R i dir marker =
      WsNewB.checkoutItemsMark now json ws st (st.changeView i) dir marker := by
  have hf : Direct.fileItemsRd R i dir = WsNewB.fileItems st (st.changeView i) dir :=
    funext (fileItems_agrees hR i hi dir)
  simp only [Direct.checkoutItemsRdMark, WsNewB.checkoutItemsMark, snap_main hR i hi,
    hf, fileTexts_agrees hR i hi, FState.changeView]

theorem bytes_agrees {R : Rd} {st : FState} (hR : R.Agrees st)
    (i : Nat) (hi : i ∈ st.main.toList) (b now json n marker) :
    Direct.wsNewBytesRdMark b now json n R i marker =
      WsNewB.wsNewBytesMark b now json n st i marker := by
  simp only [Direct.wsNewBytesRdMark, WsNewB.wsNewBytesMark, items_agrees hR i hi]

theorem bytes_render (b : Bytes) (now : Nat) (json : Bool) (n : String)
    (st : FState) (i : Nat) (marker : Marker) :
    WsNewB.wsNewBytesMark b now json n st i marker =
      renderB (.proto b false) (.acts ((checkoutMark now json n st (st.changeView i)
        (wsDir n) marker).filter clientSide)) := by
  unfold WsNewB.wsNewBytesMark renderB respForB respEncB
  apply congrArg (responseB 200 "application/octet-stream")
  apply BA.toList_inj
  rw [WsNewB.foldl_encB, foldl_actionEncB, WsNewB.checkoutItemsMark_toAct,
    BCodec.encNatB_ok, BCodec.encNatB_ok, ← WsNewB.checkoutItemsMark_toAct, List.length_map]
  simp only [BCodec.encNatB_ok, List.append_assoc]

/-- Byte-native multi-head reply. It is called inside the existing bounded
workspace attempt; it performs no store append and does not force store bytes. -/
def reply (b : Bytes) (now : Nat) (json : Bool) (n : String) (R : Rd) :
    List Action × ByteArray :=
  let ds := readFrontier R
  let D := (MergedReader.reader R ds n).toRd
  ([event now "workspace_new" [("workspace",.str n),("base",(viewMarker ds).toJ)]],
    Direct.wsNewBytesRdMark b now json n D R.nextChange (viewMarker ds))

theorem reply_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (b : Bytes) (now : Nat) (json : Bool) (n : String)
    (hh : R.hasObj (MergedReader.hash R (readFrontier R) n) = false) :
    reply b now json n R =
      (let p := actionsPlan (readMergedCheckout now json n R)
       (p.server, renderB (.proto b false) p.reply)) ∧
      (actionsPlan (readMergedCheckout now json n R)).batch = none := by
  obtain ⟨t,_,_,hD⟩ := MergedReader.merge_facts hl I hR (readFrontier R) n
    (readFrontier_eq hR) hh
  have hm : R.nextChange ∈ t.main.toList := by
    rw [← hD.toAgrees.main]
    change R.nextChange ∈ (R.main.push R.nextChange).toList
    simp
  have hs : readSides (MergedReader.reader R (readFrontier R) n).toRd = sides t :=
    funext (readSides_agrees hD.toAgrees)
  have hv := readView_agrees_main hD.toAgrees R.nextChange hm
  simp only [reply, readMergedCheckout, hs, hv, checkoutVMark_eq,
    bytes_agrees hD.toAgrees R.nextChange hm, bytes_render, actionsPlan,
    WsNewB.batchOf_noAppend (WsNewB.checkoutMark_notAppend _ _ _ _ _ _ _),
    WsNewB.checkoutMark_server]
  exact ⟨trivial,trivial⟩

def ws (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) : Option (List Action × ByteArray) :=
  match rt,req with
  | .proto b _, .agent (.wsView n json) inp =>
      if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
        if (readFrontier R).length == 1 then none else
        if R.hasObj (MergedReader.hash R (readFrontier R) n) then none else
        some (reply b now json n R)
      else none
  | _,_ => none

/-- Exactly the old loaded plan's batch, server events and complete HTTP bytes.
The premise is the existing reader agreement, not a new cache certificate. -/
theorem ws_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    {now : Nat} {rt : Http.Route} {req : Req} {srv : List Action} {bytes : ByteArray}
    (h : ws now rt req R = some (srv,bytes)) :
    let p := planOn now req ⟨ob.toList,lb.toList,.ok st⟩
    p.batch = none ∧ p.server = srv ∧ renderB rt p.reply = bytes := by
  unfold ws at h
  split at h
  · rename_i b w n json inp
    split at h
    · rename_i hv
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · rename_i hh
          have hhf : R.hasObj (MergedReader.hash R (readFrontier R) n) = false := by
            cases he : R.hasObj (MergedReader.hash R (readFrontier R) n) with
            | false => rfl
            | true => exact (hh he).elim
          have hns : ∀ f, st.frontier ≠ [f] := by
            intro f hf
            apply hm
            simp only [readFrontier_eq hR,hf,List.length_singleton,beq_self_eq_true]
          have he := readMergedCheckout_eq hl I hR {inp with now := now} json n hns hhf
          have ha : agentOn (.wsView n json) {inp with now := now}
              ⟨ob.toList,lb.toList,.ok st⟩ = readMergedCheckout now json n R := by
            simp only [Bool.and_eq_true] at hv
            unfold agentOn
            dsimp only
            change (if !validWsName n then _ else if !inp.files.isEmpty || !inp.base.isEmpty then _ else _) = _
            simp only [hv.1.1,hv.1.2,hv.2,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
            exact he.symm
          have hp : planOn now (.agent (.wsView n json) inp)
              ⟨ob.toList,lb.toList,.ok st⟩ = actionsPlan (readMergedCheckout now json n R) := by
            simp only [planOn,ha,actionsPlan]
          have hr := reply_eq hl I hR b now json n hhf
          simp only [Option.some.injEq] at h
          rw [h] at hr
          rw [hp]
          exact ⟨hr.2,(congrArg Prod.fst hr.1).symm,(congrArg Prod.snd hr.1).symm⟩
    · cases h
  · cases h

#print axioms ws_sound
#print axioms MergedReader.canon_ordered_unique
#print axioms MergedReader.Counterexample.different

end Mochi.Foot.MergedWire
