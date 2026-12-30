import Mochi.Foot.MappedLand
import Mochi.Foot.RefreshTreePlan
import Mochi.Remote.PlanReplyB

/-! Encode a mapped merge checkout in the planning child without expanding
clean file bodies into byte lists. Keep the normal plan packet and decoder. -/
namespace Mochi.Foot.CheckoutMergePacked
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Remote.WsNewB

/-- Only store appends and server events need their payloads before encoding.
A clean file is always a client message, including a refused safeWrite. -/
def tag : WsNewB.Item → Action
  | .act a => a
  | .file f _ => .write f []

def chunk (f : String) : Action → Option Bytes
  | .append g b => if g = f then some b else none
  | _ => none

theorem chunk_eq (f : String) (i : WsNewB.Item) : chunk f i.toAct = chunk f (tag i) := by
  cases i with
  | act => rfl
  | file => simp only [WsNewB.Item.toAct, safeWrite]; split <;> rfl

theorem msg_eq (i : WsNewB.Item) : notAppend i.toAct = notAppend (tag i) := by
  cases i with
  | act => rfl
  | file => exact safeWrite_notAppend _ _

theorem side_eq (i : WsNewB.Item) : serverSide i.toAct = serverSide (tag i) := by
  cases i with
  | act => rfl
  | file => exact safeWrite_server _ _

def encode (batch : Option Crash.Batch) (xs : List WsNewB.Item) : ByteArray :=
  let server := xs.filter fun i => serverSide (tag i)
  let client := xs.filter fun i => clientSide (tag i)
  let buf := (BCodec.option ReplanPacketB.batchB).enc batch ByteArray.empty
  let buf := server.foldl (fun b i => i.encB b) (BCodec.encNatB server.length buf)
  client.foldl (fun b i => i.encB b) (BCodec.encNatB client.length (BCodec.encNatB 0 buf))

theorem encode_eq (batch : Option Crash.Batch) (xs : List WsNewB.Item) :
    encode batch xs = ReplanPacketB.planEnc
      ⟨batch, (xs.map WsNewB.Item.toAct).filter serverSide, .acts ((xs.map WsNewB.Item.toAct).filter clientSide)⟩
      ByteArray.empty := by
  apply BA.toList_inj
  simp only [encode, ReplanPacketB.planEnc, respEncB, List.filter_map, Function.comp_def,
    clientSide, side_eq, List.length_map, foldl_encB, foldl_actionEncB, BCodec.encNatB_ok]

/-- The three cases of Crash.batchOf, before partitioning the remaining messages. -/
def pack (xs : List WsNewB.Item) : ByteArray :=
  let x := (xs.filterMap fun i => chunk objFile (tag i)).flatten
  let y := (xs.filterMap fun i => chunk logFile (tag i)).flatten
  let msgs := xs.filter fun i => notAppend (tag i)
  if x.isEmpty ∧ y.isEmpty then encode none msgs
  else if Crash.valid x = x ∧ Crash.valid y = y then
    encode (some ⟨readLog x, readLog y⟩) msgs
  else encode none [.act (.err "internal error: an append is not whole frames\n")]

theorem pack_eq (xs : List WsNewB.Item) :
    pack xs = ReplanPacketB.planEnc (actionsPlan (xs.map WsNewB.Item.toAct)) ByteArray.empty := by
  unfold pack actionsPlan Crash.batchOf
  simp only [List.filterMap_map, List.filter_map, Function.comp_def, ← chunk_eq, ← msg_eq]
  simp only [encode_eq]
  split
  · next h => erw [ite_eq_left h]; rfl
  · next h =>
    erw [ite_eq_right h]
    split
    · next hv => erw [ite_eq_left hv]; rfl
    · next hv => erw [ite_eq_right hv]; rfl

def multi (tab : Option TabI) (cache : KeyCache) (now : Nat) (R : Rd) (n : String)
    (json : Bool) : ByteArray :=
  let R := TreeHeadMemo.reader cache R
  let o := CheckoutMergeTab.mergeObject cache R n
  let A := PreviewRd.result R o
  let advanced := PreparedAdvance.afterFast tab (cache.add o) R A
  let Q := LandTextCache.reader advanced A
  let items := CheckoutTree.items (cache.add o) none advanced now json n Q o.id (wsDir n) (.change o.id)
  let audit := event now "workspace_new" [("workspace", .str n), ("base", (Base.change o.id).toJ)]
  pack ((noOut json (PreviewRd.landActions o none)).map WsNewB.Item.act ++
    items.dropLast ++ [.act audit, .act (.exit exitOk)])

theorem multi_eq (tab cache now R n json) :
    multi tab cache now R n json = ReplanPacketB.planEnc
      (actionsPlan (CheckoutMergeTab.multi tab cache now R n json)) ByteArray.empty := by
  simp only [multi, pack_eq, CheckoutMergeTab.multi, CheckoutTree.actions, mergeThen, exitOf,
    List.foldl_append, List.foldl_cons, List.foldl_nil, BEq.rfl, ite_true, List.map_append,
    List.map_map, Function.comp_def, WsNewB.Item.toAct, List.map_cons, List.map_nil,
    List.map_id_fun', List.map_dropLast, List.append_assoc]
  rfl

/-- The existing guarded planner for all daemon strategy settings. -/
def current (flat compact : Bool) (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  if flat && compact then MappedLand.prepared tab cache prov rows now req S
  else AttemptMemo.refresh req S fun U =>
    ResolveSidesRd.addB req U.rd (ResolveSeen.reads req U.rd (ResolveAtomic.guardB req
      (if flat then RefreshTree.plan tab cache prov rows now req U
       else EverydayIndexed.plan tab cache prov rows now req U)))

theorem guarded_ws (rd : Except String StoreRd) (n : String) (j : Bool) (inp : InputB) (p : Plan) :
    MappedRefreshQueries.guarded (.agent (.wsNew n none j) inp) rd p = p := by
  rcases p with ⟨b,s,r⟩
  cases b <;> rfl

theorem current_ws (flat compact tab cache prov rows now) (S : RdMachine.SnapF) (n j inp) (D : StoreRd)
    (hr : S.rd = .ok D) :
    current flat compact tab cache prov rows now (.agent (.wsNew n none j) inp) S =
      EverydayPlan.plan tab cache prov rows now (.agent (.wsNew n none j) inp) S := by
  cases flat <;> cases compact <;>
    simp only [current, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true,
      MappedLand.prepared, MappedLand.ready, MappedLand.plan, MappedLand.numberedBase, hr, MappedRefreshQueries.plan, MappedRefreshQueries.reference,
      AttemptMemo.refresh, RefreshRetreat.plan, RefreshTree.plan, EverydayIndexed.plan, EverydayPlan.plan,
      guarded_ws]
  all_goals exact guarded_ws _ _ _ _ _

@[noinline] def packet (flat compact : Bool) (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : ByteArray :=
  let fallback := fun _ : Unit =>
    ReplanPacketB.planEnc (current flat compact tab cache prov rows now req S) ByteArray.empty
  match S.rd, req with
  | .ok D, .agent (.wsNew n none j) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      if (cachedFrontier cache D.reads).length = 1 then fallback ()
      else if D.reads.hasObj (objHash (cobjC.enc (CheckoutMergeTab.mergeObject cache D.reads n))) then
        fallback ()
      else multi tab cache now D.reads n j
    else fallback ()
  | _, _ => fallback ()

theorem packet_eq (flat compact tab cache prov rows now req S) :
    packet flat compact tab cache prov rows now req S =
      ReplanPacketB.planEnc (current flat compact tab cache prov rows now req S) ByteArray.empty := by
  unfold packet
  dsimp only
  split
  · rename_i D n j inp hr
    split
    · split
      · rfl
      · split
        · rfl
        · rw [multi_eq, current_ws _ _ _ _ _ _ _ _ _ _ _ D hr]
          simp_all only [EverydayPlan.plan, CheckoutMergeTab.route, Bool.false_eq_true, ite_true, ite_false]
    · rfl
  · rfl

theorem decode_eq (flat compact tab cache prov rows now req S) :
    (PlanReplyB.decode (packet flat compact tab cache prov rows now req S)).map PlanReplyB.expand =
      some (current flat compact tab cache prov rows now req S) := by
  rw [packet_eq, PlanReplyB.decode_encoded]

#print axioms chunk_eq
#print axioms msg_eq
#print axioms side_eq
#print axioms encode_eq
#print axioms pack_eq
#print axioms multi_eq
#print axioms guarded_ws
#print axioms current_ws
#print axioms packet_eq
#print axioms decode_eq
end Mochi.Foot.CheckoutMergePacked


