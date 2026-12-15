import Mochi.Remote.LandGuardPost
import Mochi.Remote.ReplanPacketB
import Mochi.Remote.ResolveSidesRd
import Mochi.Remote.ResolveSeen
import Mochi.Remote.ResolveAtomic

/-! Project the child-only analysis to its parent-owned context before forcing
large output bytes. The complete transported packet equals the old one. -/
set_option maxHeartbeats 2000000
namespace Mochi.Remote.LandTransport
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

 def select (m : TreeGuardMemo.Memo) (checked : Bool) (base : Option Base)
    (state : Except String FState) (plan : Thunk Plan) (post : Option FState) : Option Plan × TreeGuardMemo.Memo :=
  match state,post with
  | .ok st,some after => TreeGuardPost.decision m checked base st after
  | _,_ => let chk := TreeGuardMemo.guard m checked base state plan.get; (some chk.1,chk.2)

 theorem select_eq (m : TreeGuardMemo.Memo) (checked : Bool) (base : Option Base)
    (state : Except String FState) (r : LandPacket.Result)
    (h : ∀ st, state = .ok st → LandPacket.Certified st r) :
    TreeGuardPost.finish (select m checked base state r.plan r.post) r.plan =
      TreeGuardMemo.guard m checked base state r.value.1 := by
  unfold select
  cases hs : state with
  | error e => cases r.post <;> rfl
  | ok st =>
    cases hp : r.post with
    | none => rfl
    | some after =>
      obtain ⟨b,hb,he⟩ := h st hs after hp
      dsimp only
      rw [TreeGuardPost.finish_decision _ _ _ _ _ _ b hb]
      apply TreeGuardPost.guard_eq
      intro b' hb'
      cases Option.some.inj (hb.symm.trans hb')
      exact he

@[noinline] def project (old : ReplanViews.Memo) (ctx : List (Array Tree.Op)) (align : ReplanAlign.Memo)
    (trees : TreeGuardMemo.Memo) (views : TreeScene.Memo) : Bytes :=
  ReplanPacketB.tail old ctx ⟨⟨align,trees⟩,views⟩

@[noinline] def emit (postPlan : PackedPlan.Post) (rejection : Option Plan)
    (packed : Thunk PackedPlan.Packed) (suffix : Bytes) : ByteArray :=
  let p := match rejection with
    | some p => PackedPlan.plain (postPlan.run p)
    | none => postPlan.packed packed.get
  PackedPlan.encode p ++ suffix.toByteArray

 theorem emit_eq (postPlan : PackedPlan.Post) (rejection : Option Plan) (trees : TreeGuardMemo.Memo)
    (plan : Thunk Plan) (packed : Thunk PackedPlan.Packed) (suffix : Bytes)
    (hp : PackedPlan.expand packed.get = plan.get) :
    emit postPlan rejection packed suffix =
      ReplanPacketB.planEnc (postPlan.run (TreeGuardPost.finish (rejection,trees) plan).1) ByteArray.empty ++ suffix.toByteArray := by
  cases rejection with
  | none => simp only [emit,PackedPlan.encode_eq,postPlan.sound,hp,TreeGuardPost.finish]
  | some p => simp only [emit,PackedPlan.encode_eq,PackedPlan.expand,PackedPlan.plain,TreeGuardPost.finish]

 def result (old : ReplanViews.Memo) (ctx : List (Array Tree.Op)) (views : TreeScene.Memo)
    (postPlan : PackedPlan.Post) (checked : Bool) (base : Option Base) (state : Except String FState) : LandPacket.Result → ByteArray
  | ⟨plan,packed,_,align,post⟩ =>
    match select old.old.trees checked base state plan post with
    | (rejection,trees) => emit postPlan rejection packed (project old ctx align trees views)

 theorem result_eq (old : ReplanViews.Memo) (ctx : List (Array Tree.Op)) (views : TreeScene.Memo)
    (postPlan : PackedPlan.Post) (checked : Bool) (base : Option Base) (state : Except String FState) (r : LandPacket.Result)
    (h : ∀ st, state = .ok st → LandPacket.Certified st r) :
    result old ctx views postPlan checked base state r =
      ReplanPacketB.encode old ctx
        (postPlan.run (TreeGuardMemo.guard old.old.trees checked base state r.value.1).1,
         ⟨⟨r.memo,(TreeGuardMemo.guard old.old.trees checked base state r.value.1).2⟩,views⟩) := by
  have he := select_eq old.old.trees checked base state r h
  cases r with
  | mk plan packed hp align post =>
    unfold result
    dsimp only
    cases hd : select old.old.trees checked base state plan post with
    | mk rejection trees =>
      rw [hd] at he
      rw [emit_eq _ _ trees plan packed _ hp]
      unfold ReplanPacketB.encode project
      rw [←he]
      rfl

 def guarded (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT)
    (postPlan : PackedPlan.Post) (ctx : List (Array Tree.Op)) : ByteArray :=
  let w := ReplanViews.warm m.views (if prov then ReplanViews.keys req S else [])
  result m ctx w postPlan (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st
    (LandPacket.mk (TreeScene.readers w) m.old.align prov rows kept tab now req S)

 theorem guarded_eq (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT)
    (postPlan : PackedPlan.Post) (ctx : List (Array Tree.Op)) :
    guarded m prov rows kept tab now req S postPlan ctx =
      ReplanPacketB.encode m ctx
        (postPlan.run (LandGuardPost.guarded m prov rows kept tab now req S).1,
         (LandGuardPost.guarded m prov rows kept tab now req S).2) := by
  unfold guarded LandGuardPost.guarded
  dsimp only
  rw [result_eq _ _ _ _ _ _ _ _ (fun st hs => LandPacket.mk_certified _ _ _ _ _ _ _ _ _ st hs)]
  rw [LandGuardPost.admitted_eq _ _ _ _ _ (fun st hs => LandPacket.mk_certified _ _ _ _ _ _ _ _ _ st hs)]

 def wrapped (prov : Bool) (m : ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanViews.Memo :=
  let r := Mochi.Foot.QueueBytes.memoPlan m prov rows kept tab now req S
  (ResolveSides.addB req (Thunk.mk fun _ => S.st)
    (ResolveSeen.loaded req (Thunk.mk fun _ => S.st) (ResolveAtomic.guardB req r.1)),r.2)

 def encode (prov : Bool) (m : ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT)
    (ctx : List (Array Tree.Op)) : ByteArray :=
  match req with
  | .agent (.land ws _ _ _ j) _ => guarded m prov rows kept tab now req S (PackedPlan.postHint ws j) ctx
  | _ => ReplanPacketB.encode m ctx (wrapped prov m rows kept tab now req S)

 theorem encode_eq (prov : Bool) (m : ReplanViews.Memo) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT)
    (ctx : List (Array Tree.Op)) :
    encode prov m rows kept tab now req S ctx =
      ReplanPacketB.encode m ctx (wrapped prov m rows kept tab now req S) := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    unfold encode wrapped
    dsimp only
    rw [guarded_eq,LandGuardPost.guarded_eq,Mochi.Foot.QueueBytes.memoPlan_eq]
    simp only [ReplanViewsLoaded.guardedU,ResolveSides.addB,ResolveSides.add,
      ResolveSeen.loaded,ResolveSeen.loadedCmd,ResolveAtomic.guardB,ResolveAtomic.guard,
      PackedPlan.postHint]

#print axioms select_eq
#print axioms emit_eq
#print axioms result_eq
#print axioms guarded_eq
#print axioms encode_eq
end Mochi.Remote.LandTransport
