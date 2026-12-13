import Mochi.Remote.TreeScene
import Mochi.Remote.ReplanWire

namespace Mochi.Remote.ReplanViews
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure Memo where
  old : ReplanCache.Memo
  views : TreeScene.Memo

def empty : Memo := ⟨ReplanCache.empty, []⟩
def Sound (m : Memo) : Prop := ReplanCache.Sound m.old ∧ TreeScene.Sound m.views

theorem empty_sound : Sound empty := ⟨ReplanCache.empty_sound, TreeScene.empty_sound⟩

/-- Preserve the early retry and unavailable-base exits before preparing views. -/
def finished (req : ReqB) (st : FState) (b : Base) : Bool :=
  match req with
  | .agent (.land ws ag it _ _) i =>
    (priorLandingWB st (preSt st) (ag.getD (wsId ws)) it b i.files).isSome
  | .agent (.resolve ids ws it _ _) i =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    (priorLandingWB st (preSt st) (wsId ws) rit b i.files).isSome
  | _ => true

def keys (req : ReqB) (S : SnapT) : List (Array Tree.Op × Bool) :=
  match S.st, req with
  | .ok st, .agent (.land ..) _ | .ok st, .agent (.resolve ..) _ =>
    match RepairGate.baseReqB req with
    | none => []
    | some b => if !(baseOn st b).2 || finished req st b then [] else
      ((TreeGuardMemo.baseArray st b).toList.map (·, true)) ++ [(TreeGuardMemo.treeArray st, false)]
  | _, _ => []

def warm (m : TreeScene.Memo) : List (Array Tree.Op × Bool) → TreeScene.Memo
  | [] => m
  | a :: as => warm (TreeScene.get m a.1 a.2).2 as

theorem warm_sound {m : TreeScene.Memo} (h : TreeScene.Sound m) (ks : List (Array Tree.Op × Bool)) :
    TreeScene.Sound (warm m ks) := by
  induction ks generalizing m with
  | nil => exact h
  | cons a as ih => exact ih (TreeScene.get_sound h a.1 a.2)

def guarded (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × Memo :=
  let w := warm m.views (if prov then keys req S else [])
  let res := ReplanPrepared.mk (TreeScene.readers w) m.old.align prov rows kept tab now req S
  let chk := TreeGuardMemo.guard m.old.trees (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st res.1
  (chk.1, ⟨⟨res.2, chk.2⟩, w⟩)

theorem guarded_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (guarded m prov rows kept tab now req S).1 =
      RepairGate.guardB req S (mkOfResolveCT prov rows kept tab now req S) := by
  simp only [guarded, TreeGuardMemo.guard_eq h.1.2,
    ReplanPrepared.mk_eq _ (TreeScene.readers_good (warm_sound h.2 _)) h.1.1, RepairGate.guardB]

theorem guarded_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (guarded m prov rows kept tab now req S).2 :=
  ⟨⟨ReplanPrepared.mk_sound _ (TreeScene.readers_good (warm_sound h.2 _)) h.1.1 prov rows kept tab now req S,
      TreeGuardMemo.guard_sound h.1.2 _ _ _ _⟩, warm_sound h.2 _⟩

theorem after_landings_eq {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) (S : SnapT) (committed : List Plan) :
    (guarded m prov rows kept tab now req (committed.foldl SnapT.after S)).1 =
      RepairGate.guardB req (committed.foldl SnapT.after S)
        (mkOfResolveCT prov rows kept tab now req (committed.foldl SnapT.after S)) :=
  guarded_eq h prov rows kept tab now req _

/-- Every transported analysis is bound to an input graph retained by the parent. -/
def context (m : Memo) (req : ReqB) (S : SnapT) : List (Array Tree.Op) :=
  ReplanCache.unique (ReplanCache.context m.old req S ++ m.views.map (·.ops))

abbrev Packet := ReplanWire.Packet × List (Option TreeScene.Data)
def packetCodec : Codec Packet := Codec.prod ReplanWire.packetCodec (Codec.list (Codec.option TreeScene.dataCodec))

def restored (old : Memo) (ctx : List (Array Tree.Op)) (m : Memo) : Memo :=
  ⟨ReplanWire.restored old.old ctx m.old, (TreeScene.restore ctx (TreeScene.answers m.views ctx)).take 4⟩

def encode (old : Memo) (ctx : List (Array Tree.Op)) (v : Plan × Memo) : Bytes :=
  packetCodec.enc ((v.1, ReplanWire.pack old.old.align v.2.old.align, TreeGuardMemo.answers v.2.old.trees ctx),
    TreeScene.answers v.2.views ctx)

def decode (old : Memo) (ctx : List (Array Tree.Op)) (bytes : Bytes) : Option (Plan × Memo) :=
  (packetCodec.decode bytes).map fun ((p, ts, trees), views) =>
    (p, ⟨⟨ReplanAlign.bound (ReplanWire.unpack old.old.align ts),
      (TreeGuardMemo.restore ctx trees).take 4⟩, (TreeScene.restore ctx views).take 4⟩)

theorem packet_roundtrip (old : Memo) (ctx : List (Array Tree.Op)) (p : Plan) (m : Memo) :
    decode old ctx (encode old ctx (p, m)) = some (p, restored old ctx m) := by
  simp only [decode, encode, Codec.decode_encode, Option.map_some, restored, ReplanWire.restored]

theorem restored_sound {old m : Memo} (ho : Sound old) (hm : Sound m) (ctx : List (Array Tree.Op)) :
    Sound (restored old ctx m) :=
  ⟨ReplanWire.restored_sound ho.1 hm.1 ctx,
   TreeScene.take_sound (TreeScene.restore_answers_sound hm.2 ctx) 4⟩

#print axioms guarded_eq
#print axioms guarded_sound
#print axioms after_landings_eq
#print axioms packet_roundtrip
#print axioms restored_sound
end Mochi.Remote.ReplanViews
